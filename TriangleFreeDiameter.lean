import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BinaryEdge
open Set

variable {ι : Type*}

def Binary (x : ι → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1
def Agree (x y z : ι → ℝ) : Prop := ∀ i, x i = y i → z i = x i

lemma mix_agree {x y u v : ι → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hx : Binary x)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (h : Agree x y (a • u+b • v)) : Agree x y u ∧ Agree x y v := by
  have hcoord (i : ι) (hxy : x i = y i) : u i = x i ∧ v i = x i := by
    have hh := h i hxy
    change a * u i + b * v i = x i at hh
    rcases hx i with hi | hi
    · rw [hi] at hh ⊢
      have h1 := mul_nonneg ha.le (hu i).1
      have h2 := mul_nonneg hb.le (hv i).1
      have hu' : a * u i = 0 := by linarith
      have hv' : b * v i = 0 := by linarith
      exact ⟨(mul_eq_zero.mp hu').resolve_left ha.ne',
        (mul_eq_zero.mp hv').resolve_left hb.ne'⟩
    · rw [hi] at hh ⊢
      have h1 := mul_nonneg ha.le (sub_nonneg.mpr (hu i).2)
      have h2 := mul_nonneg hb.le (sub_nonneg.mpr (hv i).2)
      have hu' : a * (1-u i) = 0 := by nlinarith
      have hv' : b * (1-v i) = 0 := by nlinarith
      exact ⟨by linarith [(mul_eq_zero.mp hu').resolve_left ha.ne'],
        by linarith [(mul_eq_zero.mp hv').resolve_left hb.ne']⟩
  exact ⟨fun i hi => (hcoord i hi).1,fun i hi => (hcoord i hi).2⟩

lemma on_segment_agrees {x y z : ι → ℝ} (hz : z ∈ segment ℝ x y) :
    Agree x y z := by
  rcases hz with ⟨a,b,_,_,hab,rfl⟩
  intro i h
  change a * x i+b*y i=x i
  rw [←h,←add_mul,hab,one_mul]

/-- A binary-polytope edge certified by a coordinate unique at the second endpoint
in the face of common coordinates. -/
theorem edge_of_unique_coordinate {P : Set (ι → ℝ)} {x y : ι → ℝ}
    (hx : x ∈ P) (hy : y ∈ P) (hb : ∀ z ∈ P, Binary z)
    (j : ι) (hjx : x j = 0) (hjy : y j = 1)
    (unique : ∀ z ∈ P, Agree x y z → z j = 1 → z = y) :
    IsExtreme ℝ (convexHull ℝ P) (segment ℝ x y) := by
  classical
  let d (i : ι) (z : ι → ℝ) := if x i = 0 then z i else 1-z i
  have hconv : ∀ z ∈ convexHull ℝ P, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (Agree x y z → ∀ i, x i ≠ y i → z j ≤ d i z) := by
    apply convexHull_min (t := {z | (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (Agree x y z → ∀ i, x i ≠ y i → z j ≤ d i z)})
    · intro z hz
      refine ⟨fun i => ?_,fun h i hi => ?_⟩
      · rcases hb z hz i with h|h <;> rw [h] <;> norm_num
      · rcases hb z hz j with hj|hj
        · rcases hb z hz i with h|h <;> rw [hj] <;> simp [d,h] <;> split <;> norm_num
        · have hzEq := unique z hz h hj
          subst z
          rcases hb x hx i with h0|h1 <;> rcases hb y hy i with k0|k1 <;>
            simp_all [d]
    · intro u hu v hv a b ha hb' hab
      change (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
        (Agree x y u → ∀ i, x i ≠ y i → u j ≤ d i u) at hu
      change (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
        (Agree x y v → ∀ i, x i ≠ y i → v j ≤ d i v) at hv
      refine ⟨fun i => ?_,fun h i hi => ?_⟩
      · change 0 ≤ a*u i+b*v i ∧ a*u i+b*v i ≤ 1
        have hu' := mul_le_mul_of_nonneg_left (hu.1 i).2 ha
        have hv' := mul_le_mul_of_nonneg_left (hv.1 i).2 hb'
        exact ⟨add_nonneg (mul_nonneg ha (hu.1 i).1) (mul_nonneg hb' (hv.1 i).1), by linarith⟩
      · rcases ha.eq_or_lt with h0|ha'
        · have h1 : b = 1 := by linarith
          subst a
          subst b
          simpa only [zero_smul, one_smul, zero_add] using hv.2 (by simpa only [zero_smul,one_smul,zero_add] using h) i hi
        rcases hb'.eq_or_lt with h0|hb''
        · have h1 : a = 1 := by linarith
          subst a
          subst b
          simpa only [zero_smul, one_smul, add_zero] using hu.2 (by simpa only [zero_smul,one_smul,add_zero] using h) i hi
        obtain ⟨hau,hav⟩ := mix_agree ha' hb'' hab (hb x hx) hu.1 hv.1 h
        have h1 := mul_le_mul_of_nonneg_left (hu.2 hau i hi) ha
        have h2 := mul_le_mul_of_nonneg_left (hv.2 hav i hi) hb'
        by_cases hxi : x i = 0
        · simp only [d,hxi,if_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1 h2 ⊢
          linarith
        · simp only [d,hxi,if_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1 h2 ⊢
          nlinarith
  constructor
  · exact segment_subset_convexHull hx hy
  intro u hu v hv z hz hzu
  rcases hzu with ⟨a,b,ha,hb',hab,rfl⟩
  obtain ⟨hau,hav⟩ := mix_agree ha hb' hab (hb x hx) (hconv u hu).1
    (hconv v hv).1 (on_segment_agrees hz)
  have huLine (i : ι) (hi : x i ≠ y i) : u j = d i u := by
    have hp := (hconv u hu).2 hau i hi
    have hq := (hconv v hv).2 hav i hi
    rcases hz with ⟨c,e,_,_,hce,heq⟩
    have hJ := congrFun heq j
    have hI := congrFun heq i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hjx,hjy,mul_zero,mul_one,zero_add] at hJ
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hI
    rcases hb x hx i with h0|h1 <;> rcases hb y hy i with k0|k1
    · exact False.elim (hi (h0.trans k0.symm))
    · simp only [d,h0,if_true] at hp hq ⊢
      rw [h0,k1,mul_zero,mul_one,zero_add] at hI
      by_contra hn
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hp hn) ha
      have hle := mul_le_mul_of_nonneg_left hq hb'.le
      linarith
    · simp only [d,h1,one_ne_zero,if_false] at hp hq ⊢
      rw [h1,k0,mul_one,mul_zero,add_zero] at hI
      by_contra hn
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hp hn) ha
      have hle := mul_le_mul_of_nonneg_left hq hb'.le
      nlinarith
    · exact False.elim (hi (h1.trans k1.symm))
  refine ⟨1-u j,u j,by linarith [((hconv u hu).1 j).2],((hconv u hu).1 j).1,by ring,?_⟩
  funext i
  change (1-u j)*x i+u j*y i=u i
  by_cases hi : x i = y i
  · rw [←hi,hau i hi]
    ring
  · have hl := huLine i hi
    rcases hb x hx i with h0|h1 <;> rcases hb y hy i with k0|k1
    · exact False.elim (hi (h0.trans k0.symm))
    · simp [d,h0] at hl
      simpa [h0,k1] using hl
    · simp [d,h1] at hl
      simp [h1,k0]
      linarith
    · exact False.elim (hi (h1.trans k1.symm))

end BinaryEdge
namespace SinkEdge
open Set Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Edges (V : Type*) := V → V → Prop

def Skel (E : Edges V) : Edges V := fun i j => E i j ∨ E j i
def DAG (E : Edges V) : Prop := ∃ r : V → ℕ, ∀ i j, E i j → r i < r j
def Sink (E : Edges V) (v : V) : Prop := ∀ i, ¬ E v i
def ClosedNbr (E : Edges V) (v : V) : Set V := {i | i = v ∨ Skel E i v}

def makeSink (E : Edges V) (v : V) : Edges V :=
  fun i j => if j = v then i ≠ v ∧ Skel E i v else i ≠ v ∧ E i j

def Witness (E : Edges V) (S : Set V) (j : V) : Prop :=
  j ∈ S ∧ ∀ i ∈ S, i ≠ j → E i j

noncomputable def imset (E : Edges V) (S : Set V) : ℝ :=
  if ∃ j, Witness E S j then 1 else 0

theorem binary (E : Edges V) : BinaryEdge.Binary (imset E) := by
  intro S
  unfold imset
  split <;> simp

lemma makeSink_dag {E : Edges V} (h : DAG E) (v : V) : DAG (makeSink E v) := by
  obtain ⟨r,hr⟩ := h
  classical
  refine ⟨fun i => if i = v then Finset.univ.sup r + 1 else r i,?_⟩
  intro i j hij
  unfold makeSink at hij
  by_cases hj : j=v
  · have h := (if_pos hj : (if j=v then i ≠ v ∧ Skel E i v else i ≠ v ∧ E i j) = _)
    rw [h] at hij
    simp only [hj, if_true,hij.1,if_false]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ i))
  · simp [hj] at hij
    simpa [hj,hij.1] using hr i j hij.2

lemma makeSink_skel {E : Edges V} (h : DAG E) (v : V) : Skel (makeSink E v) = Skel E := by
  obtain ⟨r,hr⟩ := h
  have ir (i : V) : ¬ E i i := fun hi => (Nat.lt_irrefl _) (hr i i hi)
  funext i j
  by_cases hi : i=v <;> by_cases hj : j=v
  · subst i; subst j; simp [Skel,makeSink,ir]
  · subst i; simp [Skel,makeSink,hj,or_comm]
  · subst j; simp [Skel,makeSink,hi]
  · simp [Skel,makeSink,hi,hj]

lemma makeSink_is_sink (E : Edges V) (v : V) : Sink (makeSink E v) v := by
  intro i
  unfold makeSink
  split <;> simp

lemma makeSink_off (E : Edges V) {v : V} {S : Set V} (hv : v ∉ S) :
    imset (makeSink E v) S = imset E S := by
  have hiff : (∃ j, Witness (makeSink E v) S j) ↔ ∃ j, Witness E S j := by
    apply exists_congr
    intro j
    constructor <;> rintro ⟨hj,h⟩ <;> refine ⟨hj, fun i hi hij => ?_⟩
    · simpa [makeSink, ne_of_mem_of_not_mem hj hv, ne_of_mem_of_not_mem hi hv] using h i hi hij
    · simpa [makeSink, ne_of_mem_of_not_mem hj hv, ne_of_mem_of_not_mem hi hv] using h i hi hij
  simp [imset,hiff]

lemma witness_closed_iff {E H : Edges V} {v : V} (hsk : Skel H = Skel E)
    (hu : ∀ j ∈ ClosedNbr E v,
          (∀ i ∈ ClosedNbr E v, i ≠ j → Skel E i j) → j = v) :
    (∃ j, Witness H (ClosedNbr E v) j) ↔
      (∀ i, Skel E i v → i ≠ v → H i v) := by
  constructor
  · rintro ⟨j,hj,h⟩
    have he := hu j hj (fun i hi hij => by rw [←hsk]; exact Or.inl (h i hi hij))
    subst j
    exact fun i hi hne => h i (Or.inr hi) hne
  · intro h
    refine ⟨v,Or.inl rfl,fun i hi hij => ?_⟩
    rcases hi with he|he
    · exact (hij he).elim
    · exact h i he hij

lemma sink_imsets_on {E H : Edges V} {v : V} {S : Set V} (hsk : Skel E = Skel H)
    (he : Sink E v) (hh : Sink H v) (hv : v ∈ S) :
    imset E S = imset H S := by
  have ew (F : Edges V) (hf : Sink F v) :
      (∃ j, Witness F S j) ↔ ∀ i ∈ S, i ≠ v → Skel F i v := by
    constructor
    · rintro ⟨j,hj,h⟩
      have hEq : j = v := by
        by_contra hjv
        exact hf j (h v hv (Ne.symm hjv))
      subst j
      exact fun i hi hn => Or.inl (h i hi hn)
    · intro h
      refine ⟨v,hv,fun i hi hn => ?_⟩
      exact (h i hi hn).resolve_right (hf i)
  simp only [imset, ew E he, ew H hh, hsk]

noncomputable def cim (G : Edges V) : Set (Set V → ℝ) :=
  convexHull ℝ {x | ∃ E : Edges V, DAG E ∧ Skel E = G ∧ x = imset E}

theorem forced_sink_edge {E : Edges V} (hdag : DAG E) (v : V)
    (hu : ∀ j ∈ ClosedNbr E v,
          (∀ i ∈ ClosedNbr E v, i ≠ j → Skel E i j) → j = v)
    (hne : imset E ≠ imset (makeSink E v)) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  have hsk := makeSink_skel hdag v
  have hySink := makeSink_is_sink E v
  have hey : imset (makeSink E v) (ClosedNbr E v) = 1 := by
    unfold imset
    rw [if_pos ((witness_closed_iff hsk hu).2 (fun i hi hn => by simp [makeSink,hi,hn]))]
  have hex : imset E (ClosedNbr E v) = 0 := by
    unfold imset
    apply if_neg
    intro h
    have hIn := (witness_closed_iff rfl hu).1 h
    obtain ⟨r,hr⟩ := hdag
    have heSink : Sink E v := by
      intro i hi
      by_cases hn : i=v
      · subst i; exact (Nat.lt_irrefl _) (hr _ _ hi)
      · exact (Nat.lt_asymm (hr _ _ hi)) (hr _ _ (hIn _ (Or.inr hi) hn))
    apply hne
    funext S
    by_cases hs : v ∈ S
    · exact sink_imsets_on hsk.symm heSink hySink hs
    · exact (makeSink_off E hs).symm
  unfold cim
  refine BinaryEdge.edge_of_unique_coordinate (P := {x | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧ x = imset F})
    ⟨E,hdag,rfl,rfl⟩ ⟨makeSink E v,makeSink_dag hdag v,hsk,rfl⟩
    (fun _ ⟨F,_,_,h⟩ => h ▸ binary F) (ClosedNbr E v) hex hey ?_
  rintro _ ⟨F,hF,hSk,rfl⟩ hAgree hCoord
  have hW : ∃ j, Witness F (ClosedNbr E v) j := by
    by_contra hh
    simp [imset,hh] at hCoord
  have hIn := (witness_closed_iff hSk hu).1 hW
  obtain ⟨r,hr⟩ := hF
  have hFSink : Sink F v := by
    intro i hi
    by_cases hn : i=v
    · subst i; exact (Nat.lt_irrefl _) (hr _ _ hi)
    · exact (Nat.lt_asymm (hr _ _ hi)) (hr _ _ (hIn _ (by rw [←hSk]; exact Or.inr hi) hn))
  funext S
  by_cases hs : v ∈ S
  · exact sink_imsets_on (hSk.trans hsk.symm) hFSink hySink hs
  · exact (hAgree S (makeSink_off E hs).symm).trans (makeSink_off E hs).symm

theorem triangle_free_local {E : Edges V} (hdag : DAG E) (v : V)
    (hInd : ∀ i j, Skel E i v → Skel E j v → i ≠ j → ¬ Skel E i j)
    (two : ∃ i j, Skel E i v ∧ Skel E j v ∧ i ≠ j)
    (hne : imset E ≠ imset (makeSink E v)) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  apply forced_sink_edge hdag v _ hne
  rintro j (hEq|hNbr) hAll
  · exact hEq
  · obtain ⟨a,b,ha,hb,hab⟩ := two
    by_contra _
    by_cases haj : a=j
    · have hbj : b ≠ j := fun h => hab (haj.trans h.symm)
      exact hInd b j hb hNbr hbj (hAll b (Or.inr hb) hbj)
    · exact hInd a j ha hNbr haj (hAll a (Or.inr ha) haj)

end SinkEdge

#print axioms BinaryEdge.edge_of_unique_coordinate
#print axioms SinkEdge.forced_sink_edge
#print axioms SinkEdge.triangle_free_local
namespace SinkEdge
open Set Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def Third (S : Set V) (v u : V) : Prop := ∃ w ∈ S, w ≠ v ∧ w ≠ u

omit [Fintype V] in
lemma witness_leaf {F G : Edges V} {S : Set V} {v u j : V}
    (hsk : Skel F = G) (hLeaf : ∀ i, G i v → i = u)
    (hv : v ∈ S) (h3 : Third S v u) (hW : Witness F S j) : j = u := by
  by_cases hjv : j = v
  · subst j
    obtain ⟨w,hw,hwv,hwu⟩ := h3
    have hh : G w v := by rw [←hsk]; exact Or.inl (hW.2 w hw hwv)
    exact (hwu (hLeaf w hh)).elim
  · apply hLeaf
    rw [←hsk]
    exact Or.inr (hW.2 v hv (Ne.symm hjv))

lemma leaf_pair_agrees {F : Edges V} {S : Set V} {v u : V}
    (_huv : u ≠ v) (hsk : Skel F u v) (hv : v ∈ S) (h3 : ¬ Third S v u) :
    imset F S = 1 := by
  have hmem : ∀ w ∈ S, w = v ∨ w = u := by
    intro w hw
    by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr (by_contra fun h' => h3 ⟨w,hw,h,h'⟩)
  unfold imset
  apply if_pos
  by_cases hu : u ∈ S
  · rcases hsk with h|h
    · refine ⟨v,hv,fun w hw hwv => ?_⟩
      rcases hmem w hw with e|e
      · exact (hwv e).elim
      · simpa [e] using h
    · refine ⟨u,hu,fun w hw hwu => ?_⟩
      rcases hmem w hw with e|e
      · simpa [e] using h
      · exact (hwu e).elim
  · refine ⟨v,hv,fun w hw hwv => ?_⟩
    rcases hmem w hw with e|e
    · exact (hwv e).elim
    · exact (hu (e ▸ hw)).elim

lemma leaf_sink_zero {F G : Edges V} {S : Set V} {v u : V}
    (hsk : Skel F = G) (hLeaf : ∀ i, G i v → i = u)
    (huv : u ≠ v) (hSink : Sink F v) (hv : v ∈ S) (h3 : Third S v u) :
    imset F S = 0 := by
  unfold imset
  apply if_neg
  rintro ⟨j,hj⟩
  have h := witness_leaf hsk hLeaf hv h3 hj
  subst j
  exact hSink u (hj.2 v hv huv.symm)

theorem leaf_forced_sink_edge {E : Edges V} (hDag : DAG E) (v u : V)
    (huv : u ≠ v) (hAdj : Skel E u v)
    (hLeaf : ∀ i, Skel E i v → i = u)
    (hne : imset E ≠ imset (makeSink E v)) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  have hs := makeSink_skel hDag v
  have hDst := makeSink_is_sink E v
  have hOut : E v u := by
    by_contra hn
    have hSnk : Sink E v := by
      intro i hi
      have he := hLeaf i (Or.inr hi)
      subst i
      exact hn hi
    apply hne
    funext S
    by_cases hv : v ∈ S
    · exact sink_imsets_on hs.symm hSnk hDst hv
    · exact (makeSink_off E hv).symm
  let T : Set V := {w | w = u ∨ E w u}
  have hTv : v ∈ T := Or.inr hOut
  have hTu : u ∈ T := Or.inl rfl
  have hOld : imset E T = 1 := by
    unfold imset
    apply if_pos
    refine ⟨u,hTu,?_⟩
    rintro i (h|h) hn
    · exact (hn h).elim
    · exact h
  have h3T : Third T v u := by
    by_contra hNo
    apply hne
    funext S
    by_cases hv : v ∈ S
    · by_cases h3 : Third S v u
      · rw [leaf_sink_zero hs hLeaf huv hDst hv h3]
        unfold imset
        apply if_neg
        rintro ⟨j,hj⟩
        have hEq := witness_leaf rfl hLeaf hv h3 hj
        subst j
        obtain ⟨w,hw,hwv,hwu⟩ := h3
        exact hNo ⟨w,Or.inr (hj.2 w hw hwu),hwv,hwu⟩
      · have hAdj' : Skel (makeSink E v) u v := by rw [hs]; exact hAdj
        rw [leaf_pair_agrees huv hAdj hv h3,leaf_pair_agrees huv hAdj' hv h3]
    · exact (makeSink_off E hv).symm
  have hNew := leaf_sink_zero hs hLeaf huv hDst hTv h3T
  rw [segment_symm]
  unfold cim
  refine BinaryEdge.edge_of_unique_coordinate
    (P := {x | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧ x = imset F})
    ⟨makeSink E v,makeSink_dag hDag v,hs,rfl⟩ ⟨E,hDag,rfl,rfl⟩
    (fun _ ⟨F,_,_,h⟩ => h ▸ binary F) T hNew hOld ?_
  rintro _ ⟨F,_,hF,rfl⟩ hAgree hCoord
  have hWitness : ∃ j, Witness F T j := by
    by_contra nh
    simp [imset,nh] at hCoord
  obtain ⟨j,hj⟩ := hWitness
  have he := witness_leaf hF hLeaf hTv h3T hj
  subst j
  funext S
  by_cases hSame : imset (makeSink E v) S = imset E S
  · exact (hAgree S hSame).trans hSame
  have hv : v ∈ S := by
    by_contra h
    exact hSame (makeSink_off E h)
  have h3 : Third S v u := by
    by_contra hNo
    have hAdj' : Skel (makeSink E v) u v := by rw [hs]; exact hAdj
    apply hSame
    rw [leaf_pair_agrees huv hAdj hv hNo,leaf_pair_agrees huv hAdj' hv hNo]
  have hz := leaf_sink_zero hs hLeaf huv hDst hv h3
  have hW : ∃ j, Witness E S j := by
    by_contra nh
    exact hSame (hz.trans (if_neg nh).symm)
  obtain ⟨k,hk⟩ := hW
  have hEq := witness_leaf rfl hLeaf hv h3 hk
  subst k
  have hRest : Witness F S u := by
    refine ⟨hk.1,fun i hi hn => ?_⟩
    exact hj.2 i (Or.inr (hk.2 i hi hn)) hn
  simp only [imset,if_pos (show ∃ j, Witness F S j from ⟨u,hRest⟩),
    if_pos (show ∃ j, Witness E S j from ⟨u,hk⟩)]

end SinkEdge
#print axioms SinkEdge.leaf_forced_sink_edge
namespace SinkEdge
open Set Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem all_triangle_free_sink_moves {E : Edges V} (hDag : DAG E) (v : V)
    (hInd : ∀ i j, Skel E i v → Skel E j v → i ≠ j → ¬ Skel E i j) :
    imset E = imset (makeSink E v) ∨
      IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  by_cases hEq : imset E = imset (makeSink E v)
  · exact Or.inl hEq
  right
  by_cases hTwo : ∃ i j, Skel E i v ∧ Skel E j v ∧ i ≠ j
  · exact triangle_free_local hDag v hInd hTwo hEq
  by_cases hOne : ∃ u, Skel E u v
  · obtain ⟨u,hu⟩ := hOne
    have huv : u ≠ v := by
      rintro rfl
      obtain ⟨r,hr⟩ := hDag
      rcases hu with h|h <;> exact (Nat.lt_irrefl _) (hr _ _ h)
    refine leaf_forced_sink_edge hDag v u huv hu (fun i hi => ?_) hEq
    by_contra hh
    exact hTwo ⟨i,u,hi,hu,hh⟩
  exact (hEq (funext fun S => by
    by_cases hv : v ∈ S
    · exact sink_imsets_on (makeSink_skel hDag v).symm
        (fun i hi => hOne ⟨i,Or.inr hi⟩) (makeSink_is_sink E v) hv
    · exact (makeSink_off E hv).symm)).elim

end SinkEdge
#print axioms SinkEdge.all_triangle_free_sink_moves

namespace BinaryEdge
open Set
variable {ι : Type*}

theorem hull_bounds {P : Set (ι → ℝ)} (hb : ∀ x ∈ P, Binary x)
    {x : ι → ℝ} (hx : x ∈ convexHull ℝ P) : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  refine convexHull_min (t := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}) ?_ ?_ hx
  · intro x hx i
    rcases hb x hx i with h|h <;> rw [h] <;> norm_num
  · intro x hx y hy a b ha hb hab i
    change 0 ≤ a*x i+b*y i ∧ a*x i+b*y i ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), by
      linarith [mul_le_mul_of_nonneg_left (hx i).2 ha, mul_le_mul_of_nonneg_left (hy i).2 hb]⟩

def Matches (K : Set ι) (c : ι → ℝ) (x : ι → ℝ) : Prop := ∀ i ∈ K, x i = c i

lemma mix_matches {K : Set ι} {c x y : ι → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hc : Binary c) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (h : Matches K c (a • x+b • y)) : Matches K c x ∧ Matches K c y := by
  classical
  let d : ι → ℝ := fun i => if i ∈ K then c i else c i + 1
  have h' : Agree c d (a • x+b • y) := by
    intro i hi
    by_cases hki : i ∈ K
    · exact h i hki
    · simp [d,hki] at hi
  obtain ⟨hl,hr⟩ := mix_agree ha hb hab hc hx hy h'
  exact ⟨fun i hi => hl i (by simp [d,hi]),fun i hi => hr i (by simp [d,hi])⟩

theorem fixed_coordinates_face {P : Set (ι → ℝ)} (hb : ∀ x ∈ P, Binary x)
    (K : Set ι) {c : ι → ℝ} (hc : Binary c) :
    IsExtreme ℝ (convexHull ℝ P) (convexHull ℝ (P ∩ {x | Matches K c x})) := by
  have hSub := convexHull_mono (𝕜 := ℝ) (show P ∩ {x | Matches K c x} ⊆ P from inter_subset_left)
  have hMem : convexHull ℝ (P ∩ {x | Matches K c x}) ⊆ {x | Matches K c x} := by
    apply convexHull_min inter_subset_right
    intro x hx y hy a b _ _ hab i hi
    change a*x i+b*y i=c i
    rw [hx i hi,hy i hi,←add_mul,hab,one_mul]
  have hBack : ∀ x ∈ convexHull ℝ P, Matches K c x → x ∈ convexHull ℝ
      (P ∩ {x | Matches K c x}) := by
    have hs : convexHull ℝ P ⊆ {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (Matches K c x → x ∈ convexHull ℝ (P ∩ {x | Matches K c x}))} := by
      apply convexHull_min
      · intro x hx
        exact ⟨hull_bounds hb (subset_convexHull ℝ P hx), fun h => subset_convexHull _ _ ⟨hx,h⟩⟩
      · intro x hx y hy a b ha hb' hab
        refine ⟨fun i => ?_,fun hm => ?_⟩
        · change 0 ≤ a*x i+b*y i ∧ a*x i+b*y i ≤ 1
          exact ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb' (hy.1 i).1), by
            linarith [mul_le_mul_of_nonneg_left (hx.1 i).2 ha,mul_le_mul_of_nonneg_left (hy.1 i).2 hb']⟩
        · rcases ha.eq_or_lt with he|hlt
          · have hb1 : b=1 := by linarith
            subst a; subst b
            simpa only [zero_smul,one_smul,zero_add] using hy.2 (by simpa only [zero_smul,one_smul,zero_add] using hm)
          rcases hb'.eq_or_lt with he|hlt'
          · have ha1 : a=1 := by linarith
            subst a; subst b
            simpa only [zero_smul,one_smul,add_zero] using hx.2 (by simpa only [zero_smul,one_smul,add_zero] using hm)
          obtain ⟨hx',hy'⟩ := mix_matches hlt hlt' hab hc hx.1 hy.1 hm
          exact convex_convexHull ℝ _ (hx.2 hx') (hy.2 hy') ha hb' hab
    exact fun x hx => (hs hx).2
  refine ⟨hSub,?_⟩
  intro x hx y hy z hz hz'
  obtain ⟨a,b,ha,hb',hab,rfl⟩ := hz'
  exact hBack x hx (mix_matches ha hb' hab hc (hull_bounds hb hx) (hull_bounds hb hy) (hMem hz)).1
end BinaryEdge
#print axioms BinaryEdge.fixed_coordinates_face

namespace SinkEdge
open Set Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Del (v : V) := {i : V // i ≠ v}
def restrict (E : Edges V) (v : V) : Edges (Del v) := fun i j => E i j
noncomputable def liftEdges (E : Edges V) (v : V) (H : Edges (Del v)) : Edges V :=
  fun i j => if hi : i ≠ v then if hj : j ≠ v then H ⟨i,hi⟩ ⟨j,hj⟩ else Skel E i v else False

lemma restrict_dag {E : Edges V} (v : V) (h : DAG E) : DAG (restrict E v) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨fun i => r i, fun i j => hr i j⟩

lemma lift_dag {E : Edges V} {v : V} {H : Edges (Del v)} (h : DAG H) :
    DAG (liftEdges E v H) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨fun i => if hi : i ≠ v then r ⟨i,hi⟩ else Finset.univ.sup r+1, ?_⟩
  intro i j hE
  by_cases hi : i ≠ v
  · by_cases hj : j ≠ v
    · simpa [hi,hj] using hr ⟨i,hi⟩ ⟨j,hj⟩ (by simpa [liftEdges,hi,hj] using hE)
    · simp only [dif_pos hi,dif_neg hj]
      exact Nat.lt_succ_of_le (Finset.le_sup (f:=r) (Finset.mem_univ (⟨i,hi⟩ : Del v)))
  · simp [liftEdges,hi] at hE

lemma lift_sink (E : Edges V) (v : V) (H : Edges (Del v)) : Sink (liftEdges E v H) v := by
  simp [Sink,liftEdges]

lemma lift_skel {E : Edges V} (hE : DAG E) {v : V} {H : Edges (Del v)}
    (h : Skel H = restrict (Skel E) v) : Skel (liftEdges E v H) = Skel E := by
  funext i j
  by_cases hi : i ≠ v <;> by_cases hj : j ≠ v
  · simpa [liftEdges,Skel,restrict,hi,hj] using congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩
  · have he : j=v := not_ne_iff.mp hj
    simp [Skel,liftEdges,hi,he]
  · have he : i=v := not_ne_iff.mp hi
    simp [Skel,liftEdges,hj,he,or_comm]
  · have hei : i=v := not_ne_iff.mp hi
    have hej : j=v := not_ne_iff.mp hj
    obtain ⟨r,hr⟩ := hE
    have hLoop : ¬ E v v := fun h => (Nat.lt_irrefl _) (hr _ _ h)
    simp [hei,hej,Skel,liftEdges,hLoop]

noncomputable def liftImset (E : Edges V) (v : V) :
    (Set (Del v) → ℝ) →ᵃ[ℝ] (Set V → ℝ) :=
  let l : (Set (Del v) → ℝ) →ₗ[ℝ] (Set V → ℝ) :=
    { toFun := fun x S => if v ∈ S then 0 else x (Subtype.val ⁻¹' S)
      map_add' := by intros; funext S; by_cases h : v ∈ S <;> simp [h]
      map_smul' := by intros; funext S; by_cases h : v ∈ S <;> simp [h] }
  l.toAffineMap + AffineMap.const ℝ _ (fun S => if v ∈ S then imset (makeSink E v) S else 0)

lemma lift_value (E : Edges V) (v : V) (x : Set (Del v) → ℝ) (S : Set V) :
    liftImset E v x S = if v ∈ S then imset (makeSink E v) S else x (Subtype.val ⁻¹' S) := by
  unfold liftImset
  by_cases hv : v ∈ S <;> simp [hv]

lemma lift_injective (E : Edges V) (v : V) : Function.Injective (liftImset E v) := by
  intro x y h
  funext S
  have hv : v ∉ Subtype.val '' S := by rintro ⟨i,_,hi⟩; exact i.property hi
  have hh := congrFun h (Subtype.val '' S)
  simpa [lift_value,hv,Set.preimage_image_eq _ Subtype.val_injective] using hh

lemma restrict_imset (E : Edges V) {v : V} {S : Set V} (hv : v ∉ S) :
    imset (restrict E v) (Subtype.val ⁻¹' S) = imset E S := by
  have h : (∃ j, Witness (restrict E v) (Subtype.val ⁻¹' S) j) ↔ ∃ j, Witness E S j := by
    constructor
    · rintro ⟨j,hj,h⟩
      exact ⟨j,hj,fun i hi hij => h ⟨i,ne_of_mem_of_not_mem hi hv⟩ hi (fun he => hij (congrArg Subtype.val he))⟩
    · rintro ⟨j,hj,h⟩
      exact ⟨⟨j,ne_of_mem_of_not_mem hj hv⟩,hj,fun i hi hij => h i hi (fun he => hij (Subtype.ext he))⟩
  simp only [imset,h]

lemma restrict_lift (E : Edges V) (v : V) (H : Edges (Del v)) :
    restrict (liftEdges E v H) v = H := by
  funext i j
  simp [restrict,liftEdges,i.property,j.property]

end SinkEdge

namespace SinkEdge
open Set Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma lift_imset_eq {E : Edges V} (hE : DAG E) {v : V} {H : Edges (Del v)}
    (h : Skel H = restrict (Skel E) v) :
    liftImset E v (imset H) = imset (liftEdges E v H) := by
  funext S
  rw [lift_value]
  split_ifs with hv
  · exact sink_imsets_on ((makeSink_skel hE v).trans (lift_skel hE h).symm)
      (makeSink_is_sink E v) (lift_sink E v H) hv
  · rw [← restrict_imset (liftEdges E v H) hv, restrict_lift]

lemma lift_restrict_imset {E F : Edges V} {v : V}
    (hF : BinaryEdge.Matches {S : Set V | v ∈ S} (imset (makeSink E v)) (imset F)) :
    liftImset E v (imset (restrict F v)) = imset F := by
  funext S
  rw [lift_value]
  split_ifs with hv
  · exact (hF S hv).symm
  · exact restrict_imset F hv

lemma lift_cim_eq_face {E : Edges V} (hE : DAG E) (v : V) :
    liftImset E v '' cim (restrict (Skel E) v) = convexHull ℝ
      ({x | ∃ H : Edges V, DAG H ∧ Skel H = Skel E ∧ x = imset H} ∩
        {x | BinaryEdge.Matches {S : Set V | v ∈ S} (imset (makeSink E v)) x}) := by
  unfold cim
  rw [AffineMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨H,hD,hS,rfl⟩,rfl⟩
    rw [lift_imset_eq hE hS]
    exact ⟨⟨_,lift_dag hD,lift_skel hE hS,rfl⟩,fun S h => sink_imsets_on
      ((lift_skel hE hS).trans (makeSink_skel hE v).symm)
      (lift_sink E v H) (makeSink_is_sink E v) h⟩
  · rintro ⟨⟨F,hD,hS,rfl⟩,hM⟩
    refine ⟨imset (restrict F v),⟨_,restrict_dag v hD,?_,rfl⟩,lift_restrict_imset hM⟩
    exact congrArg (fun G => restrict G v) hS

theorem lift_cim_isExtreme {E : Edges V} (hE : DAG E) (v : V) :
    IsExtreme ℝ (cim (Skel E)) (liftImset E v '' cim (restrict (Skel E) v)) := by
  rw [lift_cim_eq_face hE v]
  exact BinaryEdge.fixed_coordinates_face
    (P := {x | ∃ H : Edges V, DAG H ∧ Skel H = Skel E ∧ x = imset H})
    (by rintro x ⟨H,_,_,rfl⟩; exact binary H) _ (binary (makeSink E v))

end SinkEdge
#print axioms SinkEdge.lift_cim_isExtreme

namespace SinkEdge
open Set Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

lemma affine_edge {U W : Type*} {P : Set (U → ℝ)} {Q : Set (W → ℝ)}
    (f : (U → ℝ) →ᵃ[ℝ] (W → ℝ)) (hf : Function.Injective f)
    (hFace : IsExtreme ℝ Q (f '' P)) {x y : U → ℝ}
    (hEdge : IsExtreme ℝ P (segment ℝ x y)) :
    IsExtreme ℝ Q (segment ℝ (f x) (f y)) := by
  apply hFace.trans
  rw [←image_segment ℝ f]
  refine ⟨Set.image_mono hEdge.subset,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ hz
  rw [← image_openSegment ℝ f] at hz
  obtain ⟨d,hd,he⟩ := hz
  exact ⟨a,hEdge.left_mem_of_mem_openSegment ha hb hc (hf he ▸ hd),rfl⟩

inductive WalkLE {X : Type*} (P : Set (X → ℝ)) : ℕ → (X → ℝ) → (X → ℝ) → Prop
  | nil (n x) : WalkLE P n x x
  | cons {k x y z} : x ≠ y → IsExtreme ℝ P (segment ℝ x y) →
      WalkLE P k y z → WalkLE P (k+1) x z

lemma WalkLE.weaken {X : Type*} {P : Set (X → ℝ)} {n : ℕ} {x y : X → ℝ}
    (h : WalkLE P n x y) : WalkLE P (n+1) x y := by
  induction h with
  | nil n x => exact .nil _ x
  | cons hn he _ ih => exact .cons hn he ih

lemma WalkLE.lift {U W : Type*} {P : Set (U → ℝ)} {Q : Set (W → ℝ)}
    (f : (U → ℝ) →ᵃ[ℝ] (W → ℝ)) (hf : Function.Injective f)
    (hFace : IsExtreme ℝ Q (f '' P)) {n : ℕ} {x y : U → ℝ}
    (h : WalkLE P n x y) :
    WalkLE Q n (f x) (f y) := by
  induction h with
  | nil n x => exact .nil n (f x)
  | cons hn he _ ih => exact .cons (fun h => hn (hf h)) (affine_edge f hf hFace he) ih

lemma imset_of_small {E F : Edges V} (hcard : Fintype.card V ≤ 2) (hs : Skel E = Skel F) :
    imset E = imset F := by
  classical
  funext S
  have dir (A B : Edges V) (hS : Skel A = Skel B)
      (h : ∃ j, Witness A S j) : ∃ j, Witness B S j := by
    obtain ⟨j,hj,hjA⟩ := h
    by_cases hOther : ∃ i ∈ S, i ≠ j
    · obtain ⟨i,hi,hij⟩ := hOther
      have cover (k : V) : k = i ∨ k = j := by
        by_contra hk
        push_neg at hk
        have hh : ({i,j,k} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        have hi' : i ≠ k := Ne.symm hk.1
        have hj' : j ≠ k := Ne.symm hk.2
        simp [hij,hi',hj'] at hh
        omega
      have hb : Skel B i j := by rw [←hS]; exact Or.inl (hjA i hi hij)
      rcases hb with hb|hb
      · exact ⟨j,hj,fun k _ hk => by rcases cover k with rfl|rfl; exact hb; exact (hk rfl).elim⟩
      · exact ⟨i,hi,fun k _ hk => by rcases cover k with rfl|rfl; exact (hk rfl).elim; exact hb⟩
    · exact ⟨j,hj,fun i hi hij => (hOther ⟨i,hi,hij⟩).elim⟩
  simp only [imset, show (∃ j, Witness E S j) ↔ (∃ j, Witness F S j)
    from ⟨dir E F hs,dir F E hs.symm⟩]

lemma has_sink [Nonempty V] {F : Edges V} (h : DAG F) : ∃ v, Sink F v := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  exact ⟨v,fun i hi => (not_lt_of_ge (hv i (Finset.mem_univ i))) (hr v i hi)⟩

lemma del_card (v : V) : Fintype.card (Del v) = Fintype.card V - 1 := by
  simp [Fintype.card_subtype_compl]

def TriangleFree (G : Edges V) : Prop :=
  ∀ v i j, G i v → G j v → i ≠ j → ¬ G i j

theorem triangle_free_walk_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (E F : Edges V), DAG E → DAG F → Skel E = Skel F → TriangleFree (Skel E) →
      WalkLE (cim (Skel E)) (n-2) (imset E) (imset F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hCard E F hE hF hEq hTri
    by_cases hn : n ≤ 2
    · rw [imset_of_small (hCard.trans_le hn) hEq]
      exact .nil _ _
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,hSink⟩ := has_sink hF
    let H := makeSink E v
    have hH := makeSink_dag hE v
    have hSk := makeSink_skel hE v
    have hDel : Fintype.card (Del v) = n-1 := (del_card v).trans (congrArg (·-1) hCard)
    have hRest : Skel (restrict H v) = Skel (restrict F v) :=
      congrArg (fun G => restrict G v) (hSk.trans hEq)
    have hRestE : Skel (restrict H v) = restrict (Skel E) v :=
      congrArg (fun G => restrict G v) hSk
    have hTri' : TriangleFree (Skel (restrict H v)) := by
      rw [hRestE]
      intro w i j hi hj hne
      exact hTri w i j hi hj (fun he => hne (Subtype.ext he))
    have hp := ih (n-1) (by omega) (Del v) hDel
      (restrict H v) (restrict F v) (restrict_dag v hH) (restrict_dag v hF) hRest hTri'
    rw [hRestE] at hp
    have hp' := hp.lift (liftImset E v) (lift_injective E v) (lift_cim_isExtreme hE v)
    have ha : liftImset E v (imset (restrict H v)) = imset H :=
      lift_restrict_imset (fun _ _ => rfl)
    have hb : liftImset E v (imset (restrict F v)) = imset F :=
      lift_restrict_imset (fun S h => sink_imsets_on (hEq.symm.trans hSk.symm)
        hSink (makeSink_is_sink E v) h)
    rw [ha,hb] at hp'
    have hNat : n-1-2+1 = n-2 := by omega
    rw [←hNat]
    rcases all_triangle_free_sink_moves hE v (hTri v) with he|he
    · rw [he]
      exact hp'.weaken
    · by_cases heq : imset E = imset H
      · rw [heq]
        exact hp'.weaken
      exact .cons heq he hp'

theorem triangle_free_diameter_le {E F : Edges V} (hE : DAG E) (hF : DAG F)
    (hEq : Skel E = Skel F) (hTri : TriangleFree (Skel E)) :
    WalkLE (cim (Skel E)) (Fintype.card V-2) (imset E) (imset F) :=
  triangle_free_walk_aux _ V rfl E F hE hF hEq hTri

end SinkEdge
#print axioms SinkEdge.triangle_free_diameter_le

namespace SinkEdge
open Set
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The walk bound holds for every pair of polytope vertices, not only named representatives. -/
theorem triangle_free_polytope_walk {G : Edges V} (hTri : TriangleFree G)
    {x y : Set V → ℝ} (hx : x ∈ (cim G).extremePoints ℝ)
    (hy : y ∈ (cim G).extremePoints ℝ) :
    WalkLE (cim G) (Fintype.card V-2) x y := by
  obtain ⟨E,hE,hEG,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨F,hF,hFG,rfl⟩ := extremePoints_convexHull_subset hy
  rw [←hEG] at hTri ⊢
  exact triangle_free_diameter_le hE hF (hEG.trans hFG.symm) hTri
end SinkEdge
#print axioms SinkEdge.triangle_free_polytope_walk
