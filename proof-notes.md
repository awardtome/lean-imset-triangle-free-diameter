# Forced sink edges and triangle-free characteristic imset polytopes

Let G be a finite simple graph and P(G) the convex hull of characteristic imsets c_D of DAG orientations D of G. Let D↓v reverse every outgoing arrow of v, leaving all other arrows unchanged. This is still a DAG on G: any directed cycle would be disjoint from the new sink v and hence would already have existed.

## Closed-neighborhood certificate

Suppose v is the unique universal vertex of the induced graph G[N[v]]. Write x=c_D and y=c_{D↓v}. They agree on subsets not containing v. The coordinate N[v] of an imset on G is 1 exactly when its DAG orientation makes v a sink: any witness of this coordinate is necessarily universal in G[N[v]], and the only possible witness is v. If x≠y, this coordinate is 0 at x and 1 at y. In the face fixing the agreeing coordinates of x,y, any vertex with N[v] coordinate 1 agrees with y both on subsets containing v (the sink pattern depends only on G) and on subsets avoiding v (fixed by the face). Hence only y has that coordinate 1.

In general, in a binary polytope, fix all coordinates where distinct endpoints agree. Complement the differing coordinates where x is 1, making x all zero and y all one on the remaining d coordinates. If exactly y has 1 at a distinguished remaining coordinate j, put weight d−1 there and −1 at the other d−1 coordinates. The only maximizers are x,y: they both score zero; each other vertex has j=0 and at least one other 1. The face of maximizers is precisely [x,y], an edge.

## Leaf case

If v has unique neighbor u, the operation is either unchanged or reverses v→u. The published single-edge reversal theorem (Restadh, Theorem 2.1; Linusson–Restadh–Solus, Proposition 3.2 in the citation used there) applies. Directly, when the imset changes, let S={u}∪Pa_D(u), of size at least three. Among coordinates involving v the only changed coordinates are subsets T of S with u,v∈T and |T|≥3: they are 1 at x and 0 at y, because only u can witness them before the move and v has no outgoing arrow afterward. If a vertex in the agreement face has c(S)=1, the witness must be u, so those changing coordinates are all 1; the vertex is therefore x. The same binary certificate applies with endpoints swapped. An isolated v leaves the imset unchanged.

## Diameter consequence
The main diameter bound below is formalized in `TriangleFreeDiameter.lean`, including the passage to all extreme points of the actual convex hull. The separate vertex-cover bound is a mathematical corollary here, not part of this Lean verification.

For each v, the imsets admitting v as a sink have the same coordinate pattern on sets containing v. This pattern is 1 precisely when all other members are neighbors of v. The pattern defines an exposed face F_v of P(G); any matching imset is the imset of the sink extension of its restriction to G−v. Restriction identifies F_v affinely with P(G−v).

If G is triangle-free, every v of degree at least two satisfies the closed-neighborhood criterion. Thus one edge or no move suffices to enter F_v from any starting vertex. Given start x and target y, take a sink v of a DAG representing y, enter F_v, and recurse within F_v. Deleting vertices preserves triangle-freeness, and all two-vertex fixed skeleton polytopes are points. Therefore diam(P(G))≤n−2 for n≥2.

A second upper bound is 2τ(G), where τ is minimum vertex cover size. Fix an ordering of a minimum vertex cover C. From any starting vertex, force the last member of C to become a sink, then the penultimate within the induced graph on the remaining vertices, and so forth. The fixed sink extension at each step is an affine face inclusion and preserves edges. It routes any vertex in at most |C| steps to the same imset: the vertices outside C form an independent set; all remaining arrows are dictated by C's order and point toward later vertices in the order that puts the independent set first. Concatenate two paths through this common point.

Closest checked sources: https://arxiv.org/html/2302.03647#S2 and https://arxiv.org/abs/2209.07579. Known general |E| and tree bounds are distinct. Further literature review needed before priority claims.
