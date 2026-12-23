import Canon.FusionTheory.LevinWen

/-!
# The Hilbert space of the Levin–Wen model

The Levin–Wen model of a fusion theory `T` on a combinatorial map `Γ` has one local space for
each edge and each vertex of `Γ`, with the basis `T.SiteBasis Γ x` at the site `x`. Its Hilbert
space `T.LevinWenSpace Γ` is the tensor product of these local spaces: the configurations, which
choose a basis state at every site, are an orthonormal basis of it. It is the space on which the
vertex operators, the plaquette operators and the Hamiltonian of the model act.
-/

namespace FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}

/-- The Hilbert space of the Levin–Wen model of the theory `T` on the map `Γ`: the tensor product
of the local spaces of the edges and of the vertices of `Γ`. A configuration gives to every site
`x`, an edge or a vertex, a basis state in `T.SiteBasis Γ x`, and the space is the space of the
complex functions on the set of configurations, with the inner product for which the
configurations are an orthonormal basis.

The local space of an edge has the labels as a basis. The local space of a vertex is spanned by
the splitting vectors that a vertex has to record: its basis is the blank state, for the triples
of labels whose splitting space has no more than one basis vector, and the basis vectors of the
splitting spaces of the triples that have more than one; it is `ℂ` in a theory without fusion
multiplicities. For such a theory the space is the tensor product of one copy of `ℂ^N` for each
edge, where `N` is the number of labels; in general its dimension is
`N ^ |E| * (1 + m) ^ |V|`, where `m` is the number of these basis vectors.

A basis vector is written by directing the edges and labelling them, and reversing the direction
of an edge replaces its label by the dual label. The inner product of two product states is the
product of the inner products of their factors. The vertex operators, the plaquette operators
and the Hamiltonian of the model are operators on this space, and the ground space of the
Hamiltonian, the code space of the model, is a subspace of it.

See more: koenig-kuperberg-reichardt-tv-codes p.31 ; koenig-kuperberg-reichardt-tv-codes p.26
Convention: the source's boundary labels are on virtual edges without qudits: no part of this space. No multiplicities: the vertex factors are ℂ and the space is the source's, a qudit per edge. Else its triangles (our vertices) need qudits: here the span of the splitting vectors. Other valences: no claim. -/
def LevinWenSpace [Finite D] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) : Type _ :=
  EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)

noncomputable instance instNormedAddCommGroupLevinWenSpace [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) : NormedAddCommGroup (T.LevinWenSpace Γ) :=
  PiLp.normedAddCommGroup 2 _

noncomputable instance instInnerProductSpaceLevinWenSpace [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) : InnerProductSpace ℂ (T.LevinWenSpace Γ) :=
  PiLp.innerProductSpace _

end FusionTheory
