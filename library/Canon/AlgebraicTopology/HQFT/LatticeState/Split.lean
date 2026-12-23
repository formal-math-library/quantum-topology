import Canon.AlgebraicTopology.HQFT.Lattice.Theory
import Canon.AlgebraicTopology.HQFT.LatticeState

open scoped Manifold TensorProduct DirectSum
open Set Topology Topology.CWComplex

universe u v

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  {X : Type v} [TopologicalSpace X] {x : X}

namespace ComplementaryLemmas

/-- The CW-decompositions `dM`, `dN`, `dP` of `M`, `N` and of their disjoint union `P` (along `D`)
are compatible: the canonically oriented edges of `P` are the `D`-images of those of `M` and of `N`
(the bijection `e`), and the characteristic enriched π-systems `(ω, g)` on `P` are the pairs of such
systems on `M` and on `N` (the bijection `σ`), by restriction: `ω` and `ωg` take the same values at
corresponding base vertices and edges.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 1.
Catalogue: qt-con-a-m-the-lattice-state-module-of-a-1-dimensional-x-manifold. -/
def IsDisjointUnionDecomposition {M N P : HQFT.XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)] (D : M.DisjointUnion N P)
    (dM : M.OrientedCWDecomposition) (dN : N.OrientedCWDecomposition)
    (dP : P.OrientedCWDecomposition) : Prop :=
  ∃ (e : cell (univ : Set P.M) 1 ≃ cell (univ : Set M.M) 1 ⊕ cell (univ : Set N.M) 1)
    (σ : P.CharacteristicEnrichedSystem ≃
      M.CharacteristicEnrichedSystem × N.CharacteristicEnrichedSystem),
    (∀ a, HQFT.IsEdgeImage D.i (e.symm (.inl a), dP.positive (e.symm (.inl a)))
        (a, dM.positive a) ∧
      ∀ s, s.1.induced (e.symm (.inl a), dP.positive (e.symm (.inl a))) =
        (σ s).1.1.induced (a, dM.positive a)) ∧
    (∀ b, HQFT.IsEdgeImage D.j (e.symm (.inr b), dP.positive (e.symm (.inr b)))
        (b, dN.positive b) ∧
      ∀ s, s.1.induced (e.symm (.inr b), dP.positive (e.symm (.inr b))) =
        (σ s).2.1.induced (b, dN.positive b)) ∧
    (∀ (v : M.baseVertices) (w : P.baseVertices), (w.1.1 : P.M) = D.i v.1.1 →
      ∀ s, s.1.ω w = (σ s).1.1.ω v) ∧
    ∀ (v : N.baseVertices) (w : P.baseVertices), (w.1.1 : P.M) = D.j v.1.1 →
      ∀ s, s.1.ω w = (σ s).2.1.ω v

open scoped Classical in
/-- The splitting `A(P) ≅ A(M) ⊗ A(N)` of the lattice state module of a disjoint union
`P = M ⊔ N`: the summand of `(ω, g)` goes to the tensor product of those of its restrictions, with
the tensor factors over the edges of `P` sorted into those over `M` and those over `N`.
See more: turaev-hqft-dimension-2-group-algebras, §9.4, Step 1.
Catalogue: qt-con-a-m-the-lattice-state-module-of-a-1-dimensional-x-manifold. -/
def latticeStateSplit {M N P : HQFT.XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]
    [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)] {D : M.DisjointUnion N P}
    {dM : M.OrientedCWDecomposition} {dN : N.OrientedCWDecomposition}
    {dP : P.OrientedCWDecomposition} (hD : IsDisjointUnionDecomposition D dM dN dP)
    (𝒜 : π → Submodule K L) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) :
    dP.latticeStateModule 𝒜 φ ≃ₗ[K] dM.latticeStateModule 𝒜 φ ⊗[K] dN.latticeStateModule 𝒜 φ :=
  DirectSum.lequivCongrLeft K hD.choose_spec.choose ≪≫ₗ
    DFinsupp.mapRange.linearEquiv (fun p =>
      splitTensor hD.choose
        (S := fun e => 𝒜 (φ ((hD.choose_spec.choose.symm p).1.induced (e, dP.positive e))))
        (S₁ := fun e => 𝒜 (φ (p.1.1.induced (e, dM.positive e))))
        (S₂ := fun e => 𝒜 (φ (p.2.1.induced (e, dN.positive e))))
        (fun a => congrArg (fun g => 𝒜 (φ g))
          (((hD.choose_spec.choose_spec.1 a).2 _).trans (by rw [Equiv.apply_symm_apply])))
        fun b => congrArg (fun g => 𝒜 (φ g))
          (((hD.choose_spec.choose_spec.2.1 b).2 _).trans (by rw [Equiv.apply_symm_apply]))) ≪≫ₗ
    (TensorProduct.directSum K K (fun s : M.CharacteristicEnrichedSystem =>
      dM.stateModule 𝒜 φ s.1) fun s : N.CharacteristicEnrichedSystem =>
        dN.stateModule 𝒜 φ s.1).symm

end ComplementaryLemmas

end
