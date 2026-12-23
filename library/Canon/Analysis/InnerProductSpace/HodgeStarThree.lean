import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Basis

/-- **The Hodge star of an oriented three dimensional Euclidean vector space** (Bohn, Chapter I,
Section 1, pdf p. 15): for `k ∈ {0, …, 3}` the linear map `∗ : Λ^kV^* → Λ^{3−k}V^*` on the
exterior powers of the dual of `V`, the isometry uniquely characterised by
`α ∧ ∗β = ⟨α, β⟩ dv_g` for all `α, β ∈ Λ^kV^*`.

The print has `α ∈ Λ^kV^*, β ∈ Λ^{3−k}V^*`; read here as `β ∈ Λ^kV^*` (in our formal reading of the printed form,
`⟨α, β⟩` would pair forms of the degrees `k` and `3 − k` and `α ∧ ∗β` would have degree `2k`;
the displayed map `∗ : Λ^kV^* → Λ^{3−k}V^*` on the same page and `e^i ∧ ∗e^j = δ^{ij} dv_g`,
pdf p. 17, have both forms in one degree).

The scalar product on `Λ^kV^*` is the one induced by `g` through metric duals,
`⟨α, β⟩ = g(v_α, v_β)` in degree one (pdf p. 14); `dv_g = e¹ ∧ e² ∧ e³` for the dual basis
`e¹, e², e³` of any `o`-positive orthonormal basis of `V`.

Construction (ours, not the source's): choose the `o`-positive orthonormal basis `b` obtained from
`stdOrthonormalBasis` by `OrthonormalBasis.adjustToOrientation`, let `e¹, e², e³` be its dual
basis, and send the basis vector `e^I` of `Λ^kV^*` (`I ⊆ {1, 2, 3}` with `k` elements, in
increasing order) to `ε(I) e^{Iᶜ}`, where `ε(I) = ±1` is the sign of the permutation sorting
`I` followed by `Iᶜ`, so that `e^I ∧ e^{Iᶜ} = ε(I) e¹ ∧ e² ∧ e³`.

Also ours: the degree `k : Fin 4`; the map typed as a linear map, with the isometry,
`∗² = id` (pdf p. 15) and the characterisation proved as lemmas rather than built into the type
(no norm stands on `⋀[ℝ]^k (Module.Dual ℝ V)` in Mathlib).

Not claimed here: the extension `∗(iα) = i∗α` to `iΛ^•V^*` (pdf p. 16), the pointwise star on
forms over a 3-manifold, any other dimension.

See more: bohn-intro-sw-3-manifolds, Chapter I, Section 1, pdf p. 15 (printed p. 10), unnumbered.
Catalogue: qt-def-hodge-star-operator-of-an-oriented-three-dimensional-euclidean-space. -/
noncomputable def Orientation.hodgeStarThree {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 3)] (o : Orientation ℝ V (Fin 3))
    (k : Fin 4) :
    ⋀[ℝ]^(k : ℕ) (Module.Dual ℝ V) →ₗ[ℝ] ⋀[ℝ]^(3 - (k : ℕ)) (Module.Dual ℝ V) :=
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_succ 2
  let b : OrthonormalBasis (Fin 3) ℝ V :=
    ((stdOrthonormalBasis ℝ V).reindex
      (finCongr (Fact.out : Module.finrank ℝ V = 3))).adjustToOrientation o
  let e : Module.Basis (Fin 3) ℝ (Module.Dual ℝ V) := b.toBasis.dualBasis
  have hk : 3 - (k : ℕ) + k = Fintype.card (Fin 3) := by
    have := k.isLt
    rw [Fintype.card_fin]
    omega
  (e.exteriorPower (k : ℕ)).constr ℝ fun I =>
    (((Set.powersetCard.permOfDisjoint (s := I) (t := Set.powersetCard.compl hk I)
        disjoint_compl_right).sign : ℤ) : ℝ) •
      e.exteriorPower (3 - (k : ℕ)) (Set.powersetCard.compl hk I)
