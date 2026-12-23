/-
Residual fields and states of disjoint unions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SumForms

/-!
# Residual fields and states of disjoint unions

The residual fields of a disjoint union are pairs of residual fields of its two parts, with the
propagators of the parts and none between them.  Two states give their product on the union.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.disjointUnion`: the residual fields of a disjoint union.
* `FieldTheoryResults.BVBFV.productState`: the product of two states.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV.DisjointUnion QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ : PolarisedManifold n}

/-- The **residual fields and gauge-fixing data of a disjoint union**: the direct product of those
of the two parts.  Each form is extended by zero to the other part, the differential is that of the
parts, and the propagator is that of each part and zero between them.  Its residual fields, by
restriction, are the pairs of residual fields of the parts
(`QuantisationTheory.BVBFV.Union.isUnionSpace_disjointUnion`).

See more: cmr-perturbative-quantum-gauge p.14
See more: cmr-perturbative-quantum-gauge p.22
See more: standard textbooks -/
def ResidualSpace.disjointUnion (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂) :
    ResidualSpace (P₁.disjointUnion P₂) where
  Res := W₁.Res ⊕ W₂.Res
  deg := Sum.elim W₁.deg W₂.deg
  deg_le := (unionSpace (unionGluing P₁ P₂) W₁ W₂).deg_le
  chi := sumChi W₁ W₂
  chiDual := sumChiDual W₁ W₂
  duality := sumChi_eq W₁ W₂ ▸ sumChiDual_eq W₁ W₂ ▸ unionDuality _ W₁ W₂
  differential := unionDifferential W₁ W₂
  differential_eq_zero := (unionSpace (unionGluing P₁ P₂) W₁ W₂).differential_eq_zero
  extDeriv_chi := sumChi_eq W₁ W₂ ▸ extDeriv_unionChi _ W₁ W₂
  extDeriv_chiDual := sumChiDual_eq W₁ W₂ ▸ extDeriv_unionChiDual _ W₁ W₂
  exists_cycle := sumChi_eq W₁ W₂ ▸ exists_unionCycle _ W₁ W₂
  exists_primitive := sumChi_eq W₁ W₂ ▸ exists_unionPrimitive _ W₁ W₂
  propagator := sumPairs W₁.propagator W₂.propagator
  smooth_propagator := unionPairForm_unionGluing W₁.propagator W₂.propagator ▸
    (unionSpace (unionGluing P₁ P₂) W₁ W₂).smooth_propagator
  propagator_aPart := unionPairForm_unionGluing W₁.propagator W₂.propagator ▸
    unionPropagator_aPart _ W₁ W₂
  propagator_bPart := unionPairForm_unionGluing W₁.propagator W₂.propagator ▸
    unionPropagator_bPart _ W₁ W₂
  extDeriv_propagator := unionPairForm_unionGluing W₁.propagator W₂.propagator ▸ sumChi_eq W₁ W₂ ▸
    sumChiDual_eq W₁ W₂ ▸ extDeriv_unionPropagator _ W₁ W₂
  propagator_sphere := unionPairForm_unionGluing W₁.propagator W₂.propagator ▸
    unionPropagator_sphere _ W₁ W₂

variable {ι : Type} {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}

/-- The **product of two states** `ψ₁ ⊗ ψ₂` on the disjoint union: the graded product of the two
functionals, each of the boundary and residual fields of its own part. For BF and split Chern–Simons
theory it is a state of the disjoint union when the factors are states of the two parts
(`FieldTheoryResults.BVBFV.isSummedState_productState`). The product of two normalised states is normalised,
if the torsion of the union exists in all bases
(`QuantisationTheory.BVBFV.Union.isNormalisedState_productState`).

See more: cmr-perturbative-quantum-gauge p.6
See more: cmr-perturbative-quantum-gauge p.22
See more: standard textbooks -/
def productState
    (ψ₁ : List (compositeSpace n P₁.N ι W₁.Res P₁.aPart W₁.deg).Point → LaurentSeries ℂ)
    (ψ₂ : List (compositeSpace n P₂.N ι W₂.Res P₂.aPart W₂.deg).Point → LaurentSeries ℂ) :
    List (compositeSpace n (P₁.disjointUnion P₂).N ι (W₁.disjointUnion W₂).Res
      (P₁.disjointUnion P₂).aPart (W₁.disjointUnion W₂).deg).Point → LaurentSeries ℂ :=
  tensorState
    (restrictionMap (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) ContMDiff.inl (preimage_inl_aPart P₁ P₂).symm
      Sum.getLeft? fun r r' h => by rw [Sum.getLeft?_eq_some_iff.1 h]; rfl)
    (restrictionMap (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) ContMDiff.inr (preimage_inr_aPart P₁ P₂).symm
      Sum.getRight? fun r r' h => by rw [Sum.getRight?_eq_some_iff.1 h]; rfl)
    ψ₁ ψ₂

end FieldTheoryResults.BVBFV
