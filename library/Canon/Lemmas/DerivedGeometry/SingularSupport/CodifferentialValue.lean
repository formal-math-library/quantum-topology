import Canon.DerivedGeometry.SingularityPullback
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.DegreeTwoClass

/-!
# Values of the singular codifferential on linear functions

A point of the singularities of `Z` over `Z'` is a semilinear function on the classes of degree two
along the map of algebras, so the values of the singular codifferential are read on classes.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.4.

## Main results

* `DerivedGeometry.DG.isCodifferentialValue_iff`: the values, by semilinear functions;
* `DerivedGeometry.DG.IsCodifferentialValue.apply_eq`: they agree on related classes.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  [Fact (IsSemifree R')] {φ : R ⟶ R'} {K K' : Type u} [CommRing K] [CommRing K'] {γ : K →+* K'}
  {ev : zeroHomology R →+* K} {ev' : zeroHomology R' →+* K'} {B : singularityFunctionals ev}
  {B' : singularityFunctionals ev'}

/-- The singular codifferential on points, by functions on the classes along `φ`. -/
theorem isCodifferentialValue_iff : IsCodifferentialValue φ γ B B' ↔
    ∃ l : DegreeTwoClassAlong φ →+ K', (∀ r ζ, l (r • ζ) = ev' r * l ζ) ∧
      (∀ ξ, l (pullbackClass φ ξ) = γ (B.1 ξ)) ∧ ∀ ξ', l (tangentClassMap φ ξ') = B'.1 ξ' := by
  refine ⟨fun ⟨x, hx, h, h'⟩ => ⟨x.toAddMonoidHom.comp (SymmetricAlgebra.ι _ _).toAddMonoidHom,
    fun r ζ => ?_, fun ξ => ?_, fun ξ' => ?_⟩, fun ⟨l, hl, h, h'⟩ => ?_⟩
  · show x (SymmetricAlgebra.ι _ _ (r • ζ)) = _
    rw [map_smul, Algebra.smul_def, map_mul, hx]
    rfl
  · exact (congrArg x (singularityProjection_ι φ ξ)).symm.trans (h ξ)
  · exact (congrArg x (singularCodifferential_ι φ ξ')).symm.trans (h' ξ')
  let := ev'.toAlgebra
  let x : SingularityRingAlong φ →ₐ[zeroHomology R'] K' :=
    SymmetricAlgebra.lift { toFun := l, map_add' := map_add l, map_smul' := hl }
  refine ⟨x.toRingHom, x.commutes, fun ξ => ?_, fun ξ' => ?_⟩
  · exact (congrArg x (singularityProjection_ι φ ξ)).trans
      ((SymmetricAlgebra.lift_ι_apply _ _).trans (h ξ))
  · exact (congrArg x (singularCodifferential_ι φ ξ')).trans
      ((SymmetricAlgebra.lift_ι_apply _ _).trans (h' ξ'))

/-- Functionals that correspond under the singular codifferential agree on related classes. -/
theorem IsCodifferentialValue.apply_eq (h : IsCodifferentialValue φ γ B B') {ξ : DegreeTwoClass R}
    {ξ' : DegreeTwoClass R'} (hξ : IsRelatedClass φ ξ ξ') : B'.1 ξ' = γ (B.1 ξ) :=
  h.elim fun x hx => (hx.2.2 ξ').symm.trans ((congrArg x hξ).trans (hx.2.1 ξ))

end DerivedGeometry.DG
