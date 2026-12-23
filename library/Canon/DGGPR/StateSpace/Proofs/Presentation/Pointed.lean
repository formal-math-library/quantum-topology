/-
Values of tests and dimensions on the quotients by the minimal kernel.
-/
import Canon.DGGPR.StateSpace.Proofs.Presentation.Reading

/-!
# Tests on the quotients

A morphism to the empty surface gives a functional on a quotient by the minimal kernel, the value
of a filling followed by it, and over a surface with projective points a bound on the space of the
universal construction is one on the quotient.  A reading of a space is one of every space
isomorphic to it.

## Main definitions

* `FieldTheoryResults.DGGPR.testValue`: the functional of a test.
* `FieldTheoryResults.DGGPR.spaceEquiv`: the isomorphism of an isomorphism of surfaces.
* `FieldTheoryResults.DGGPR.Reading.map`.

## Main results

* `FieldTheoryResults.DGGPR.finrank_pointed_le`: the bound in the terms of a reading.
-/

open CategoryTheory MonoidalCategory TensorCat Canon Canon.SpinTQFT DGGPR DGGPR.Spanning
  DGGPR.StateSpace

noncomputable section

universe v w'

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {L : CobordismLaws C} {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}

/-- The value of the fillings of a surface followed by a morphism to the empty surface. -/
def testValue {T : Cob L} (N : T ⟶ 𝟙_ (Cob L)) : (pointedKernel τ).Space T →ₗ[k] k :=
  Space.evaluate N ∘ₗ toUniversal T

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] in
@[simp]
theorem testValue_classOf {T : Cob L} (N : T ⟶ 𝟙_ (Cob L)) (x : 𝟙_ (Cob L) ⟶ T) :
    testValue N ((pointedKernel τ).classOf x) = τ (x ≫ N) := by
  rw [testValue, LinearMap.comp_apply, toUniversal_classOf, Space.evaluate_vector]

omit [BraidedCategory C] in
/-- **The bound in the terms of a reading.** Over a surface with projective points a bound of the
space of the universal construction by coupons on a row bounds the quotient by bent coupons. -/
theorem finrank_pointed_le {T : Cob L} (hT : HasProjectivePoints T.surface) {Q X : C}
    (h : Module.finrank k (Space τ T) ≤ Module.finrank k (𝟙_ C ⟶ Q ⊗ X)) :
    Module.finrank k ((pointedKernel τ).Space T) ≤ Module.finrank k ((Qᘁ : C) ⟶ X) := by
  rw [(LinearEquiv.ofBijective (toUniversal (τ := τ)
    (P := fun T : Cob L => HasProjectivePoints T.surface) T)
      (bijective_toUniversal hT)).finrank_eq, ← (bend (k := k) Q X).finrank_eq]
  exact h

/-- The isomorphism of quotients of an isomorphism of surfaces. -/
def spaceEquiv {T T' : Cob L} (e : T ≅ T') :
    (pointedKernel τ).Space T ≃ₗ[k] (pointedKernel τ).Space T' :=
  LinearEquiv.ofLinearMap (FillingKernel.map e.hom) (FillingKernel.map e.inv)
    (LinearMap.ext fun v => by simp [FillingKernel.map_map])
    (LinearMap.ext fun v => by simp [FillingKernel.map_map])

/-- A reading carried along an isomorphism of spaces. -/
def Reading.map {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    {V V' : Type w'} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {P : (isProjective C).FullSubcategory} {X : C} (R : Reading t V P X) (e : V ≃ₗ[k] V') :
    Reading t V' P X :=
  { R with
    vec := e ∘ R.vec
    closing := fun j => R.closing j ∘ₗ e.symm.toLinearMap
    closing_vec := fun i j => by simpa using R.closing_vec i j
    finrank_le := e.finrank_eq ▸ R.finrank_le }

end FieldTheoryResults.DGGPR

end
