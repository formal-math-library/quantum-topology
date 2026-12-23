import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule

/-!
# The induced resolution in degrees `≤ 0`

Over a field the induced resolution of a presheaf of modules, as a complex in degrees `≤ 0`, has
projective stalks in every degree.

## Main results

* `ClassicalLanglands.DerivedTensor.projective_moduleStalk_extendResolution`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace ClassicalLanglands.DerivedTensor

variable {Y : TopCat.{u}} {k : Type u} [Field k]
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (α : constRing Y k ⟶ R)

/-- The terms of the induced resolution extended to degrees `≤ 0` have projective stalks. -/
theorem projective_moduleStalk_extendResolution (M : PresheafOfModules.{u} R) (y : Y) (p : ℤ) :
    Projective ((moduleStalk R y).obj
      (((ComplexShape.embeddingDownNat.extendFunctor _).obj
        ((inducedResolution α).chainComplexFunctor.obj M)).X p)) := by
  by_cases hp : ∃ n : ℕ, -(n : ℤ) = p
  · obtain ⟨n, rfl⟩ := hp
    exact Projective.of_iso ((moduleStalk R y).mapIso
        (((inducedResolution α).chainComplex M).extendXIso ComplexShape.embeddingDownNat
          (i := n) rfl).symm)
      (projective_moduleStalk_resolution α M n)
  · exact ((moduleStalk R y).map_isZero (HomologicalComplex.isZero_extend_X _ _ p
      fun n hn => hp ⟨n, hn⟩)).projective

end ClassicalLanglands.DerivedTensor
