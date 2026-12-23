import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedExactSquare
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective

/-!
# Derived direct image is local on the target

Let `f : X ⟶ Y` be a continuous map, `φ : S ⟶ f_* R` a map of sheaves of rings and `V` an open of
`Y` with preimage `U`. The derived direct image of complexes of `R`-modules, computed by
K-injective complexes and restricted to `V`, is the derived direct image along `U ⟶ V` of their
restrictions to `U`.

## Main definitions

* `ClassicalLanglands.derivedPushforwardRestrictModulesIso`.
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (V : Opens Y)
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  [(SheafOfModules.pushforward.{u} φ).Additive]
  [(SheafOfModules.pushforward.{u} (preimageRestrictRingMap f V φ)).Additive]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (restrictSheafRing ((Opens.map f).obj V) R))]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u} (restrictSheafRing V S))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
  [(DerivedCategory.Qh
    (C := SheafOfModules.{u} (restrictSheafRing ((Opens.map f).obj V) R))).IsLeftAdjoint]

/-- **Derived direct image is local on the target.** -/
def derivedPushforwardRestrictModulesIso :
    (DerivedCategory.Qh.rightAdjoint ⋙
        (SheafOfModules.pushforward.{u} φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh) ⋙ (restrictModules V S).mapDerivedCategory ≅
      (restrictModules ((Opens.map f).obj V) R).mapDerivedCategory ⋙
        DerivedCategory.Qh.rightAdjoint ⋙
          (SheafOfModules.pushforward.{u} (preimageRestrictRingMap f V φ)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
  DerivedCategory.rightDerivedExactSquareIso (restrictModules ((Opens.map f).obj V) R)
    (pushforwardRestrictModulesIso f V φ)
    (fun K => by
      have := SheafOfModules.isGrothendieckAbelian R
      obtain ⟨I, η, h⟩ :=
        CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R)
      exact ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩)
    fun I _ => isKInjective_restrictModules _ R I

end ClassicalLanglands
