/-
An admissible theory in finite-dimensional spaces, read in all vector spaces.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.DGGPR.UniversalConstruction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Forgetting finite dimension

An admissible theory with values in finite-dimensional vector spaces is one with values in all
vector spaces.

## Main results

* `DefectTQFT.exists_moduleCat_of_fgModuleCat`.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k]

/-- An admissible theory of finite-dimensional spaces gives one in `ModuleCat`, with the same
spaces, spanning vectors, separating covectors and closed values. -/
theorem exists_moduleCat_of_fgModuleCat {objF : DecoratedSurface C → FGModuleCat.{w} k}
    {mapF : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      M.IsAdmissible → (objF S ⟶ objF T)}
    {μF : ∀ S T : DecoratedSurface C, objF S ⊗ objF T ≅ objF (S.sum T)}
    {uF : 𝟙_ (FGModuleCat.{w} k) ≅ objF DecoratedSurface.empty}
    (h : IsAdmissibleTQFT objF mapF μF uF) (hU : DGGPR.IsUniversalConstruction objF mapF uF)
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hval : ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (hX : X.IsAdmissible),
        uF.hom ≫ mapF X hX ≫ uF.inv = Z X • 𝟙 (𝟙_ (FGModuleCat.{w} k))) :
    ∃ (obj : DecoratedSurface C → ModuleCat.{w} k)
      (mapA : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty),
      IsAdmissibleTQFT obj mapA μ u ∧
      (∀ S, Module.Finite k (obj S)) ∧
      (∀ S : DecoratedSurface C,
        Submodule.span k {x : obj S | ∃ (M : DecoratedCobordism DecoratedSurface.empty S)
          (hM : M.IsAdmissible), x = (u.hom ≫ mapA M hM).hom (1 : k)} = ⊤) ∧
      (∀ (S : DecoratedSurface C) (x : obj S),
        (∀ (N : DecoratedCobordism S DecoratedSurface.empty) (hN : N.IsAdmissible),
          (mapA N hN).hom x = 0) → x = 0) ∧
      ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (hX : X.IsAdmissible),
          u.hom ≫ mapA X hX ≫ u.inv = Z X • 𝟙 (𝟙_ (ModuleCat.{w} k)) := by
  let ι := (ModuleCat.isFG.{w} k).ι
  refine ⟨fun S => (objF S).obj, fun M hM => (mapF M hM).hom,
    fun S T => ι.mapIso (μF S T), ι.mapIso uF, ?_, fun S => (objF S).property,
    fun S => (hU S).1, fun S x hx => (hU S).2 x hx, fun X hX => congrArg (·.hom) (hval X hX)⟩
  constructor
  case map_comp => exact fun M₁ M₂ X h₁ h₂ h' hX => congrArg (·.hom) (h.map_comp M₁ M₂ X h₁ h₂ h' hX)
  case μ_natural =>
    exact fun M M' X hM hM' hX hU' => congrArg (·.hom) (h.μ_natural M M' X hM hM' hX hU')
  case map_congr => exact fun M M' h₁ h₂ hd => congrArg (·.hom) (h.map_congr M M' h₁ h₂ hd)
  case map_id => exact fun S I hI h' => congrArg (·.hom) (h.map_id S I hI h')
  case associativity => exact fun S T U A hA hc => congrArg (·.hom) (h.associativity S T U A hA hc)
  case left_unitality => exact fun S L hL hc => congrArg (·.hom) (h.left_unitality S L hL hc)
  case right_unitality => exact fun S R hR hc => congrArg (·.hom) (h.right_unitality S R hR hc)
  case braided => exact fun S T B hB hc => congrArg (·.hom) (h.braided S T B hB hc)

end DefectTQFT

end
