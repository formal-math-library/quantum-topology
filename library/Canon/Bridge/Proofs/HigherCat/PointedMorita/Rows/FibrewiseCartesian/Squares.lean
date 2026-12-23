/-
Homotopy pullback squares of pullbacks of Kan fibrations and of cores.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.MonomorphismLifting
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.CoreFibration
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers

/-!
# Homotopy pullback squares over a common base

A homotopy pullback square of Kan fibrations over a common base pulls back to a homotopy pullback
square along every map of Kan complexes into the base. A pullback square of quasicategories is
one of cores when one leg is a Kan fibration of cores.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_of_isPullback_over`
* `InfinityCat.isPullback_coreMap`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat.Bridge

/-- The square of pullbacks of a map of Kan fibrations over a common base is a homotopy pullback
square. -/
theorem isHomotopyPullback_map_isPullback {W X B T W' X' : SSet.{u}} [SSet.KanComplex W]
    [SSet.KanComplex X] [SSet.KanComplex B] [SSet.KanComplex T] {pW : W ⟶ B} {pX : X ⟶ B}
    [Fibration pW] [Fibration pX] {t : T ⟶ B} {iW : W' ⟶ W} {qW : W' ⟶ T} {iX : X' ⟶ X}
    {qX : X' ⟶ T} (sW : IsPullback iW qW pW t) (sX : IsPullback iX qX pX t) {a : W ⟶ X}
    (ha : a ≫ pX = pW) {a' : W' ⟶ X'} (h₁ : a' ≫ iX = iW ≫ a) (h₂ : a' ≫ qX = qW) :
    IsHomotopyPullback a' iW iX a := by
  refine (isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_isPullback_of_fibration_left sX)) h₁).2 ?_
  rw [h₂, ha]
  exact (isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_isPullback_of_fibration_left sW)

/-- A homotopy pullback square of Kan fibrations over a common base pulls back to one. -/
theorem isHomotopyPullback_of_isPullback_over {W X Y Z B T W' X' Y' Z' : SSet.{u}}
    [SSet.KanComplex W] [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    [SSet.KanComplex B] [SSet.KanComplex T] {pW : W ⟶ B} {pX : X ⟶ B} {pY : Y ⟶ B} {pZ : Z ⟶ B}
    [Fibration pW] [Fibration pX] [Fibration pY] [Fibration pZ] {t : T ⟶ B}
    {iW : W' ⟶ W} {qW : W' ⟶ T} {iX : X' ⟶ X} {qX : X' ⟶ T} {iY : Y' ⟶ Y} {qY : Y' ⟶ T}
    {iZ : Z' ⟶ Z} {qZ : Z' ⟶ T} (sW : IsPullback iW qW pW t) (sX : IsPullback iX qX pX t)
    (sY : IsPullback iY qY pY t) (sZ : IsPullback iZ qZ pZ t)
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hb : b ≫ pY = pW) (hf : f ≫ pZ = pX)
    (h : IsHomotopyPullback a b f g)
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (ha₁ : a' ≫ iX = iW ≫ a) (ha₂ : a' ≫ qX = qW) (hb₁ : b' ≫ iY = iW ≫ b)
    (hb₂ : b' ≫ qY = qW) (hf₁ : f' ≫ iZ = iX ≫ f) (hf₂ : f' ≫ qZ = qX)
    (hg₁ : g' ≫ iZ = iY ≫ g) (hg₂ : g' ≫ qZ = qY) : IsHomotopyPullback a' b' f' g' := by
  have w : a' ≫ f' = b' ≫ g' := by
    refine sZ.hom_ext ?_ ?_
    · rw [Category.assoc, hf₁, reassoc_of% ha₁, h.w, Category.assoc, hg₁, reassoc_of% hb₁]
    · rw [Category.assoc, hf₂, ha₂, Category.assoc, hg₂, hb₂]
  refine (isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_map_isPullback sX sZ hf hf₁ hf₂)) w).2 ?_
  rw [ha₁, hg₁]
  exact ((isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_map_isPullback sW sY hb hb₁ hb₂)).paste h

end HigherCat.Bridge

namespace InfinityCat

/-- A pullback square of quasicategories gives one of cores if one leg is a Kan fibration of
cores. -/
theorem isPullback_coreMap {S S₁ S₂ S₀ : SSet.{u}} [SSet.Quasicategory S] [SSet.Quasicategory S₁]
    [SSet.Quasicategory S₂] [SSet.Quasicategory S₀] {f₁ : S ⟶ S₁} {f₂ : S ⟶ S₂} {g₁ : S₁ ⟶ S₀}
    {g₂ : S₂ ⟶ S₀} (sq : IsPullback f₁ f₂ g₁ g₂) [Fibration (coreMap g₂)] :
    IsPullback (coreMap f₁) (coreMap f₂) (coreMap g₁) (coreMap g₂) := by
  let e : ∀ (Q : SSet.{u}) [SSet.Quasicategory Q], (core Q : SSet.{u}) ≅ (SSet.core Q : SSet.{u}) :=
    fun Q _ =>
      ⟨SSet.Subcomplex.homOfLE (core_eq_core Q).le, SSet.Subcomplex.homOfLE (core_eq_core Q).ge,
        rfl, rfl⟩
  have : Fibration (SSet.coreMap g₂) := by
    rw [show SSet.coreMap g₂ = (e S₂).inv ≫ coreMap g₂ ≫ (e S₀).hom from
      (cancel_mono (SSet.core S₀).ι).1 rfl]
    have : IsIso (e S₂).inv := (e S₂).isIso_inv
    have : IsIso (e S₀).hom := (e S₀).isIso_hom
    infer_instance
  have := SSet.kanComplex_core_of_quasicategory S₁
  exact (HigherCat.Bridge.isPullback_coreMap_of_isPullback sq).of_iso (e S).symm (e S₁).symm
    (e S₂).symm (e S₀).symm rfl rfl rfl rfl

end InfinityCat
