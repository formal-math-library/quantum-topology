import Canon.CategoryTheory.Monoidal.Module.TwistedBimodule
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe v u

namespace LeftDualOfClosedBridge

open CategoryTheory MonoidalCategory Opposite

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- When `X` has a left dual `ᘁX` (evaluation `X ⊗ ᘁX ⟶ 𝟙`), the object `*X` of the closed
duality functor is isomorphic to `ᘁX`: both represent `W ↦ Hom(X ⊗ W, 𝟙)`, `ᘁX` through
Mathlib's `tensorLeftHomEquiv`.
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
theorem leftDualOfClosed_iso_leftDual [MonoidalClosed C] (X : C) [HasLeftDual X] :
    Nonempty ((MonoidalClosed.leftDualOfClosed C).obj (op X) ≅ ᘁX) := by
  let p (W : C) : (W ⟶ (MonoidalClosed.leftDualOfClosed C).obj (op X)) ≃ (X ⊗ W ⟶ 𝟙_ C) :=
    ((ihom.adjunction X).homEquiv W (𝟙_ C)).symm
  let e (W : C) : (W ⟶ (MonoidalClosed.leftDualOfClosed C).obj (op X)) ≃ (W ⟶ ᘁX) :=
    ((p W).trans (tensorLeftHomEquiv W (ᘁX) X (𝟙_ C))).trans
      (Iso.homCongr (Iso.refl W) (ρ_ (ᘁX)))
  refine ⟨Yoneda.ext _ _ (fun {W} => e W) (fun {W} => (e W).symm)
    (fun f => (e _).symm_apply_apply f) (fun f => (e _).apply_symm_apply f) ?_⟩
  intro W W' f g
  have h1 : ((ihom.adjunction X).homEquiv W' (𝟙_ C)).symm (f ≫ g) =
      X ◁ f ≫ ((ihom.adjunction X).homEquiv W (𝟙_ C)).symm g :=
    (ihom.adjunction X).homEquiv_naturality_left_symm f g
  have h2 (h : X ⊗ W ⟶ 𝟙_ C) : tensorLeftHomEquiv W' (ᘁX) X (𝟙_ C) (X ◁ f ≫ h) =
      f ≫ tensorLeftHomEquiv W (ᘁX) X (𝟙_ C) h := by
    rw [← Equiv.eq_symm_apply, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  show (Iso.refl W').inv ≫ tensorLeftHomEquiv W' (ᘁX) X (𝟙_ C)
      (((ihom.adjunction X).homEquiv W' (𝟙_ C)).symm (f ≫ g)) ≫ (ρ_ (ᘁX)).hom =
    f ≫ (Iso.refl W).inv ≫ tensorLeftHomEquiv W (ᘁX) X (𝟙_ C)
      (((ihom.adjunction X).homEquiv W (𝟙_ C)).symm g) ≫ (ρ_ (ᘁX)).hom
  rw [h1, h2]
  simp only [Iso.refl_inv, Category.id_comp, Category.assoc]

/-- The chain `Hom(𝟙, *X ⊗ Y) ≅ Hom(X, Y)`, natural in `Y`, when `X` has a left dual `ᘁX`:
through `*X ≅ ᘁX` and Mathlib's `tensorLeftHomEquiv`. This is the left-hand form of the source's
chain for `X*`.
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
theorem leftDualOfClosed_unit_hom [MonoidalClosed C] (X : C) [HasLeftDual X] :
    ∃ e : ∀ Y : C, (𝟙_ C ⟶ (MonoidalClosed.leftDualOfClosed C).obj (op X) ⊗ Y) ≃ (X ⟶ Y),
      ∀ (Y Y' : C) (g : Y ⟶ Y')
        (f : 𝟙_ C ⟶ (MonoidalClosed.leftDualOfClosed C).obj (op X) ⊗ Y),
        e Y' (f ≫ _ ◁ g) = e Y f ≫ g := by
  obtain ⟨i⟩ := leftDualOfClosed_iso_leftDual C X
  refine ⟨fun Y => ((Iso.refl (𝟙_ C)).homCongr (whiskerRightIso i Y)).trans
    ((tensorLeftHomEquiv (𝟙_ C) (ᘁX) X Y).symm.trans ((ρ_ X).homCongr (Iso.refl Y))), ?_⟩
  intro Y Y' g f
  have h (k : 𝟙_ C ⟶ (ᘁX) ⊗ Y) : (tensorLeftHomEquiv (𝟙_ C) (ᘁX) X Y').symm (k ≫ (ᘁX) ◁ g) =
      (tensorLeftHomEquiv (𝟙_ C) (ᘁX) X Y).symm k ≫ g := by
    rw [Equiv.symm_apply_eq, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange, ← Category.assoc f, h]

end LeftDualOfClosedBridge
