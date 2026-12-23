import Canon.Lemmas.DefectTQFT.Gray.DualBordisms

/-!
# Laws of closed balls

Stacking closed balls has the product balls as units and is associative.

## Main results

* `DefectTQFT.GrayBordisms.IsCoherent.vcompBalls_idBall`, `idBall_vcompBalls`, `vcompBalls_assoc`.
-/

open CategoryTheory MonoidalCategory

namespace DefectTQFT.GrayBordisms.IsCoherent

universe w uc v u u₀

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
  {B : GrayBordisms.{w, uc, v, u, u₀} C} (hB : B.IsCoherent)
  {a b : B.Obj} {f g : B.Hom₁ a b} {X Y W V : B.Hom₂ f g}
include hB

/-- A product ball on top changes nothing. -/
theorem vcompBalls_idBall (s : 𝟙_ C ⟶ B.sphere X Y) : B.vcompBalls s (B.idBall Y) = s := by
  rw [vcompBalls, MonoidalCategory.tensorHom_def, Category.assoc, hB.vcomp_id,
    rightUnitor_naturality, ← unitors_equal]
  simp

/-- A product ball below changes nothing. -/
theorem idBall_vcompBalls (s : 𝟙_ C ⟶ B.sphere X Y) : B.vcompBalls (B.idBall X) s = s := by
  rw [vcompBalls, MonoidalCategory.tensorHom_def', Category.assoc, hB.id_vcomp,
    leftUnitor_naturality]
  simp

/-- Stacking closed balls is associative. -/
theorem vcompBalls_assoc (s : 𝟙_ C ⟶ B.sphere X Y) (t : 𝟙_ C ⟶ B.sphere Y W)
    (r : 𝟙_ C ⟶ B.sphere W V) :
    B.vcompBalls (B.vcompBalls s t) r = B.vcompBalls s (B.vcompBalls t r) := by
  simp only [vcompBalls]
  calc (λ_ _).inv ≫ (((λ_ _).inv ≫ (s ⊗ₘ t) ≫ B.vcomp) ⊗ₘ r) ≫ B.vcomp
      = (λ_ _).inv ≫ ((λ_ _).inv ▷ _) ≫ ((s ⊗ₘ t) ⊗ₘ r) ≫ (B.vcomp ▷ _) ≫ B.vcomp := by
        rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc]
    _ = (λ_ _).inv ≫ (((λ_ _).inv ▷ _) ≫ (α_ _ _ _).hom) ≫ (s ⊗ₘ (t ⊗ₘ r)) ≫
          (_ ◁ B.vcomp) ≫ B.vcomp := by
        rw [hB.vcomp_assoc, associator_naturality_assoc, Category.assoc]
    _ = (λ_ _).inv ≫ (_ ◁ (λ_ _).inv) ≫ (s ⊗ₘ (t ⊗ₘ r)) ≫ (_ ◁ B.vcomp) ≫ B.vcomp := by
        congr 2
        rw [← cancel_mono (_ ◁ (λ_ (𝟙_ C)).hom), Category.assoc, triangle, ← comp_whiskerRight,
          ← unitors_equal, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_inv_hom]
    _ = (λ_ _).inv ≫ (s ⊗ₘ ((λ_ _).inv ≫ (t ⊗ₘ r) ≫ B.vcomp)) ≫ B.vcomp := by
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc]

end DefectTQFT.GrayBordisms.IsCoherent
