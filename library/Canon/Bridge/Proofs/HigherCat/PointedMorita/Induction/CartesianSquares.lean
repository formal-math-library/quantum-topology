import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.VertexPowerSegal

/-!
# Homotopy cartesian squares of fibre products and powers

Homotopy fibre products and powers by vertices take three homotopy cartesian squares, respectively
one, to such a square.

## Main statements

* `HigherCat.Bridge.isWeakEquivalence_lift_hoPullback_map`: homotopy fibre products.
* `HigherCat.Bridge.isWeakEquivalence_lift_vertexPower_map`: powers by vertices.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

section Squares

variable {X Y Z X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f₀ : X₀ ⟶ Z₀}
  {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
  {a₁ : X₁ ⟶ X₀} {b₁ : Y₁ ⟶ Y₀} {c₁ : Z₁ ⟶ Z₀} {a₂ : X₂ ⟶ X₀} {b₂ : Y₂ ⟶ Y₀} {c₂ : Z₂ ⟶ Z₀}
  {p₁ : X ⟶ X₁} {p₂ : X ⟶ X₂} {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂} {r₁ : Z ⟶ Z₁} {r₂ : Z ⟶ Z₂}

/-- Homotopy fibre products take three homotopy cartesian squares to one. -/
theorem isWeakEquivalence_lift_hoPullback_map
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X₀]
    [SSet.KanComplex Y₀] [SSet.KanComplex Z₀] [SSet.KanComplex X₁] [SSet.KanComplex Y₁]
    [SSet.KanComplex Z₁] [SSet.KanComplex X₂] [SSet.KanComplex Y₂] [SSet.KanComplex Z₂]
    (hp₁ : f ≫ r₁ = p₁ ≫ f₁) (hq₁ : g ≫ r₁ = q₁ ≫ g₁)
    (hp₂ : f ≫ r₂ = p₂ ≫ f₂) (hq₂ : g ≫ r₂ = q₂ ≫ g₂)
    (hf₁ : f₁ ≫ c₁ = a₁ ≫ f₀) (hg₁ : g₁ ≫ c₁ = b₁ ≫ g₀)
    (hf₂ : f₂ ≫ c₂ = a₂ ≫ f₀) (hg₂ : g₂ ≫ c₂ = b₂ ≫ g₀)
    {wX : p₁ ≫ a₁ = p₂ ≫ a₂} {wY : q₁ ≫ b₁ = q₂ ≫ b₂} {wZ : r₁ ≫ c₁ = r₂ ≫ c₂}
    (hX : IsWeakEquivalence (hoPullback.lift wX)) (hY : IsWeakEquivalence (hoPullback.lift wY))
    (hZ : IsWeakEquivalence (hoPullback.lift wZ))
    (w : hoPullback.map p₁ q₁ r₁ hp₁ hq₁ ≫ hoPullback.map a₁ b₁ c₁ hf₁ hg₁ =
      hoPullback.map p₂ q₂ r₂ hp₂ hq₂ ≫ hoPullback.map a₂ b₂ c₂ hf₂ hg₂) :
    IsWeakEquivalence (hoPullback.lift w) := by
  have h₁ : f ≫ hoPullback.lift wZ =
      hoPullback.lift wX ≫ hoPullback.map f₁ f₂ f₀ hf₁.symm hf₂.symm := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hp₁ hp₂
  have h₂ : g ≫ hoPullback.lift wZ =
      hoPullback.lift wY ≫ hoPullback.map g₁ g₂ g₀ hg₁.symm hg₂.symm := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hq₁ hq₂
  have := kanComplex_hoPullback a₁ a₂
  have := kanComplex_hoPullback b₁ b₂
  have := kanComplex_hoPullback c₁ c₂
  have h := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hX hY hZ h₁ h₂
  rw [← hoPullback.lift_interchange hf₁ hg₁ hf₂ hg₂ hf₁.symm hf₂.symm hg₁.symm hg₂.symm hp₁ hq₁
    hp₂ hq₂ wX wY wZ w h₁ h₂] at h
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h

/-- Powers by vertices take homotopy cartesian squares to homotopy cartesian squares. -/
theorem isWeakEquivalence_lift_vertexPower_map [SSet.KanComplex X] [SSet.KanComplex X₀]
    [SSet.KanComplex X₁] [SSet.KanComplex X₂] (a : SimplexCategoryᵒᵖ)
    {wX : p₁ ≫ a₁ = p₂ ≫ a₂} (hX : IsWeakEquivalence (hoPullback.lift wX))
    (w : (vertexPower.obj a).map p₁ ≫ (vertexPower.obj a).map a₁ =
      (vertexPower.obj a).map p₂ ≫ (vertexPower.obj a).map a₂) :
    IsWeakEquivalence (hoPullback.lift w) := by
  have := kanComplex_hoPullback a₁ a₂
  have h := hX.vertexPower_map a
  have e : hoPullback.lift w ≫ vertexPower.ofHoPullback a _ _ =
      (vertexPower.obj a).map (hoPullback.lift wX) := by
    refine vertexPower.hom_ext fun v => ?_
    refine Eq.trans ?_ (vertexPower.map_π _ v).symm
    rw [Category.assoc, vertexPower.ofHoPullback, vertexPower.lift_π, hoPullback.lift_map,
      hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (vertexPower.map_π _ v) (vertexPower.map_π _ v)
  rw [← e] at h
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h

end Squares

end HigherCat.Bridge
