/-
The images of lax triangles under maps of labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom

/-!
# Images of lax triangles

A map of labels carries a lax triangle `F ≫ θ ⟶ G` to one between the images, through its
comparison with composites. The image commutes with cells before and after the triangle, and that
of an idle triangle, a cell to the identity followed by the right unitor, is idle.

## Main results

* `FusionFieldTheory.Extension.labelTriangle_whiskerLeft`, `labelTriangle_conj`: the image of a
  triangle after a cell of its 1-morphism, and moved along cells of its sides.
* `FusionFieldTheory.Extension.labelTriangle_idle`: the image of an idle triangle.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {k k' : SegalGamma} {g : k ⟶ k'} {x y z : LabelBicat hC k} {a b c : LabelBicat hC k'}
  (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
  (hz : (labelMap hC g).obj z = c)

/-- The image of a triangle after a cell of its 1-morphism. -/
theorem labelTriangle_whiskerLeft (F : x ⟶ y) {θ θ' : y ⟶ z} {G : x ⟶ z} (φ : θ ⟶ θ')
    (A : F ≫ θ' ⟶ G) :
    (labelHomCompNat hC g hx hy hz).inv.app (F, θ) ≫ (labelHom hC g hx hz).map (F ◁ φ ≫ A) =
      (labelHom hC g hx hy).obj F ◁ (labelHom hC g hy hz).map φ ≫
        (labelHomCompNat hC g hx hy hz).inv.app (F, θ') ≫ (labelHom hC g hx hz).map A := by
  subst hx hy hz
  change ((labelMap hC g).mapComp F θ).inv ≫ (labelMap hC g).map₂ (F ◁ φ ≫ A) =
    (labelMap hC g).map F ◁ (labelMap hC g).map₂ φ ≫
      ((labelMap hC g).mapComp F θ').inv ≫ (labelMap hC g).map₂ A
  rw [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left]
  simp

/-- The image of a triangle moved along cells of its two sides out of the start. -/
theorem labelTriangle_conj {F F' : x ⟶ y} (θ : y ⟶ z) {G G' : x ⟶ z} (i : F ⟶ F')
    (A : F' ≫ θ ⟶ G) (j : G ⟶ G') :
    (labelHomCompNat hC g hx hy hz).inv.app (F, θ) ≫
        (labelHom hC g hx hz).map (i ▷ θ ≫ A ≫ j) =
      (labelHom hC g hx hy).map i ▷ (labelHom hC g hy hz).obj θ ≫
        ((labelHomCompNat hC g hx hy hz).inv.app (F', θ) ≫ (labelHom hC g hx hz).map A) ≫
          (labelHom hC g hx hz).map j := by
  subst hx hy hz
  change ((labelMap hC g).mapComp F θ).inv ≫ (labelMap hC g).map₂ (i ▷ θ ≫ A ≫ j) =
    (labelMap hC g).map₂ i ▷ (labelMap hC g).map θ ≫
      (((labelMap hC g).mapComp F' θ).inv ≫ (labelMap hC g).map₂ A) ≫ (labelMap hC g).map₂ j
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right]
  simp

/-- **The image of an idle triangle is idle.** -/
theorem labelTriangle_idle (F : x ⟶ y) {θ : y ⟶ y} (q : θ ≅ 𝟙 y) :
    (labelHomCompNat hC g hx hy hy).inv.app (F, θ) ≫
        (labelHom hC g hx hy).map (F ◁ q.hom ≫ (ρ_ F).hom) =
      (labelHom hC g hx hy).obj F ◁
          ((labelHom hC g hy hy).mapIso q ≪≫ labelHomId hC g hy).hom ≫
        (ρ_ ((labelHom hC g hx hy).obj F)).hom := by
  refine (labelTriangle_whiskerLeft hx hy hy F q.hom (ρ_ F).hom).trans ?_
  subst hx hy
  change (labelMap hC g).map F ◁ (labelMap hC g).map₂ q.hom ≫
      ((labelMap hC g).mapComp F (𝟙 y)).inv ≫ (labelMap hC g).map₂ (ρ_ F).hom =
    (labelMap hC g).map F ◁ ((labelMap hC g).map₂ q.hom ≫ ((labelMap hC g).mapId y).hom) ≫
      (ρ_ ((labelMap hC g).map F)).hom
  rw [Pseudofunctor.map₂_right_unitor]
  simp

end FusionFieldTheory.Extension
