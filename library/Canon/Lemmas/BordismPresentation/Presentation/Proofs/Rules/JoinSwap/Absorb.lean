/-
A scalar absorbed in a 1-cell along a carried action.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.ScalarSlide

/-!
# Scalars absorbed along a carried action

Let `u` be a unit for an action `p` on `X`, and let `t` in the acting factor be `k` after `p`.
Then a 2-cell between `Q ≫ u` and `u ≫ t` gives one between the scalar `Q` on `X` and `k`.  Along a
1-cell carrying all this, such cells commute with the slide of the scalar and the comparison of
the `k`.

## Main definitions

* `BordismPresentation.ScalarSlide.scalarStart`, `absorbEnd`: the invertible parts of such cells.
* `BordismPresentation.ScalarSlide.absorb`, `emit`: the cells, in the two directions.

## Main results

* `BordismPresentation.ScalarSlide.slide_absorb`, `slide_emit`: they commute with slides.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.ScalarSlide

variable {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M]
  {a X Y : M} (Q : (unit : M) ⟶ unit) (x : (unit : M) ⟶ a) {t : a ⟶ a}
  {p : tensorObj a X ⟶ X} (s : (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).hom ≅
    tensorHom x (𝟙 X) ≫ p) {k : X ⟶ X} (c : tensorHom t (𝟙 X) ≫ p ≅ p ≫ k)

/-- A scalar on `X` as a 1-cell inserted in the action. -/
abbrev scalarStart : scalar Q X ≅ act (Q ≫ x) p :=
  actIso Q s ≪≫ actComp Q x p

/-- A unit changed by `t` and inserted in the action is `k`. -/
abbrev absorbEnd : act (x ≫ t) p ≅ k :=
  (actComp x t p).symm ≪≫ actIso x c ≪≫ (whiskerLeftIso _ (α_ _ p k).symm ≪≫ (α_ _ _ k).symm) ≪≫
    whiskerRightIso (actUnit x s) k ≪≫ λ_ k

/-- A scalar absorbed. -/
def absorb (μ : Q ≫ x ⟶ x ≫ t) : scalar Q X ⟶ k :=
  (scalarStart Q x s).hom ≫ actMap μ p ≫ (absorbEnd x s c).hom

/-- A scalar emitted. -/
def emit (μ : x ≫ t ⟶ Q ≫ x) : k ⟶ scalar Q X :=
  (absorbEnd x s c).inv ≫ actMap μ p ≫ (scalarStart Q x s).inv

variable {p' : tensorObj a Y ⟶ Y} {F : X ⟶ Y} {e : Push.Forest.Carries p p' F}
  {s' : (Canon.SymmetricMonoidalBicategoryData.leftUnitor Y).hom ≅ tensorHom x (𝟙 Y) ≫ p'}
  {k' : Y ⟶ Y} {c' : tensorHom t (𝟙 Y) ≫ p' ≅ p' ≫ k'} {ι : BicatSquare k k' F F}
  (hs : IsCompatible (leftUnitorNat F) (pull x e) s s')
  (hc : IsCompatible (pull t e) (BicatSquare.paste e ι) c c')

include hs in
/-- The start carries the slide of the scalar to the slide of the inserted 1-cell. -/
theorem isCompatible_scalarStart :
    IsCompatible (scalarSlide Q F) (slide (Q ≫ x) e) (scalarStart Q x s) (scalarStart Q x s') :=
  (isCompatible_slide Q hs).trans (isCompatible_slide_pull Q x e)

include hs hc in
/-- The end carries the slide of the changed unit to the comparison. -/
theorem isCompatible_absorbEnd :
    IsCompatible (slide (x ≫ t) e) ι (absorbEnd x s c) (absorbEnd x s' c') :=
  (isCompatible_slide_pull x t e).symm.trans ((isCompatible_slide x hc).trans
    ((isCompatible_slide_paste x e ι).trans
      (((isCompatible_slide_unit x e hs).pasteRight ι).trans (isCompatible_id_paste ι))))

include hs hc in
/-- An absorbed scalar commutes with the slide. -/
theorem slide_absorb (μ : Q ≫ x ⟶ x ≫ t) :
    F ◁ absorb Q x s' c' μ ≫ ι.hom = (scalarSlide Q F).hom ≫ absorb Q x s c μ ▷ F := by
  have hA := isCompatible_scalarStart Q x s hs
  have hB := isCompatible_absorbEnd x s c hs hc
  have hμ := slide_natural μ e
  simp only [IsCompatible] at hA hB
  simp only [absorb, whiskerLeft_comp, comp_whiskerRight, Category.assoc, hB, reassoc_of% hμ,
    reassoc_of% hA]

include hs hc in
/-- An emitted scalar commutes with the slide. -/
theorem slide_emit (μ : x ≫ t ⟶ Q ≫ x) :
    F ◁ emit Q x s' c' μ ≫ (scalarSlide Q F).hom = ι.hom ≫ emit Q x s c μ ▷ F := by
  have hA := (isCompatible_scalarStart Q x s hs).symm
  have hB := (isCompatible_absorbEnd x s c hs hc).symm
  have hμ := slide_natural μ e
  simp only [IsCompatible, Iso.symm_hom] at hA hB
  simp only [emit, whiskerLeft_comp, comp_whiskerRight, Category.assoc, hA, reassoc_of% hμ,
    reassoc_of% hB]

end BordismPresentation.ScalarSlide
