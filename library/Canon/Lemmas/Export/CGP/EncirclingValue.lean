/-
The value of the part of an encircling picture in the model cube.
-/
import Canon.Lemmas.Export.CGP.EncirclingStrandWitness
import Canon.Lemmas.Export.CGP.OctalPointed

/-!
# The value of an encircling picture

The part of a picture of an encircled bundle in the model cube may be drawn in many ways.  Each has
the value of the elementary tangle in which the bundle passes through the circle.

## Main results

* `Export.IsEncirclingPicture.eval_eq_of_isDeformableTo`: the value.
* `Export.scalar_eval_encirclingTangle_row`: its values round one strand in a pointed category.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Export

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {o : Bool} {U : C} {s : List (C × Bool)}
  {R S : InManifold C (Manifold.Orientation.euclidean 3)} {g : ℝ → ℝ}
  {A : FreeMonoidalCategory (C × Bool)}
  {E : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary A)}

/-- **The value of an encircling picture.**  Whatever expression the part of the picture in the
model cube deforms into, its value is that of the tangle in which the bundle passes through the
circle. -/
theorem IsEncirclingPicture.eval_eq_of_isDeformableTo (h : IsEncirclingPicture o U s R S)
    (hθ : TensorCat.IsRibbon θ) (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y) (h0 : g 0 = -1)
    (h1 : g 1 = 1)
    (hA : A = s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)
    (D : RibbonDiagramB C A A)
    {E' : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary A)}
    (hE : E.IsDeformableTo E') (hE' : E'.figure = D.figure)
    (hS : ManifoldFigure.part S.figure {p | ∀ i, |p i| ≤ 1} =
      Figure.image (𝓡 3) (cubeToModel g) E.figure) :
    RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ (encirclingTangle o U A) := by
  obtain ⟨-, -, g₁, A₁, E₁, E₂, hA₁, hg₁, hd₁, h0₁, h1₁, hdef, hE₂, hS₁⟩ := h
  obtain rfl : A₁ = A := hA₁.trans hA.symm
  exact eval_eq_of_image_eq hθ (fun _ => rfl) (fun _ => rfl) hg hg' hg₁ hd₁ (h0.trans h0₁.symm)
    (h1.trans h1₁.symm) D _ (EncirclingStrand.encirclingTangle_figure_snd o U A₁) hE hE' hdef hE₂
    (hS.symm.trans hS₁)

end Value

open TensorCat TensorCat.Pointed in
/-- In the octal pointed category a bundle of one strand through the circle has the value `4` when
the circle runs counterclockwise round an upward strand or clockwise round a downward one, and the
inverse `13` otherwise. -/
theorem scalar_eval_encirclingTangle_row (o up : Bool) :
    scalar (RibbonDiagramB.eval octalTwist (encirclingTangle o (octalObject 1)
      ((FreeMonoidalCategory.of (octalObject 1, up)).tensor FreeMonoidalCategory.unit))) =
      if o = up then 4 else 13 := by
  cases o <;> cases up <;> decide

end Export

end
