/-
The skeleton of one disc at a point of a foam is removed.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.RemovalNegative
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.RemovalPositive

/-!
# Removing the skeleton of one disc at a point

One goes round a disc and comes to a point of the foam.  If the strands of the disc are parts of
one strand on the line before the point, they are so on the line after it, and the strands may end
before the point and begin after it.  So the skeleton of the disc can be removed at this point.

## Main results

* `DefectTQFT.SkeletonCorners.draw_erase`: the skeleton of one disc is removed.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {L : Fin 4 → ActedLine A}
  (hL : ∀ i, (L i).IsMultimodule) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
  (hs : IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A) {β : Fin 4 → Fin 4 → (A ⟶ A)}
  (hβ : ∀ i j, IsCentralEnd (β i j)) {x x' : Fin 4 → Fin 3 → ℕ} {p q : Fin 4}
include hL hθ hs hA hβ

/-- **The skeleton of one disc is removed** at a point of the foam, if there are no strands on the
discs drawn before.  The strands end where the way round the disc comes to the point and begin where
it leaves the point, and the points of the disc act on the line before the point. -/
theorem SkeletonCorners.draw_erase {positive : Bool} (c : SkeletonCorners positive x)
    (c' : SkeletonCorners positive x') (hpq : p < q) (hc' : c'.corner p q = ⟨0, 0, .empty⟩)
    (hc : ∀ i j, i < j → (i, j) ≠ (p, q) → c'.corner i j = c.corner i j)
    (h : ∀ i j, i < j → j < q ∨ j = q ∧ p < i → c.corner i j = ⟨0, 0, .empty⟩)
    {f : lineProduct (fun i => (L i).X) (!positive) ⟶ lineProduct (fun i => (L i).X) positive}
    (hf : IsPointLabel L f) :
    let before := bif positive then faceBefore p q else faceBefore q p
    let after := bif positive then faceBefore q p else faceBefore p q
    let φ i := (L i).change θ (x i) (x' i)
    let ψ i := (L i).change θ (x' i) (x i)
    let e i := if i = before then φ i ≫ ψ i else 𝟙 _
    let g := DefectTQFT.faceAct L before after (End.of (β p q) ^ (c.corner p q).2.2.points : End A)
    lineMap e (!positive) ≫ c.draw θ β L f ≫ lineMap e positive =
      lineMap φ (!positive) ≫ c'.draw θ β L (lineMap g (!positive) ≫ f ≫ lineMap g positive) ≫
        lineMap ψ positive := by
  cases positive
  exacts [drawNegative_erase hL hθ hs hA hβ c c' hpq hc' hc h hf,
    drawPositive_erase hL hθ hs hA hβ c c' hpq hc' hc h hf]

end DefectTQFT

end
