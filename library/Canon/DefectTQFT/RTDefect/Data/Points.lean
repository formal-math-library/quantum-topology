/-
The points of theories with surface defects and the spheres of all labels.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance

/-!
# Labels of points and spheres of all labels

The points are labelled by the states that no symmetry of the spheres around them changes.

## Main definitions

* `DefectTQFT.RTDefect.InvariantState P E`: the labels of points.
* `DefectTQFT.RTDefect.drawnAdjacency P E draw`: the spheres of all labels.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The states that label points: those that no symmetry of their spheres changes, which are drawn
with like walls. -/
abbrev InvariantState : Type (v + 1) :=
  {x : rtLabel P E 0 // ∃ like, x.2.2.2.2.IsInvariant like}

/-- The labels above dimension zero as labels of all dimensions. -/
def higherLabelIn (Q : Type (v + 1)) : ∀ i, HigherLabel P E i → rtLabels P E Q i
  | 0, x => x.elim
  | 1, x => x
  | 2, x => x
  | 3, x => x

/-- The spheres of all labels, where `draw` draws those of the points. -/
abbrev drawnAdjacency {Q : Type (v + 1)} (draw : Q → SphereDrawing P E) :
    ∀ i : Fin 3, rtLabels P E Q i.castSucc → ℤˣ →
      StratifiedComplex.Class (rtLabels P E Q) (i + 1) :=
  rtAdjacency P E fun x s =>
    let S : StratifiedComplex (rtLabels P E Q) 1 := (draw x).sphere.mapLabel (higherLabelIn P E Q)
    if s = 1 then .mk S else .mk S.reverse

end DefectTQFT.RTDefect

end
