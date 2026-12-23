import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture

/-!
# Slices with straight ends

A graph shows a slice with straight ends when, its framings flattened to the plane, it shows the
slice in a slab and consists near the bottom and the top of the slab of vertical lines at the
places of a nested row. A word is shown straight when straight rows and such slices follow each
other at the heights at which the expression of the word is drawn.

## Main definitions

* `RibbonSkein.OtherBridge.nestPlace`: the places of a nested row.
* `RibbonSkein.OtherBridge.IsStraightSlice`, `RibbonSkein.OtherBridge.IsStraightWord`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle)
open Canon.Skein (SpacePicture IsSlice IsStraightRow columnBox)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The place of the entry `k` of a nested row, from left to right in the space of drawings. -/
def nestPlace (k : ℕ) : ℝ := 1 - 3 / (2 * 2 ^ k)

/-- The picture that the graph shows in a slab, with flattened framings. -/
def slabPicture (φ : (EuclideanSpace ℝ (Fin 3)) → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (a b : ℝ) :
    SpacePicture κ Coupon :=
  flatten ((spacePicture φ T).restrict (columnBox a b))

/-- Between the heights `a` and `b` the graph shows vertical lines at the places of a nested row. -/
def IsNestRow (φ : (EuclideanSpace ℝ (Fin 3)) → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (s : List (TangleEnd κ))
    (a b : ℝ) : Prop :=
  IsStraightRow (slabPicture φ T a b) s (fun k => nestPlace k) a b

/-- The graph shows the slice in the slab, inside the column, with straight ends at the places of
nested rows. -/
structure IsStraightSlice (φ : (EuclideanSpace ℝ (Fin 3)) → M)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (x : SlicedTangle.Slice κ Coupon) (a b : ℝ) : Prop where
  slice : IsSlice (slabPicture φ T a b) x a b
  inside : ∀ z ∈ (slabPicture φ T a b).points, |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Icc a b
  straight : ∃ η > 0, 2 * η < b - a ∧ IsNestRow φ T x.src a (a + η) ∧
    IsNestRow φ T x.tgt (b - η) b

/-- The graph shows the word straight: for a slice followed by a word, straight lines up to the
middle height, the slice in the lower half of the rest and the word above it. -/
def IsStraightWord (φ : (EuclideanSpace ℝ (Fin 3)) → M)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) :
    List (SlicedTangle.Slice κ Coupon) → List (TangleEnd κ) → ℝ → ℝ → Prop
  | [], s, a, b => IsNestRow φ T s a b
  | x :: w, s, a, b => s = x.src ∧ IsNestRow φ T s a ((a + b) / 2) ∧
      IsStraightSlice φ T x ((a + b) / 2) ((a + 3 * b) / 4) ∧
        IsStraightWord φ T w x.tgt ((a + 3 * b) / 4) b

end RibbonSkein.OtherBridge
