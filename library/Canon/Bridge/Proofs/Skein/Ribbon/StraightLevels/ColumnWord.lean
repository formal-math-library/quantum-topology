import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure

/-!
# Words in a clear column

Between two heights of the column over the square a graph may show a word of slices, stay away from
the sides of the column, have whole coupons there and be straight near the two ends. This is what
the moves that put a word straight keep.

## Main definitions

* `RibbonSkein.OtherBridge.IsColumnWord`.

## Main results

* `RibbonSkein.OtherBridge.slabPicture_restrict`: slabs inside such a column.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle ManifoldOrientation)
open Canon.Skein (RibbonPicture IsFramedLeft IsWordPicture IsPositiveEmbedding columnBox
  columnBox_subset)
open Canon.Skein.RibbonExamples (Space)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In the column between the heights `a` and `b` the graph shows the word from the ends `s` to the
ends `t` with framings to the left, has only whole coupons, keeps away from the sides, and is
straight at the places of nested rows near both ends. -/
structure IsColumnWord (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (w : List (SlicedTangle.Slice κ Coupon)) (s t : List (TangleEnd κ)) (a b : ℝ) : Prop where
  lt : a < b
  isPath : SlicedTangle.IsPath s w t
  word : IsWordPicture (slabPicture φ T a b) w s a b
  strand : ∀ q ∈ strandSet φ T, q ∈ columnBox a b → |q 0| < 1 ∧ |q 2| < 1
  coupon : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
    ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b}
  left : ∀ d ∈ (slabPicture φ T a b).ribbons, IsFramedLeft d
  straight : ∃ η > 0, 2 * η < b - a ∧ IsNestRow φ T s a (a + η) ∧ IsNestRow φ T t (b - η) b

variable {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {a b a' b' : ℝ}
  {o : ManifoldOrientation I M}

/-- The picture of a thinner slab of a clear column is the part of that of the column. -/
theorem slabPicture_restrict (hφ : IsPositiveEmbedding o φ)
    (hcoupon : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b})
    (ha : a ≤ a') (hb : b' ≤ b) :
    (slabPicture φ T a b).restrict {z | z 1 ∈ Icc a' b'} = slabPicture φ T a' b' := by
  refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun c => ?_)
  · constructor
    · rintro ⟨⟨d₀, ⟨hd₀, hm⟩, rfl⟩, hy⟩
      exact ⟨d₀, ⟨hd₀, hm.1, hm.2.1, hy⟩, rfl⟩
    · rintro ⟨d₀, ⟨hd₀, hm⟩, rfl⟩
      exact ⟨⟨d₀, ⟨hd₀, columnBox_subset ha hb hm⟩, rfl⟩, hm.2.2⟩
  · constructor
    · rintro ⟨⟨hc, p₀, hp₀⟩, p, hp⟩
      refine ⟨hc, p, ?_⟩
      obtain ⟨i, hi⟩ := hc
      have hi' : ∀ p : Icc (0 : ℝ × ℝ) 1, T.1.coupon i p = φ (c.1 p) := fun p =>
        congrFun (congrArg Prod.fst hi) p
      obtain ⟨z, hz, he⟩ := hcoupon i ⟨p₀, p₀.2, hi' p₀ ▸ ⟨_, hp₀, rfl⟩⟩ p p.2
      obtain rfl := hφ.1.injective (he.trans (hi' p))
      exact ⟨hz.1.le, hz.2.1.le, hp⟩
    · rintro ⟨hc, p, hp⟩
      exact ⟨⟨hc, p, columnBox_subset ha hb hp⟩, p, hp.2.2⟩

end RibbonSkein.OtherBridge
