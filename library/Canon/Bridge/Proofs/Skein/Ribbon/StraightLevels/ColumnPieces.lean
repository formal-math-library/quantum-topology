import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.RowWord
import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedWord

/-!
# Parts of clear columns

A part of a clear column between two heights near which the graph is straight is a clear column
of the slices shown there. A move leaves the pictures of regions apart from it, straight rows on
overlapping or touching slabs make one, and flat coupons lie on one side of a straight row.

## Main results

* `RibbonSkein.OtherBridge.IsColumnWord.of_part`.
* `RibbonSkein.OtherBridge.IsMovedIn.restrict_eq`, `RibbonSkein.OtherBridge.IsNestRow.of_cover`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle ManifoldOrientation)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding IsFramedLeft IsWordPicture
  columnBox columnBox_subset flatCoupon isWordPicture_restrict_iff)
open Canon.Skein.RibbonExamples (Space)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : Space → M} {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
  {C D : Set Space} {a b a' b' : ℝ} {s : List (TangleEnd κ)}

/-- A move leaves the picture in a region apart from it. -/
theorem IsMovedIn.restrict_eq (h : IsMovedIn φ C T T') (hφ : Injective φ) (hD : Disjoint D C) :
    (spacePicture φ T').restrict D = (spacePicture φ T).restrict D := by
  refine Prod.ext (Set.ext fun d => and_congr_left fun hd =>
    h.mem_ribbons_iff hφ (disjoint_left.1 hD hd)) (Set.ext fun c => and_congr_left fun ⟨p, hp⟩ =>
        ?_)
  have hm : φ (c.1 p) ∈ (φ '' C)ᶜ := fun ⟨q, hq, he⟩ => disjoint_left.1 hD hp (hφ he ▸ hq)
  have := Set.ext_iff.1 (congrArg Prod.snd h.2) (φ ∘ c.1, c.2)
  exact ⟨fun hc => (this.1 ⟨hc, p, hm⟩).1, fun hc => (this.2 ⟨hc, p, hm⟩).1⟩

/-- Straight rows on slabs that cover an interval of heights make one. -/
theorem IsNestRow.of_cover (hab : a ≤ b) (h : ∀ y ∈ Icc a b,
      ∃ a' b', a ≤ a' ∧ b' ≤ b ∧ y ∈ Icc a' b' ∧ IsNestRow φ T s a' b') :
    IsNestRow φ T s a b := by
  obtain ⟨_, _, -, -, -, h₀⟩ := h a ⟨le_rfl, hab⟩
  refine ⟨h₀.strictMono, h₀.abs_lt, eq_empty_of_forall_notMem ?_, fun j y hy => ?_, ?_⟩
  · rintro c ⟨⟨hc, -⟩, p, hp⟩
    obtain ⟨a', b', -, -, hy, hrow⟩ := h _ hp.2.2
    exact hrow.coupon_notMem hc p ⟨hp.1, hp.2.1, hy⟩
  · obtain ⟨a', b', ha, hb, hy', hrow⟩ := h y hy
    obtain ⟨_, ⟨d, ⟨hd, hm⟩, rfl⟩, he⟩ := hrow.covered j y hy'
    exact ⟨_, ⟨d, ⟨hd, columnBox_subset ha hb hm⟩, rfl⟩, he⟩
  · rintro _ ⟨d, ⟨hd, hm⟩, rfl⟩ -
    obtain ⟨a', b', -, -, hy, hrow⟩ := h _ hm.2.2
    exact hrow.straight _ ⟨d, ⟨hd, hm.1, hm.2.1, hy⟩, rfl⟩ ⟨hm.1, hm.2.1, hy⟩

/-- A straight row is one in a thinner slab. -/
theorem IsNestRow.mono (h : IsNestRow φ T s a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsNestRow φ T s a' b' := by
  have hs := columnBox_subset ha hb
  refine ⟨h.strictMono, h.abs_lt, eq_empty_of_forall_notMem ?_, fun j y hy => ?_, ?_⟩
  · rintro c ⟨⟨hc, -⟩, p, hp⟩
    exact h.coupon_notMem hc p (hs hp)
  · obtain ⟨_, ⟨d, ⟨hd, hm⟩, rfl⟩, he⟩ := h.covered j y (Icc_subset_Icc ha hb hy)
    have he' : d.framed.proj = !₂[nestPlace j, y, 0] := he
    exact ⟨_, ⟨d, ⟨hd, hm.1, hm.2.1, by rw [he']; simpa using hy⟩, rfl⟩, he⟩
  · rintro _ ⟨d, ⟨hd, hm⟩, rfl⟩ -
    exact h.straight _ ⟨d, ⟨hd, hs hm⟩, rfl⟩ (hs hm)

/-- A flat coupon in the column lies below or above a straight row. -/
theorem IsNestRow.flatCoupon_side (h : IsNestRow φ T s a b) {c : Space} {r k : ℝ}
    {l : Canon.CouponLabel κ Coupon} (hk : 0 < k)
    (hc : ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r k p), l) ∈ (spacePicture φ T).coupons)
    (hin : ∀ p : Icc (0 : ℝ × ℝ) 1, |flatCoupon c r k p 0| ≤ 1 ∧ |flatCoupon c r k p 2| ≤ 1)
    (hab : a ≤ b) : c 1 + k < a ∨ b < c 1 := by
  by_contra hn
  rw [not_or, not_lt, not_lt] at hn
  -- a height of the coupon in the row
  set y := max a (c 1)
  have hy : y ∈ Icc a b ∧ y ∈ Icc (c 1) (c 1 + k) :=
    ⟨⟨le_max_left _ _, max_le hab hn.2⟩, le_max_right _ _, max_le hn.1 (by linarith)⟩
  have hp : ((0 : ℝ), (y - c 1) / k) ∈ Icc (0 : ℝ × ℝ) 1 := by
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    exact ⟨⟨le_rfl, div_nonneg (by linarith [hy.2.1]) hk.le⟩, zero_le_one,
      (div_le_one hk).2 (by linarith [hy.2.2])⟩
  refine h.coupon_notMem hc ⟨_, hp⟩ ⟨(hin ⟨_, hp⟩).1, (hin ⟨_, hp⟩).2, ?_⟩
  simpa [flatCoupon, hk.ne', mul_div_cancel₀] using hy.1

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}

/-- A slab of a clear column that shows no coupons has none. -/
theorem disjoint_couponSet_of_slab (hφ : IsPositiveEmbedding o φ)
    (hcoupon : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b})
    (ha : a ≤ a') (hb : b' ≤ b) (h : (slabPicture φ T a' b').coupons = ∅) :
    Disjoint (couponSet φ T) (columnBox a' b') := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨c, p, hp, he⟩ := mem_iUnion.1 hz
  have hall := hcoupon c ⟨p, hp, z, columnBox_subset ha hb hz', he.symm⟩
  choose q _ hq using hall
  have hqz : q p hp = z := hφ.1.injective ((hq p hp).trans he)
  refine eq_empty_iff_forall_notMem.1 h ((fun r : Icc (0 : ℝ × ℝ) 1 => q r r.2), T.1.label c)
    ⟨⟨c, Prod.ext (funext fun r => (hq r r.2).symm) rfl⟩, ⟨p, hp⟩, ?_⟩
  show q p hp ∈ columnBox a' b'
  rwa [hqz]

/-- **A part of a clear column.** -/
theorem IsColumnWord.of_part (hφ : IsPositiveEmbedding o φ)
    (hstrand : ∀ q ∈ strandSet φ T, q ∈ columnBox a b → |q 0| < 1 ∧ |q 2| < 1)
    (hcoupon : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b})
    (hleft : ∀ d ∈ (slabPicture φ T a b).ribbons, IsFramedLeft d)
    {w : List (SlicedTangle.Slice κ Coupon)} {t : List (TangleEnd κ)} (ha : a ≤ a') (hb : b' ≤ b)
    (hlt : a' < b') (hpath : SlicedTangle.IsPath s w t)
    (hword : IsWordPicture (slabPicture φ T a b) w s a' b') {η : ℝ} (hη : 0 < η)
    (hη' : 2 * η < b' - a') (h₁ : IsNestRow φ T s a' (a' + η))
    (h₂ : IsNestRow φ T t (b' - η) b') :
    IsColumnWord φ T w s t a' b' := by
  have hword' : IsWordPicture (slabPicture φ T a' b') w s a' b' := by
    rw [← slabPicture_restrict hφ hcoupon ha hb]
    exact (isWordPicture_restrict_iff le_rfl le_rfl).2 hword
  refine ⟨hlt, hpath, hword', fun q hq hm => hstrand q hq (columnBox_subset ha hb hm),
    fun c hc p hp => ?_, ?_, η, hη, hη', h₁, h₂⟩
  · obtain ⟨p₀, hp₀, z₀, hz₀, he₀⟩ := hc
    have hall := hcoupon c ⟨p₀, hp₀, z₀, columnBox_subset ha hb hz₀, he₀⟩
    choose q hq hqe using hall
    refine ⟨q p hp, ⟨(hq p hp).1, (hq p hp).2.1, ?_⟩, hqe p hp⟩
    refine coupon_height_mem_of_isWordPicture hword'
      (K := ((fun r : Icc (0 : ℝ × ℝ) 1 => q r r.2), T.1.label c))
      ⟨⟨c, Prod.ext (funext fun r => (hqe r r.2).symm) rfl⟩, ⟨p₀, hp₀⟩, ?_⟩
      (p₀ := ⟨p₀, hp₀⟩) ?_ ⟨p, hp⟩
    all_goals have hz : q p₀ hp₀ = z₀ := hφ.1.injective ((hqe p₀ hp₀).trans he₀.symm)
    · show q p₀ hp₀ ∈ columnBox a' b'
      rwa [hz]
    · show q p₀ hp₀ 1 ∈ Icc a' b'
      rw [hz]
      exact hz₀.2.2
  · rintro _ ⟨d, ⟨hd, hm⟩, rfl⟩
    exact hleft _ ⟨d, ⟨hd, columnBox_subset ha hb hm⟩, rfl⟩

end RibbonSkein.OtherBridge
