import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.SeamComposite
import Canon.Lemmas.CobordismLow.VerticalComp

/-!
# Clearing the turning along a connected seam

Along a connected seam a framed 2-bordism turns by one integer. Composed below with a 2-bordism
that turns by the opposite integer there, it no longer turns, and so can be split along the seam.

## Main results

* `CobordismLow.FramedTwoBordism.IsVertComp.exists_isSeamBand`: bands of composites.
* `CobordismLow.FramedTwoBordism.exists_isVertComp_seamWinding_eq_zero`: clearing.
-/

open Set Topology Filter

noncomputable section

namespace CobordismLow

open FramedSurface

/-- Along a line of a band the framing turns a whole number of times. -/
theorem FramedSurface.IsSeamBand.exists_seamWinding_eq_int {A U : FramedSurface} {J : Set ℝ}
    {a b : ℝ} (h : IsSeamBand A U J a b) {x : ℝ × Ambient} (hx : ((0 : ℝ), x) ∈ A.carrier)
    (hxJ : x.1 ∈ J) : ∃ n : ℤ, seamWinding A U a b x = n := by
  refine winding_eq_intCast (h.continuous_seamRow hx hxJ) (h.seamRow_ne_zero hx hxJ) ?_
  have he : ∀ s, s ∉ Ioo a b → changeMatrix A U ((s, x) : SurfaceSpace) = one2 := fun s hs ↦
    changeMatrix_eq_one2 (h.frame_eq _ (h.mem_line hx s) hxJ hs).symm
  simp only [seamRow, he a fun hs ↦ lt_irrefl _ hs.1, he b fun hs ↦ lt_irrefl _ hs.2]

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N P : FramedBordism X Y} {S : FramedTwoBordism M N}
  {T : FramedTwoBordism N P} {W : FramedTwoBordism M P}

/-- Bands of the two pieces of a vertical composite give a band of the composite. -/
theorem IsVertComp.exists_isSeamBand (h : IsVertComp S T W) {A : FramedSurface} {J : Set ℝ}
    {a₁ b₁ a₂ b₂ : ℝ} (hS : IsSeamBand A S.toSurface J a₁ b₁)
    (hT : IsSeamBand A T.toSurface J a₂ b₂) :
    ∃ a b, IsSeamBand A W.toSurface J a b := by
  obtain ⟨c, k₁, k₂, hk, -, -, hWS, hWT⟩ := h
  have hA : ∀ q : SurfaceSpace, q ∈ A.carrier ↔ ((q.1 - c, q.2) : SurfaceSpace) ∈ A.carrier :=
    fun q ↦ hS.isHeightInvariant.mem_iff (q.1 - c) q
  refine ⟨min a₁ k₁ - 1, max (b₂ + c) k₂ + 1, hS.isHeightInvariant, hS.isOpen, fun q hq ↦ ?_,
    by linarith [min_le_right a₁ k₁, le_max_right (b₂ + c) k₂], fun q hqA hq hqs ↦ ?_⟩
  · rcases lt_or_ge q.1 k₂ with hs | hs
    · exact (hWS q hs).1.trans (hS.mem_iff q hq)
    · rw [(hWT q (hk.trans_le hs)).1, mem_translate, sub_zero]
      exact (hT.mem_iff ((q.1 - c, q.2) : SurfaceSpace) hq).trans (hA q).symm
  · simp only [mem_Ioo, not_and_or, not_lt] at hqs
    rcases hqs with hs | hs
    · have h1 : q.1 ≤ a₁ - 1 := by linarith [min_le_left a₁ k₁]
      rw [(hWS q (show q.1 < k₂ by linarith [min_le_right a₁ k₁])).2]
      exact hS.frame_eq q hqA hq fun h' ↦ by linarith [h'.1]
    · rw [(hWT q (show k₁ < q.1 by linarith [le_max_right (b₂ + c) k₂])).2, frame_translate,
        sub_zero]
      refine (hT.frame_eq ((q.1 - c, q.2) : SurfaceSpace) ((hA q).1 hqA) hq fun h' ↦ ?_).trans
        (hS.isHeightInvariant.frame_eq (q.1 - c) q).symm
      linarith [show q.1 - c < b₂ from h'.2, le_max_left (b₂ + c) k₂]

/-- If the seam is connected and `R k` turns `k` times along it, then some `R k` composed below
`T` does not turn along the seam. -/
theorem exists_isVertComp_seamWinding_eq_zero (T : FramedTwoBordism M P) {A : FramedSurface}
    {J : Set ℝ} {a b : ℝ} (hT : IsSeamBand A T.toSurface J a b)
    (hconn : IsPreconnected {x : ℝ × Ambient | ((0 : ℝ), x) ∈ A.carrier ∧ x.1 ∈ J})
    (R : ℤ → FramedTwoBordism M M)
    (hR : ∀ k, ∃ a' b', IsSeamBand A (R k).toSurface J a' b' ∧
      ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
        seamWinding A (R k).toSurface a' b' x = k) :
    ∃ (k : ℤ) (W : FramedTwoBordism M P) (a' b' : ℝ), IsVertComp (R k) T W ∧
      IsSeamBand A W.toSurface J a' b' ∧
      ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
        seamWinding A W.toSurface a' b' x = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
      seamWinding A T.toSurface a b x = -(k : ℝ) := by
    rcases {x : ℝ × Ambient | ((0 : ℝ), x) ∈ A.carrier ∧ x.1 ∈ J}.eq_empty_or_nonempty
      with he | ⟨y, hy, hyJ⟩
    · exact ⟨0, fun x hx hxJ ↦ absurd (show x ∈ (∅ : Set (ℝ × Ambient)) from he ▸ ⟨hx, hxJ⟩)
        (notMem_empty x)⟩
    · obtain ⟨n, hn⟩ := hT.exists_seamWinding_eq_int hy hyJ
      refine ⟨-n, fun x hx hxJ ↦ ?_⟩
      rw [hT.seamWinding_eq_of_isPreconnected hconn (fun z hz ↦ hz) (x := x) ⟨hx, hxJ⟩
        (y := y) ⟨hy, hyJ⟩, hn]
      push_cast
      ring
  obtain ⟨a₁, b₁, hRb, hRw⟩ := hR k
  obtain ⟨W, hW⟩ := exists_isVertComp (R k) T
  obtain ⟨a', b', hWb⟩ := hW.exists_isSeamBand hRb hT
  refine ⟨k, W, a', b', hW, hWb, fun x hx hxJ ↦ ?_⟩
  rw [hW.seamWinding_eq hRb hT hWb hx hxJ, hRw x hx hxJ, hk x hx hxJ, add_neg_cancel]

end FramedTwoBordism

end CobordismLow
