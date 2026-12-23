import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Graph

/-!
# A turned slice shows its figure

A straight slice with a cup or a cap is moved to the plain middle, and this to the turned middle.
If the middle of a figure between strands has the cores of the turned middle and is framed by its
normals, the moved graph shows the figure.

## Main results

* `RibbonSkein.OtherBridge.exists_showsFigure_turned`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle)
open Canon.Skein (IsPositiveEmbedding columnBox)

universe u v w

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ}
  {x : SlicedTangle.Slice V (CouponColour V)}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}

/-- The normals of a figure between strands whose middle is framed by the turned normals. -/
theorem exists_turnedNormals {top : Bool} {G : Figure V}
    (hfr : ∀ z ∈ (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src x.gen.tgt G).1,
      ∃ t ∈ Icc (-11 : ℝ) 12, z.1 = turnMoved top x.left.length t ∧
        ∃ c > (0 : ℝ), ∃ w : ℝ, z.2.2.1 = c • turnNormal top t + w • z.2.1)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V}
    (hz : z ∈ (paddedFigure x.left x.gen.src x.gen.tgt x.right G).1) :
    ∃ i, ∃ t ∈ sliceParams x (fun _ : Unit => Icc (-11) 12) i,
      z.1 = sliceCurves x (fun _ => turnMoved top x.left.length) i t ∧
        ∃ c > (0 : ℝ), ∃ w : ℝ, z.2.2.1 = c • turnedNormals x top i t + w • z.2.1 := by
  have hl := hasGraphs_placed_id 0 (1 / 2) 0 0 x.left
  have hr := hasGraphs_placed_id (3 / 4) (1 / 4) (x.left.length + x.gen.src.length)
    (x.left.length + x.gen.tgt.length) x.right
  rcases hz with (hz | hz) | hz
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hl.cores.subset ⟨z, hz, rfl⟩)
    obtain ⟨t, ht, r, -, e⟩ := hi
    obtain ⟨c, hc, w, hw⟩ := hl.framed z hz
    exact ⟨.inl (.inl i), t, ht, congrArg Prod.fst e, c, hc, w, hw⟩
  · obtain ⟨t, ht, e, h⟩ := hfr z hz
    exact ⟨.inl (.inr ()), t, ht, e, h⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hr.cores.subset ⟨z, hz, rfl⟩)
    obtain ⟨t, ht, r, -, e⟩ := hi
    obtain ⟨c, hc, w, hw⟩ := hr.framed z hz
    exact ⟨.inr i, t, ht, congrArg Prod.fst e, c, hc, w, hw⟩

/-- **A straight slice is moved to a turned figure.** -/
theorem exists_showsFigure_turned (hab : a < b) (top : Bool) {k : V}
    (hx : x.gen = bif top then .cup (k, false) else .cap (k, true)) {G : Figure V}
    (hmid : figureCores (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src
        x.gen.tgt G) = arcCores (turnMoved top x.left.length) (Icc (-11) 12) (outward top) k)
    (hfr : ∀ z ∈ (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src x.gen.tgt G).1,
      ∃ t ∈ Icc (-11 : ℝ) 12, z.1 = turnMoved top x.left.length t ∧
        ∃ c > (0 : ℝ), ∃ w : ℝ, z.2.2.1 = c • turnNormal top t + w • z.2.1)
    (hK : (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src x.gen.tgt G).2 = ∅)
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧
      ShowsFigure φ a b T' (paddedFigure x.left x.gen.src x.gen.tgt x.right G) := by
  have hM := isMiddle_turn hab top k hx
  obtain ⟨T₁, h₁, hset₁, hcoup₁, hT₁⟩ := exists_isMovedIn_sliceTarget hφ hT hc
    (hM.isSliceTarget hab) fun _ he => absurd he (notMem_empty _)
  obtain ⟨hshow₁, hset₁', hdet₁⟩ := (hM.isSliceTarget hab).showsArcs hφ hT₁ hset₁
  obtain ⟨T₂, h₂, hset₂, hcoup₂, hshow₂, hdet₂⟩ :=
    exists_turned hab hφ top k (h₁.couponsShown hc) hcoup₁ hset₁' hshow₁ hdet₁
  have hl := hasGraphs_placed_id 0 (1 / 2) 0 0 x.left
  have hr := hasGraphs_placed_id (3 / 4) (1 / 4) (x.left.length + x.gen.src.length)
    (x.left.length + x.gen.tgt.length) x.right
  have hcores : figureCores (paddedFigure x.left x.gen.src x.gen.tgt x.right G) =
      ⋃ i, arcCores (sliceCurves x (fun _ => turnMoved top x.left.length) i)
        (sliceParams x (fun _ : Unit => Icc (-11) 12) i) (sliceSigns x (fun _ => outward top) i)
        (sliceColours x (fun _ => k) i) := by
    rw [paddedFigure, figureCores_sup, figureCores_sup, hl.cores, hmid, hr.cores]
    simp only [iUnion_sum, iUnion_const, sliceCurves, sliceParams, sliceSigns, sliceColours,
      Sum.elim_inl, Sum.elim_inr]
    rfl
  refine ⟨T₂, h₁.trans h₂, showsFigure_of_showsArcs (fun i => ?_) hcores hset₂ hshow₂ ?_ ?_ ?_⟩
  · exact differentiable_sliceCurves (fun _ => differentiable_turnMoved top _) i
  · rintro d hd z hz hp ⟨r, -, hdir⟩
    obtain ⟨i, t, ht, e, c, hcpos, w, hw⟩ := exists_turnedNormals hfr hz
    have h := hdet₂ d hd i t ht (hp.trans (by rw [e])) c (w * r) hcpos
    set v : EuclideanSpace ℝ (Fin 3) := d.direction.2 with hv
    have e3 : slabLinear a b z.2.2.1 =
        c • slabLinear a b (turnedNormals x top i t) + (w * r) • v := by
      rw [hw, map_add, map_smul, map_smul, hdir]
      exact congrArg (c • slabLinear a b (turnedNormals x top i t) + ·) (smul_smul w r v)
    rw [e3]
    exact h
  · intro e he
    exact absurd (hcoup₂.subset he) (notMem_empty e)
  · intro w hw
    have hK' : (paddedFigure x.left x.gen.src x.gen.tgt x.right G).2 = ∅ := by
      show (_ ∪ _) ∪ _ = _
      rw [hl.coupons, hK, hr.coupons, empty_union, empty_union]
    exact absurd (hK'.subset hw) (notMem_empty w)

end RibbonSkein.OtherBridge
