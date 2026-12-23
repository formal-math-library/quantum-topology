import Canon.Bridge.Proofs.Skein.Ribbon.SliceTarget

/-!
# The cores of the figure of a slice

The cores of the figure of a slice are those of its middle part and of the strands beside it. A
graph that shows the points of these arcs in a straight slice therefore shows the figure, once the
middle part meets the conditions of a target.

## Main results

* `RibbonSkein.OtherBridge.figureCores_paddedFigure`.
* `RibbonSkein.OtherBridge.IsSliceTarget.showsArcs`.
* `RibbonSkein.OtherBridge.IsMiddle.showsFigure`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle)
open Canon.Skein (IsPositiveEmbedding columnBox)
open RibbonDiagramB.OtherBridge (generatorExpression)

universe u v w

variable {ι : Type*} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} {a b η : ℝ}

omit [FiniteDimensional ℝ E] in
/-- What a graph shows in the slab and what it shows flattened there have the same points. -/
theorem ribbonSet_slabPicture (T : ClosedEmbeddedRibbonGraph κ Coupon I M) :
    (slabPicture φ T a b).ribbonSet =
      ((spacePicture φ T).restrict (columnBox a b)).ribbonSet := by
  simp only [slabPicture, flatten, Canon.Skein.RibbonPicture.ribbonSet,
    Canon.Skein.RibbonPicture.ribbons, image_image]
  rfl

/-- A graph moved to a target shows its arcs, framed to the left in the plane. -/
theorem IsSliceTarget.showsArcs [T2Space M] {γ : ι → ℝ → (EuclideanSpace ℝ (Fin 3))}
    {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → κ}
    {K : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × Canon.CouponLabel κ Coupon)}
    {x : SlicedTangle.Slice κ Coupon} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : IsSliceTarget γ J σ k K x a b η) (hφ : IsPositiveEmbedding o φ)
    (hT : IsStraightSlice φ T x a b)
    (hset : (slabPicture φ T a b).ribbonSet = (arcPicture γ J σ k K).ribbonSet) :
    ShowsArcs φ T γ J σ k ∧
      ((spacePicture φ T).restrict (columnBox a b)).ribbonSet = ⋃ i, γ i '' J i ∧
      ∀ d ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbons, 0 < planeDet d := by
  rw [ribbonSet_arcPicture] at hset
  exact ⟨showsArcs_of_isStraightSlice hφ hT h.arcs h.pos h.bottom h.top hset h.face,
    (ribbonSet_slabPicture T).symm.trans hset, fun d hd => planeDet_pos_of_isSlice hT.slice hd⟩

section Figure

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V] {x : SlicedTangle.Slice V (CouponColour V)}
  {c : ι → ℝ → ℝ × ℝ × ℝ} {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → V}

variable (x) in
/-- The middle part of the figure of a slice. -/
def middleFigure : RibbonGraphB.Figure V :=
  placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src x.gen.tgt
    (generatorExpression x.gen).figure

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- The strands beside the elementary tangle are the side curves. -/
theorem hasGraphs_placed_id (b k : ℝ) (o o' : ℕ) (s : List (TangleEnd V)) :
    HasGraphs (placedFigure b k o o' s s
        (RibbonDiagramB.id (RibbonDiagramB.OtherBridge.nest s) :
          RibbonDiagramB V _ _).figure) s.get (fun _ _ => 1 / 2)
      fun i => sideY b k o o' i := by
  have h := (hasGraphs_nest_cylinder s).placed (Equiv.refl _) (fun _ => rfl)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) b k o o'
  rw [show (fun _ : Fin s.length => wrapPath (1 / 2 : ℝ) (fun _ => 1 / 2) (1 / 2)) =
    fun _ _ => 1 / 2 from funext fun _ => funext fun t => wrapPath_const _ t] at h
  exact h

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- The cores, the normals and the coupons of a figure between strands from those of its
middle. -/
theorem figureCores_paddedFigure {G : RibbonGraphB.Figure V}
    (hmid : figureCores (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src
      x.gen.tgt G) = ⋃ i, arcCores (c i) (J i) (σ i) (k i))
    (hfr : IsFramedByFirst (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src
      x.gen.tgt G)) :
    figureCores (paddedFigure x.left x.gen.src x.gen.tgt x.right G) =
        (⋃ i, arcCores (sliceCurves x c i) (sliceParams x J i) (sliceSigns x σ i)
          (sliceColours x k i)) ∧
      IsFramedByFirst (paddedFigure x.left x.gen.src x.gen.tgt x.right G) ∧
        (paddedFigure x.left x.gen.src x.gen.tgt x.right G).2 =
          (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src x.gen.tgt G).2 := by
  have hl := hasGraphs_placed_id 0 (1 / 2) 0 0 x.left
  have hr := hasGraphs_placed_id (3 / 4) (1 / 4) (x.left.length + x.gen.src.length)
    (x.left.length + x.gen.tgt.length) x.right
  refine ⟨?_, (hl.framed.sup hfr).sup hr.framed, ?_⟩
  · rw [paddedFigure, figureCores_sup, figureCores_sup, hl.cores, hmid, hr.cores]
    simp only [iUnion_sum, sliceCurves, sliceParams, sliceSigns, sliceColours, Sum.elim_inl,
      Sum.elim_inr]
    rfl
  · show (_ ∪ _) ∪ _ = _
    rw [hl.coupons, hr.coupons, empty_union, union_empty]

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- **A middle part without coupons shows the figure** once a straight slice is moved to it. -/
theorem IsMiddle.showsFigure [T2Space M] (h : IsMiddle x a b c J σ k ∅) (hab : a < b)
    {G : RibbonGraphB.Figure V}
    (hmid : figureCores (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src
      x.gen.tgt G) = ⋃ i, arcCores (c i) (J i) (σ i) (k i))
    (hfr : IsFramedByFirst (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src
      x.gen.tgt G))
    (hK : (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src x.gen.tgt G).2 = ∅)
    {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (hφ : IsPositiveEmbedding o φ)
    (hT : IsStraightSlice φ T x a b)
    (hset : (slabPicture φ T a b).ribbonSet = (arcPicture (fun i => slabChart a b ∘ sliceCurves x c
        i)
      (sliceParams x J) (sliceSigns x σ) (sliceColours x k)
      (∅ : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × Canon.CouponLabel V
          (CouponColour V)))).ribbonSet)
    (hcoupons : (slabPicture φ T a b).coupons = ∅) :
    ShowsFigure φ a b T (paddedFigure x.left x.gen.src x.gen.tgt x.right G) := by
  obtain ⟨hshow, hset', hdet⟩ := (h.isSliceTarget hab).showsArcs hφ hT hset
  obtain ⟨hcores, hframed, hcoup⟩ := figureCores_paddedFigure hmid hfr
  refine showsFigure_of_showsArcs (fun i => ?_) hcores hset' hshow ?_ ?_ ?_
  · rcases i with (i | i) | i
    exacts [(contDiff_sideCurve ..).differentiable (by simp),
      (h.contDiff i).differentiable (by simp), (contDiff_sideCurve ..).differentiable (by simp)]
  · rintro d hd z hz - ⟨r, -, hr⟩
    obtain ⟨s, hs, w, hn⟩ := hframed z hz
    exact det_pos_of_planeDet (hdet d hd) hs hn hr
  · intro e he
    exact absurd (hcoupons.subset he) (notMem_empty e)
  · intro w hw
    rw [hcoup, hK] at hw
    exact absurd hw (notMem_empty w)

end Figure

end RibbonSkein.OtherBridge
