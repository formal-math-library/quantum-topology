import Canon.Bridge.Proofs.CGP.State.Reflect.Turnable
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Drawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitDrawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Drawing

/-!
# The drawings of the laws of pants can be turned

The heights where the strands of the nested pants, of the pants with a ball and of the snake begin
differ from those where they end; so their drawings can be turned over.

## Main results

* `Canon.RoundPants.exists_turnable_nest_drawing`, `Canon.RoundPants.exists_turnable_unit_drawing`;
* `Canon.PantsShell.exists_turnable_snakeDrawing`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (IsPositiveEmbedding IsDrawing IsStraightRow IsTurnable RibbonPicture SpacePicture
  closedBox columnBox)
open UnrolledWeightModule (lineEnds degreeIndices highestWeightModule nestTop nestLeftDiagram
  nestRightDiagram unitEnds unitDiagram unitPlainDiagram)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Where the branches begin, none ends. -/
lemma max_neg_one_viewY_ne {a b : ℝ} (ha : a ∈ ({291 / 100, 9 / 4, 3 / 2, 9 / 16, 3 / 8} : Set ℝ))
    (hb : b ∈ ({11 / 4, 11 / 16, 27 / 200, 3 / 10} : Set ℝ)) :
    min 1 (viewY b) ≠ max (-1) (viewY a) := by
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    norm_num [viewY]

lemma chainHi_mem (q : NestStrand) :
    chainHi q ∈ ({291 / 100, 9 / 4, 3 / 2, 9 / 16, 3 / 8} : Set ℝ) := by
  rcases q with j | q
  · fin_cases j <;> norm_num [chainHi, nestTop', squareHalf]
  · fin_cases q <;> norm_num [chainHi, squareHalf]

lemma chainLo_mem (σ : Bool) (q : NestStrand) :
    chainLo σ q ∈ ({11 / 4, 11 / 16, 27 / 200, 3 / 10} : Set ℝ) := by
  rcases q with j | q
  · simp only [chainLo]
    split_ifs <;> norm_num [nestBottom, squareHalf]
  · norm_num [chainLo, nestBottom]

lemma unitLo_mem (j : Fin 7) : unitLo j ∈ ({11 / 4, 11 / 16, 27 / 200, 3 / 10} : Set ℝ) := by
  unfold unitLo
  split_ifs
  · norm_num
  · exact chainLo_mem false (.inl j)

variable {r : ℕ} [r.AtLeastTwo]

/-- The two nestings show turnable drawings of their diagrams in one cube. -/
theorem exists_turnable_nest_drawing (k l p : ℤ) (r : ℕ) [r.AtLeastTwo] :
    ∃ (φ : E3 → E3) (δ : ℝ)
      (x : Fin ([(highestWeightModule r 0, false)] ++ lineEnds r (degreeIndices r [k + l + p]) ++
        [(highestWeightModule r 0, true)]).length → ℝ)
      (x' : Fin (nestTop r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
        (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p).length → ℝ)
      (P P' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))),
    0 < δ ∧ IsPositiveEmbedding (standardOrientation 3) φ ∧ range φ ⊆ nestDomain.carrier ∧
      (∀ w ∈ closedBox, 0 < φ w 2) ∧
      (IsDrawing (P.restrict closedBox)
          (nestLeftDiagram r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
            (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p) ∧
        IsStraightRow P _ x (-(1 + δ)) (-1) ∧ IsStraightRow P _ x' 1 (1 + δ) ∧
        ((nestLeftPicture k l p r).map leftMove : SpacePicture _ _).restrict
          (φ '' columnBox (-(1 + δ)) (1 + δ)) = P.map φ) ∧
      (IsDrawing (P'.restrict closedBox)
          (nestRightDiagram r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
            (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p) ∧
        IsStraightRow P' _ x (-(1 + δ)) (-1) ∧ IsStraightRow P' _ x' 1 (1 + δ) ∧
        ((nestRightPicture k l p r).map rightMove : SpacePicture _ _).restrict
          (φ '' columnBox (-(1 + δ)) (1 + δ)) = P'.map φ) ∧
      (IsTurnable (P.restrict closedBox) ∧ IsTurnable (P'.restrict closedBox)) ∧
      ((nestLeftPicture k l p r).map leftMove : SpacePicture _ _).restrict (φ '' closedBox)ᶜ =
        ((nestRightPicture k l p r).map rightMove : SpacePicture _ _).restrict (φ '' closedBox)ᶜ ∧
      ∀ c ∈ ((nestLeftPicture k l p r).map leftMove : SpacePicture (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r))).coupons, ∀ q, c.1 q ∈ φ '' closedBox := by
  obtain ⟨φ, hφ, hm, hz, hg⟩ := exists_box_chart (δ := 1 / 4000) (by norm_num)
  have hδ : (0 : ℝ) < 1 / 4000 := by norm_num
  have hsub := Skein.closedBox_subset_columnBox hδ.le
  have hcube : φ '' closedBox = boxView ⁻¹' closedBox := Subset.antisymm
    (image_subset_iff.2 fun w hw ↦ by
      show boxView (φ w) ∈ closedBox
      rw [show boxView (φ w) = w from (hg w (hsub hw)).self_of_nhds]
      exact hw)
    fun v hv ↦ ⟨boxView v, hv, bijective_boxView.1 (hg _ (hsub hv)).self_of_nhds⟩
  have hdiff : Differentiable ℝ φ := hφ.2.1.contDiff.differentiable (by simp)
  have hturn : ∀ σ, IsTurnable ((viewedPicture σ k l p r).restrict closedBox) := fun σ ↦
    (isBranched_viewedPicture σ k l p r).isTurnable fun i j ↦
      max_neg_one_viewY_ne (chainHi_mem j.1) (chainLo_mem σ i.1)
  refine ⟨φ, 1 / 4000, rowPlace r (headMarks k l p) headPlace (map_markTip_heads k l p r),
    rowPlace r (footMarks k l p) footPlace (map_markTip_feet k l p r),
    (viewedPicture true k l p r).restrict (columnBox (-(1 + 1 / 4000)) (1 + 1 / 4000)),
    (viewedPicture false k l p r).restrict (columnBox (-(1 + 1 / 4000)) (1 + 1 / 4000)),
    hδ, hφ, hm, hz, ⟨?_, isStraightRow_heads true k l p r hδ le_rfl,
      isStraightRow_feet true k l p r hδ le_rfl,
      map_column_eq (σ := true) (k := k) (l := l) (p := p) (r := r) hδ.le hdiff hg⟩,
    ⟨?_, isStraightRow_heads false k l p r hδ le_rfl,
      isStraightRow_feet false k l p r hδ le_rfl,
      map_column_eq (σ := false) (k := k) (l := l) (p := p) (r := r) hδ.le hdiff hg⟩, ?_, ?_,
    fun c hc q ↦ ?_⟩
  · rw [RibbonPicture.restrict_restrict _ hsub]
    exact isDrawing_box true k l p r (isWordPicture_nestLeft
      (isBranched_viewedPicture true k l p r) (coupons_box true k l p r))
  · rw [RibbonPicture.restrict_restrict _ hsub]
    exact isDrawing_box false k l p r (isWordPicture_nestRight
      (isBranched_viewedPicture false k l p r) (coupons_box false k l p r))
  · rw [RibbonPicture.restrict_restrict _ hsub, RibbonPicture.restrict_restrict _ hsub]
    exact ⟨hturn true, hturn false⟩
  · rw [hcube, ← preimage_compl]
    refine RibbonPicture.eq_of_map_eq (J := 𝓡 3) bijective_boxView.1.injOn (fun v _ ↦ ?_)
      (subset_univ _) (subset_univ _) (fun d hd ↦ direction_proj_moved true k l p r hd.1)
      (fun d hd ↦ direction_proj_moved false k l p r hd.1) ?_
    · rw [mfderiv_eq_fderiv]
      exact (LinearMap.equivOfDetNeZero _ (det_fderiv_boxView_pos v).ne').injective
    · rw [← RibbonPicture.restrict_map, ← RibbonPicture.restrict_map]
      exact (congrArg (·.restrict closedBoxᶜ) (viewedPicture_eq true k l p r).symm).trans
        ((restrict_compl_box_eq r true false).trans
          (congrArg (·.restrict closedBoxᶜ) (viewedPicture_eq false k l p r)))
  · rw [hcube]
    exact coupons_subset_box true k l p r (c := (boxView ∘ c.1, c.2))
      (by rw [viewedPicture_eq]; exact ⟨c, hc, rfl⟩) q

/-- The zigzag and the cylinder show turnable drawings of their diagrams in one cube. -/
theorem exists_turnable_unit_drawing (l : ℤ) (r : ℕ) [r.AtLeastTwo] :
    ∃ (φ : E3 → E3) (δ : ℝ) (x x' : Fin (unitEnds r l).length → ℝ)
      (P P' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))),
    0 < δ ∧ IsPositiveEmbedding (standardOrientation 3) φ ∧ range φ ⊆ nestDomain.carrier ∧
      (∀ w ∈ closedBox, 0 < φ w 2) ∧
      (IsDrawing (P.restrict closedBox) (unitDiagram r l) ∧
        IsStraightRow P _ x (-(1 + δ)) (-1) ∧ IsStraightRow P _ x' 1 (1 + δ) ∧
        ((unitPicture r l).map rightMove : SpacePicture _ _).restrict
          (φ '' columnBox (-(1 + δ)) (1 + δ)) = P.map φ) ∧
      (IsDrawing (P'.restrict closedBox) (unitPlainDiagram r l) ∧
        IsStraightRow P' _ x (-(1 + δ)) (-1) ∧ IsStraightRow P' _ x' 1 (1 + δ) ∧
        (cylinderPicture r l).restrict (φ '' columnBox (-(1 + δ)) (1 + δ)) = P'.map φ) ∧
      (IsTurnable (P.restrict closedBox) ∧ IsTurnable (P'.restrict closedBox)) ∧
      ((unitPicture r l).map rightMove : SpacePicture _ _).restrict (φ '' closedBox)ᶜ =
        (cylinderPicture r l).restrict (φ '' closedBox)ᶜ ∧
      ∀ c ∈ ((unitPicture r l).map rightMove : SpacePicture (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r))).coupons, ∀ q, c.1 q ∈ φ '' closedBox := by
  obtain ⟨φ, hφ, hm, hz, hg⟩ := exists_box_chart (δ := 1 / 4000) (by norm_num)
  have hδ : (0 : ℝ) < 1 / 4000 := by norm_num
  have hsub := Skein.closedBox_subset_columnBox hδ.le
  have hcube : φ '' closedBox = boxView ⁻¹' closedBox := Subset.antisymm
    (image_subset_iff.2 fun w hw ↦ by
      show boxView (φ w) ∈ closedBox
      rw [show boxView (φ w) = w from (hg w (hsub hw)).self_of_nhds]
      exact hw)
    fun v hv ↦ ⟨boxView v, hv, bijective_boxView.1 (hg _ (hsub hv)).self_of_nhds⟩
  have hdiff : Differentiable ℝ φ := hφ.2.1.contDiff.differentiable (by simp)
  have hcoup : ∀ c ∈ ((unitPicture r l).map rightMove : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))).coupons, ∀ q, boxView (c.1 q) ∈ closedBox :=
    fun c hc q ↦ coupons_unit_subset_box l r (c := (boxView ∘ c.1, c.2))
      (by rw [unitViewed_eq]; exact ⟨c, hc, rfl⟩) q
  refine ⟨φ, 1 / 4000, rowPlace r (cylinderMarks l) headPlace (map_markTip_cylinder r l),
    rowPlace r (cylinderMarks l) (fun m ↦ footPlace (0, m)) (map_markTip_cylinder r l),
    (unitViewed l r).restrict (columnBox (-(1 + 1 / 4000)) (1 + 1 / 4000)),
    ((cylinderPicture r l).map boxView : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))).restrict (columnBox (-(1 + 1 / 4000))
        (1 + 1 / 4000)),
    hδ, hφ, hm, hz, ⟨?_, isStraightRow_unit_heads r l hδ le_rfl,
      isStraightRow_unit_feet r l hδ le_rfl, ?_⟩,
    ⟨isDrawing_cylinder r l hδ.le, isStraightRow_cylinder_heads r l hδ le_rfl,
      isStraightRow_cylinder_feet r l hδ le_rfl, cylinder_column_eq r l hdiff hg⟩,
    ⟨?_, Skein.isTurnable_of_isDrawing_id (isDrawing_cylinder r l hδ.le)⟩, ?_, fun c hc q ↦ ?_⟩
  · rw [RibbonPicture.restrict_restrict _ hsub]
    exact isDrawing_unitViewed l r
  · rw [unitViewed_eq]
    exact restrict_image_column_eq hdiff hg (fun _ hd ↦ direction_proj_unit l r hd)
      fun c hc _ q _ ↦ hsub (hcoup c hc q)
  · rw [RibbonPicture.restrict_restrict _ hsub]
    exact (isBranched_unitViewed l r).isTurnable fun i j ↦
      max_neg_one_viewY_ne (chainHi_mem (.inl j.1)) (unitLo_mem i.1)
  · rw [hcube, ← preimage_compl]
    refine RibbonPicture.eq_of_map_eq (J := 𝓡 3) bijective_boxView.1.injOn (fun v _ ↦ ?_)
      (subset_univ _) (subset_univ _) (fun d hd ↦ direction_proj_unit l r hd.1)
      (fun d hd ↦ direction_proj_cylinder r l hd.1) ?_
    · rw [mfderiv_eq_fderiv]
      exact (LinearMap.equivOfDetNeZero _ (det_fderiv_boxView_pos v).ne').injective
    · rw [← RibbonPicture.restrict_map, ← RibbonPicture.restrict_map, ← unitViewed_eq]
      exact restrict_compl_box_unit_eq r l
  · rw [hcube]
    exact hcoup c hc q

end Canon.RoundPants

namespace Canon.PantsShell

open Skein (RibbonPicture SpacePicture closedBox columnBox IsDrawing IsStraightRow IsTurnable)

/-- The heights where branches of the snake begin differ from those where they end. -/
lemma min_snakeLevel_ne (i j : Fin 7) :
    min 1 (snakeLevel (snakeSpan i).2) ≠ max (-1) (snakeLevel (snakeSpan j).1) := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  have hlo : max (-sphereHeight - 1) (snakeSpan j).1 ∈
      ({-sphereHeight - 1, -1 / 10, 2 * sphereHeight - peakHeight} : Set ℝ) := by
    fin_cases j <;> simp [snakeSpan]
    all_goals first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)
  have hhi : min (3 * sphereHeight + 1) (snakeSpan i).2 ∈
      ({3 * sphereHeight + 1, peakHeight, 2 * sphereHeight + 1 / 10} : Set ℝ) := by
    fin_cases i <;> simp [snakeSpan]
    all_goals first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)
  conv_lhs => rw [← snakeLevel_top, ← strictMono_snakeLevel.monotone.map_min]
  conv_rhs => rw [← snakeLevel_bottom, ← strictMono_snakeLevel.monotone.map_max]
  intro e
  have e' := strictMono_snakeLevel.injective e
  rcases hlo with a | a | a <;> rcases hhi with b | b | b <;> rw [a, b] at e' <;> linarith

variable {n : ℕ} [n.AtLeastTwo] {l : ℤ}
  {S : DecoratedCobordism (DecoratedSurface.gradingSphere n l)
    ((DecoratedSurface.empty n).disjointUnion (DecoratedSurface.gradingSphere n l))}
  {ι : S.Carrier → EuclideanSpace ℝ (Fin 3)}

/-- The snake shows a turnable drawing of its four slices. -/
theorem exists_turnable_snakeDrawing (hl0 : l ≠ 0) (h : IsSnakePicture S ι)
    (T : SlicedTangle (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))
      (snakeEnds l n) (snakeEnds l n)) (hT : T.slices = snakeSlices l n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P, IsDrawing (P.restrict closedBox) T ∧ IsTurnable (P.restrict closedBox) ∧
      IsStraightRow P (snakeEnds l n) snakePlace (-(1 + δ)) (-1) ∧
      IsStraightRow P (snakeEnds l n) snakePlace 1 (1 + δ) ∧
      ((RibbonPicture.ofGraph S.graph).map ι : SpacePicture (UnrolledWeightModule n)
        (CouponColour (UnrolledWeightModule n))).restrict
          (snakeChart '' columnBox (-(1 + δ)) (1 + δ)) = P.map snakeChart := by
  obtain ⟨o, d, r, f, hl⟩ := exists_isLowerLanes
  set F : SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)) :=
    (RibbonPicture.ofGraph S.graph).map ι
  set U := snakeChart '' columnBox (-(1 + δ)) (1 + δ)
  have hbox : snakeChart '' closedBox ⊆ U := image_mono (Skein.closedBox_subset_columnBox hδ.le)
  have hcube : ((F.restrict U).map snakeInv : SpacePicture _ _).restrict closedBox = inCube F := by
    rw [RibbonPicture.restrict_map, inCube]
    congr 1
    refine Prod.ext (Set.ext fun x ↦ ⟨?_, fun ⟨hx, hz⟩ ↦ ?_⟩) (Set.ext fun c ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨hx, z, -, hz⟩, hm⟩
      refine ⟨hx, z, ?_, hz⟩
      rwa [mem_preimage, ← hz, snakeInv_snakeChart] at hm
    · obtain ⟨z, hzb, hz'⟩ := hz
      refine ⟨⟨hx, hbox ⟨z, hzb, hz'⟩⟩, ?_⟩
      rwa [mem_preimage, ← hz', snakeInv_snakeChart]
    · exact fun ⟨⟨hc, p, _⟩, _⟩ ↦ ⟨hc, p, (h.coupon_mem_cube hc p).1⟩
    · rintro ⟨hc, p, hp⟩
      refine ⟨⟨hc, p, hbox hp⟩, p, ?_⟩
      obtain ⟨z, hzb, hz'⟩ := hp
      rwa [mem_preimage, ← hz', snakeInv_snakeChart]
  refine ⟨(F.restrict U).map snakeInv, hcube ▸ h.isDrawing_cube hl hl0 hT,
    hcube ▸ (h.isBranched_cube hl hl0).isTurnable min_snakeLevel_ne,
    h.isStraightRow_pulled hl hl0 le_rfl (by linarith) (.inl le_rfl),
    h.isStraightRow_pulled hl hl0 (by linarith) le_rfl (.inr le_rfl),
    (map_snakeInv_map ?_ fun x hx ↦ ?_).symm⟩
  · rintro _ (⟨x, ⟨-, hx⟩, rfl⟩ | hz)
    · exact image_subset_range _ _ hx
    · simp only [mem_iUnion, mem_range] at hz
      obtain ⟨c, hc, p, rfl⟩ := hz
      exact image_subset_range _ _ (h.coupon_mem_cube hc.1 p).1
  · obtain ⟨η, ζ, a, c, -, -, -, -, hf, hd, -⟩ := h.ribbon_spec hl hx.1
    rw [hf, hd]

end Canon.PantsShell

end
