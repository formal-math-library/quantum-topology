/-
The fillings with rows near the collar, with the legs of a site capped.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.Capped
import Canon.DGGPR.StateSpace.Proofs.Model.CapFigures
import Canon.DGGPR.StateSpace.Proofs.Model.RowCube

/-!
# Capping the legs in a filling with a row

Below depth `4` of the collar a filling with a row is straight ribbons over the marks.  When two
of the marks are the feet of a site at a half, capping them gives in the cube of the bend the
other ribbons, the legs up to depth `2` and the arch above them.

## Main results

* `FieldTheoryResults.DGGPR.image_cubeLines_collar`: the ribbons over the marks in the cube.
* `FieldTheoryResults.DGGPR.matchesBelow_rowFilling`: **a filling is straight below depth `4`**.
* `FieldTheoryResults.DGGPR.capped_rowFilling`: **the capped filling** in the cube.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold DGGPR
  DGGPR.Spanning
open DGGPR.Finger
open CGP (tubeWidth)
open CGP.GluingExists (mfderiv_velocity)
open DGGPR.StateSpace

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink} {C : Type u}

/-! ### The ribbons over the marks -/

/-- A spot of a row is under the part of the top face where the chart is a product. -/
theorem xinv_rowSpot_mem_rowTopFace (n : ℕ) (i : Fin n) :
    (Handlebody.xinv g (rowSpot s n i).1, (1 / 2 : ℝ)) ∈ rowTopFace g Shrink.id ∧
      rowFoot g Shrink.id (Handlebody.xinv g (rowSpot s n i).1, 1 / 2) = rowSpot s n i := by
  obtain ⟨h1, h2⟩ := (rowSpot_mem s n i).1
  have hg := Nat.cast_nonneg (α := ℝ) g
  have e : rowFoot g Shrink.id (Handlebody.xinv g (rowSpot s n i).1, 1 / 2) = rowSpot s n i := by
    simp [rowFoot, extend_id, xinv_left_inverse, rowSpot]
  refine ⟨⟨⟨⟨Handlebody.xinv_mem g (by linarith) (by linarith), by norm_num, by norm_num⟩, ?_⟩,
    ?_⟩, e⟩
  · simpa [rowOffset] using rowWidth_pos g
  · show rowFoot g Shrink.id _ ∈ topRegion
    rw [e]
    exact rowSpot_mem s n i

/-- **Along the lines of the collar the chart is a product.** -/
theorem mfderiv_rowChart_rowTime {q : ℝ × ℝ} (hq : q ∈ rowTopFace g s) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 6) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (rowChart g s) (q.1, q.2, rowTime g u)
        (0, 0, -deriv (rowTime g) u) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun t => collarLine (Handlebody.bordism g).outCollar true (t, rowStrip g s q)) (-u) 1 ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (rowChart g s) (q.1, q.2, rowTime g u)
        (0, -1, 0) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => collarLine (Handlebody.bordism g).outCollar true (-u, y)) (rowStrip g s q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (rowStrip g s) q (0, -1)) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (rowChart g s)
      (q.1, q.2, rowTime g u) :=
    ((contMDiffOn_rowChart g s).contMDiffAt ((isOpen_rowNhd g s).mem_nhds
      (rowChart_rowTime g s hq ⟨hu.1, hu.2.le⟩).1)).mdifferentiableAt (by simp)
  constructor
  · set c : ℝ → ℝ × ℝ × ℝ := fun t => (q.1, q.2, rowTime g (-t)) with hc
    have h : HasDerivAt c (0, 0, -deriv (rowTime g) u) (-u) := by
      refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
      have h' := ((contDiff_rowTime g).differentiable (by simp) u).hasDerivAt
      have e := HasDerivAt.comp (h₂ := rowTime g) (-u) (by rwa [neg_neg]) (hasDerivAt_neg (-u))
      rwa [mul_neg, mul_one] at e
    have he : (rowChart g s ∘ c) =ᶠ[𝓝 (-u)]
        fun t => collarLine (Handlebody.bordism g).outCollar true (t, rowStrip g s q) := by
      filter_upwards [Ioo_mem_nhds (show -6 < -u by linarith [hu.2])
        (show -u < 0 by linarith [hu.1])] with t ht
      rw [Function.comp_apply, hc]
      simp only
      rw [(rowChart_rowTime g s hq ⟨by linarith [ht.2], by linarith [ht.1]⟩).2, collarLine]
      simp [outward] <;> rfl
    have e0 : c (-u) = (q.1, q.2, rowTime g u) := by simp [hc]
    rw [← e0] at hd ⊢
    rw [mfderiv_velocity hd h, he.mfderiv_eq]
    rfl
  · set c : ℝ → ℝ × ℝ × ℝ := fun t => (q.1, q.2 - t, rowTime g u) with hc
    set d : ℝ → ℝ × ℝ := fun t => (q.1, q.2 - t) with hdd
    have hd' : HasDerivAt d (0, -1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id (0 : ℝ)).const_sub q.2)
    have h : HasDerivAt c (0, -1, 0) 0 :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_id (0 : ℝ)).const_sub q.2).prodMk
        (hasDerivAt_const _ _))
    have hd0 : d 0 = q := by simp [hdd]
    set G := fun y => collarLine (Handlebody.bordism g).outCollar true (-u, y) with hG
    have he : (rowChart g s ∘ c) =ᶠ[𝓝 0] G ∘ rowStrip g s ∘ d := by
      filter_upwards [hd'.continuousAt.eventually_mem ((isOpen_rowTopFace g s).mem_nhds
        (hd0.symm ▸ hq))] with t ht
      have e := (rowChart_rowTime g s ht (u := u) ⟨hu.1, hu.2.le⟩).2
      simp only [hdd] at e
      simp only [Function.comp_apply, hc, hdd, e, hG, collarLine]
      simp [outward] <;> rfl
    have e0 : c 0 = (q.1, q.2, rowTime g u) := by simp [hc]
    rw [← e0] at hd ⊢
    rw [mfderiv_velocity hd h, he.mfderiv_eq]
    have hstrip : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (rowStrip g s) (d 0) := by
      rw [hd0]
      exact ((contMDiffAt_topPoint g hq.2).mdifferentiableAt (by simp)).comp q
        ((contDiff_rowFoot g s).contMDiff.mdifferentiableAt (by simp))
    have hline : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) G (rowStrip g s (d 0)) :=
      (mdifferentiableAt_collarLine (Handlebody.bordism g).isLocalDiffeomorph_outCollar
        (v := -u) (by simpa [outward] using hu.1) _).comp _
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [mfderiv_comp 0 hline (hstrip.comp 0 hd'.differentiableAt.mdifferentiableAt),
      mfderiv_comp 0 hstrip hd'.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hd'.hasFDerivAt.fderiv]
    show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) G (rowStrip g s (d 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (rowStrip g s) (d 0)
        (ContinuousLinearMap.toSpanSingleton ℝ ((0, -1) : ℝ × ℝ) 1)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, hd0]

/-- **The ribbons over the marks in the cube.** -/
theorem image_cubeLines_collar (row : List (C × Bool)) {J : Set ℝ} (hJ : J ⊆ Ioo 0 6) :
    pushPoint (rowChart g Shrink.id) '' cubeLines g (rowLegs s row) (fun _ => rowTime g '' J) =
      ribbonsOver (collarLine (Handlebody.bordism g).outCollar true)
        (range (rowMark g s row)) {v | -outward true * v ∈ J} := by
  have key : ∀ (i : Fin row.length), ∀ u ∈ J,
      pushPoint (rowChart g Shrink.id) ''
          cubeLines g [((rowSpot s row.length i).1, row.get i)] (fun _ => {rowTime g u}) =
        coreFigure (collarLine (Handlebody.bordism g).outCollar true) (rowMark g s row i) (-u) := by
    intro i u hu
    obtain ⟨hq, hfoot⟩ := xinv_rowSpot_mem_rowTopFace (g := g) (s := s) row.length i
    have hv := mfderiv_rowStrip g Shrink.id hfoot (rowSpot_mem s row.length i)
    obtain ⟨e1, e2⟩ := mfderiv_rowChart_rowTime hq (hJ hu)
    have hpt := (rowChart_rowTime g Shrink.id hq ⟨(hJ hu).1, (hJ hu).2.le⟩).2
    have hstrip : rowStrip g Shrink.id (Handlebody.xinv g (rowSpot s row.length i).1, 1 / 2) =
        (rowMark g s row i).pt := congrArg (topPoint g) hfoot
    rw [hstrip] at e1 e2 hpt
    set p := rowMark g s row i with hp
    set k := -deriv (rowTime g) u with hk
    have hk0 : 0 < k := neg_pos.2 (deriv_rowTime_neg g u)
    set x : ℝ × ℝ × ℝ := (Handlebody.xinv g (rowSpot s row.length i).1, 1 / 2, rowTime g u)
    set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (rowChart g Shrink.id) x
    set D : EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun t => collarLine (Handlebody.bordism g).outCollar true (t, p.pt)) (-u) 1
    set S : EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv (𝓡 2) (𝓡∂ (2 + 1))
      (fun y => collarLine (Handlebody.bordism g).outCollar true (-u, y)) p.pt p.vec
    have h1 : ∀ a : ℝ, L (0, 0, a) = (a / k) • D := fun a => by
      rw [← show L (0, 0, k) = D from e1, ← map_smul]
      congr 1
      simp [Prod.smul_mk, div_mul_cancel₀ _ hk0.ne']
    have h2 : L (0, -1, 0) = S := by
      refine e2.trans (congrArg (fun w => (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => collarLine (Handlebody.bordism g).outCollar true (-u, y)) p.pt w :
          EuclideanSpace ℝ (Fin (2 + 1)))) ?_)
      exact hv
    have hpt' : rowChart g Shrink.id x =
        collarLine (Handlebody.bordism g).outCollar true (-u, p.pt) := by
      rw [collarLine, show -outward true * ((-u, p.pt) : ℝ × _).1 = u by simp [outward]]
      exact hpt
    have h3 : ∀ y w : ℝ, L (0, -y, w) = y • S + (w / k) • D := fun y w => by
      rw [show ((0 : ℝ), -y, w) = y • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + (0, 0, w) by simp, map_add,
        map_smul, h2, h1]
    ext z
    constructor
    · rintro ⟨_, ⟨a₀, ha₀, _, rfl, a, ha, y, hy, w, rfl⟩, rfl⟩
      obtain rfl := List.mem_singleton.1 ha₀
      refine ⟨a / k, div_pos ha hk0, y, hy, w / k, figurePoint_ext hpt' ?_ ?_ _⟩
      · show L (0, 0, a * outward (row.get i).2) = (a / k * outward p.positive) • D
        rw [h1, show p.positive = (row.get i).2 from rfl]
        ring_nf
      · show L (0, -y, w) = y • S + (w / k) • D
        exact h3 y w
    · rintro ⟨a, ha, y, hy, w, rfl⟩
      refine ⟨_, ⟨_, List.mem_singleton.2 rfl, _, rfl, a * k, mul_pos ha hk0, y, hy, w * k, rfl⟩,
        figurePoint_ext hpt' ?_ ?_ _⟩
      · show L (0, 0, a * k * outward (row.get i).2) = (a * outward p.positive) • D
        rw [h1, show p.positive = (row.get i).2 from rfl]
        congr 1
        field_simp
      · show L (0, -y, w * k) = y • S + w • D
        rw [h3, mul_div_cancel_right₀ _ hk0.ne']
  ext z
  rw [mem_ribbonsOver_iff]
  constructor
  · rintro ⟨z₀, ⟨a, ha, t, ⟨u, hu, rfl⟩, r⟩, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact ⟨_, mem_range_self i, -u, by simpa [outward] using hu,
      (key i u hu).subset (mem_image_of_mem _ ⟨_, List.mem_singleton.2 rfl, _, rfl, r⟩)⟩
  · rintro ⟨_, ⟨i, rfl⟩, v, hv, hz⟩
    have hu : -v ∈ J := by simpa [outward] using hv
    rw [← neg_neg v, ← key i _ hu] at hz
    obtain ⟨z₀, ⟨a, ha, t, ht, r⟩, e⟩ := hz
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨z₀, ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, t, ⟨-v, hu, (mem_singleton_iff.1 ht).symm⟩, r⟩, e⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {X : Fin (g + 1) → C} {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)}

/-- **Away from the top of the cube a filling is off the collar.** -/
theorem rowChart_notMem_collarBelow {p : ℝ × ℝ × ℝ}
    (hp : p ∈ (Handlebody.handleDiagram g row (DefectTQFT.HandlebodyModel.loopColours g X)
      φ).support) (hp' : p ∈ openCube) {u : ℝ}
    (ht : p.2.2 ≤ rowTime g u) :
    rowChart g s p ∉ collarBelow (Handlebody.bordism g) u := by
  rintro ⟨⟨a, y⟩, ha, e⟩
  have hmem := support_subset_rowNhd (s := s) ⟨hp, hp'⟩
  have e' : rowMap g s p =
      Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (y, a.1 0)) := by
    rw [← toSpace_rowChart g s hmem, ← e, Handlebody.toSpace_outCollar]
  have hlt : Canon.HandlebodyProfile.rounded (g + 1) (Skein.ofCoords3 (rowMap g s p)) <
      Canon.DoubleModel.collarLevel (g + 1) u := by
    rw [e', Skein.ofCoords3_coords3, Canon.DoubleModel.rounded_spaceCollar]
    exact Canon.DoubleModel.strictMono_collarLevel (g + 1) ha
  obtain ⟨hflat, hz⟩ : (∀ k, 1 / 2 ≤ Canon.HandlebodyProfile.factor (g + 1) k
      (Skein.ofCoords3 (rowMap g s p))) ∧ |(rowMap g s p).2.2| ≤ collarHeightAt g u := by
    rcases Handlebody.handleDiagram_support g hp with h | ⟨i, t, ⟨t1, -⟩, rfl⟩
    · refine ⟨half_le_factor_rowMap g s h hp'.2.1.le, ?_⟩
      rw [rowMap_of_le g s h.1 h.2.1]
      simpa using (collarHeightAt_pos g u).le
    · have hx := rowFoot_xinv_rowPlace g s row.length i
      have hb : 0 ≤ Handlebody.bendUp (bendHeight g) t ∧
          Handlebody.bendUp (bendHeight g) t ≤ (raiseIso g).symm (collarHeightAt g u) := by
        have h0 : 0 ≤ Handlebody.bendShare t := Real.smoothTransition.nonneg _
        have h1 : Handlebody.bendShare t ≤ 1 := Real.smoothTransition.le_one _
        have hh := bendHeight_pos g
        have htu : bendHeight g * (t - 9 / 10) ≤ (raiseIso g).symm (collarHeightAt g u) := by
          have : t ≤ rowTime g u := ht
          rw [rowTime] at this
          rw [mul_comm]
          exact (le_div_iff₀ hh).1 (by linarith)
        rw [Handlebody.bendUp]
        exact ⟨mul_nonneg hh.le (mul_nonneg (by linarith) h0),
          le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) h1) hh.le) htu⟩
      have hA : Handlebody.bendAlong t ∈ Icc (12 / 5 : ℝ) (27 / 10) := by
        have h0 : 0 ≤ Handlebody.bendShare t := Real.smoothTransition.nonneg _
        have h1 : Handlebody.bendShare t ≤ 1 := Real.smoothTransition.le_one _
        rcases le_or_gt t (19 / 20) with h | h
        · constructor <;> rw [Handlebody.bendAlong] <;> nlinarith
        · rw [Handlebody.bendAlong_of_ge h.le]; norm_num
      have hq : s.extend ((3 * (g : ℝ) + 6) *
          Handlebody.xinv g (Handlebody.rowPlace row.length i) - 3 / 2) =
          (rowSpot s row.length i).1 := congrArg Prod.fst hx
      refine ⟨fun k => (half_lt_factor g (w := ((rowSpot s row.length i).1, Handlebody.bendAlong t))
        ⟨(rowSpot_mem s row.length i).1, by linarith [hA.1], by linarith [hA.2]⟩ ?_ ?_ k).le, ?_⟩
      · simp [rowMap, bentMap, Skein.ofCoords3_apply, hq]
      · simp [rowMap, bentMap, Handlebody.bendMap, rowOffset, Skein.ofCoords3_apply]
      · have hpos : 0 ≤ raiseBy g (Handlebody.bendUp (bendHeight g) t) := by
          rw [← raiseBy_of_le g (z := 0) (by linarith [bendHeight_pos g])]
          exact (strictMono_raiseBy g).monotone hb.1
        simpa [rowMap, bentMap, Handlebody.bendMap, rowOffset, abs_of_nonneg hpos] using
          ((strictMono_raiseBy g).monotone hb.2).trans_eq (raiseBy_symm g _)
  have h2 : (rowMap g s p).2.2 ^ 2 ≤
      Canon.HandlebodyProfile.edge - Canon.DoubleModel.collarLevel (g + 1) u := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans_eq
      (Real.sq_sqrt (sub_pos.2 (collarLevel_lt_edge g u)).le)
  rw [Canon.HandlebodyProfile.rounded, Canon.HandlebodyProfile.profile_eq_edge hflat] at hlt
  simp [Skein.ofCoords3_apply] at hlt
  linarith

/-- The parts of a filling in the cube off the collar and in it. -/
theorem rowChart_mem_collarBelow_iff
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((rowCubeFigure g row X φ).map (cubeShrink g s)).1) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 6) :
    rowChart g Shrink.id z.1 ∈ collarBelow (Handlebody.bordism g) u ↔ rowTime g u < z.1.2.2 := by
  constructor
  · intro h
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    by_contra ht
    rw [show rowChart g Shrink.id (cubeShrink g s z₀.1) = rowChart g s z₀.1 from
      (congrFun rowChart_eq_comp _).symm] at h
    exact rowChart_notMem_collarBelow (Diagram.fst_mem_support_of_mem_figure _ hz₀.1) hz₀.2
      (not_lt.1 ht) h
  · intro ht
    have ht2 : 19 / 20 < z.1.2.2 := (rowTime_mem_Ioo g hu).1.trans ht
    rcases fst_shrunkFigure.subset hz with ⟨a, ha, t, ht', x, -, y, -, w, rfl⟩ | hz
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      obtain ⟨v, hv, rfl⟩ := exists_rowTime_eq g (t := t)
        ⟨lt_of_le_of_lt ((strictAnti_rowTime g).antitone hu.2) ht, ht'.2⟩
      rw [(rowChart_rowTime g Shrink.id (xinv_rowSpot_mem_rowTopFace row.length i).1
        ⟨hv.1, hv.2.le⟩).2]
      refine mem_image_of_mem _ ?_
      show halfLineCoord (halfLineMk v) < u
      rw [halfLineCoord_mk_of_nonneg hv.1.le]
      exact (strictAnti_rowTime g).lt_iff_gt.1 ht
    · obtain ⟨q, -, -, -, h⟩ := exists_of_mem_loopRibbons hz
      linarith

/-- Below depth `u` a filling is upright ribbons over its row. -/
theorem sep_shrunkFigure_high {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 6) :
    {z ∈ ((rowCubeFigure g row X φ).map (cubeShrink g s)).1 | rowTime g u < z.1.2.2} =
      cubeLines g (rowLegs s row) fun _ => rowTime g '' Ioo 0 u := by
  obtain ⟨h19, -⟩ := rowTime_mem_Ioo g hu
  ext z
  constructor
  · rintro ⟨hz, ht⟩
    rcases fst_shrunkFigure.subset hz with ⟨a, ha, t, ht', r⟩ | hz
    · obtain ⟨x, hx, y, hy, w, rfl⟩ := r
      obtain ⟨v, hv, e⟩ := exists_rowTime_eq g (t := t)
        ⟨lt_of_le_of_lt ((strictAnti_rowTime g).antitone hu.2) ht, ht'.2⟩
      exact ⟨a, ha, t, ⟨v, ⟨hv.1, (strictAnti_rowTime g).lt_iff_gt.1 (e ▸ ht)⟩, e⟩,
        x, hx, y, hy, w, rfl⟩
    · obtain ⟨q, -, -, -, h⟩ := exists_of_mem_loopRibbons hz
      linarith
  · rintro ⟨a, ha, _, ⟨v, hv, rfl⟩, x, hx, y, hy, w, rfl⟩
    obtain ⟨h1, h2⟩ := rowTime_mem_Ioo g (u := v) ⟨hv.1, hv.2.le.trans hu.2⟩
    exact ⟨fst_shrunkFigure.ge (Or.inl ⟨a, ha, _, ⟨by linarith, h2⟩, x, hx, y, hy, w, rfl⟩),
      strictAnti_rowTime g hv.2⟩

variable (g s row X φ) in
/-- **A filling is straight below depth `4`.** -/
theorem matchesBelow_rowFilling :
    MatchesBelow (R := DecoratedSurface.empty) (S := rowSurface g s row) (Handlebody.bordism g)
      (rowFilling g s row X φ).graph.figure 4
      (straightRibbons (R := DecoratedSurface.empty) (S := rowSurface g s row)
        (Handlebody.bordism g) (rowSurface g s row).marks 4) := by
  have h4 : (4 : ℝ) ∈ Ioc (0 : ℝ) 6 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, fun w hw => ?_⟩
  · show _ = ribbonsOver _ _ _
    rw [← image_cubeLines_collar row (Ioo_subset_Ioo le_rfl (by norm_num)),
      ← sep_shrunkFigure_high (X := X) (φ := φ) h4, figure_rowFilling_cube]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      exact ⟨z, ⟨hz, (rowChart_mem_collarBelow_iff hz h4).1 hw⟩, rfl⟩
    · rintro ⟨z, ⟨hz, ht⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (rowChart_mem_collarBelow_iff hz h4).2 ht⟩
  · rw [figure_rowFilling] at hw
    obtain ⟨w₀, hw₀, -, ρ, hρ, -⟩ := hw
    obtain ⟨c, rfl⟩ := hw₀
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ h
    rw [hρ q] at h
    refine rowChart_notMem_collarBelow (Or.inr (mem_iUnion.2 ⟨c, _, (ρ q).2, rfl⟩))
      ((Handlebody.handleDiagram g row _ φ).plaque_mem_openCube c _ (ρ q).2) ?_ h
    show (Handlebody.handleSquare g _).2.2 ≤ _
    simp only [Handlebody.handleSquare]
    linarith [(ρ q).2.2.2, (rowTime_mem_Ioo g h4).1]

/-- **The capped filling.**  Two marks at the feet of a site at a half are joined by the arch. -/
theorem capped_rowFilling {b : Bool} {D : C} {m : Set (MarkedPoint C (Handlebody.surface g))}
    {hm : m.Finite} {hi : InjOn MarkedPoint.pt m}
    (σ : Site (⟨Handlebody.extendedSurface g, m, hm, hi⟩ : DecoratedSurface C))
    (hplane : ∀ a, σ.plane a = (siteDisc g 1 b).map g (squash (tubeWidth 1) a))
    (hcol : σ.spot.colour = D) {lL lR : List (ℝ × C × Bool)}
    (hlegs : rowLegs s row = lL ++ capLegs b D ++ lR)
    (hfar : ∀ a ∈ lL ++ lR, 3 / 10 ≤ |a.1 - capCentre b|) :
    capped (R := DecoratedSurface.empty)
        (S := (⟨Handlebody.extendedSurface g, m, hm, hi⟩ : DecoratedSurface C))
        (Handlebody.bordism g) σ
        (rowFilling g s row X φ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (rowChart g Shrink.id)
        ((cubeLines g (lL ++ lR) (fun _ => Ico (1 / 6 : ℝ) 1) ∪ loopRibbons g X ∪
            cubeLines g (capLegs b D) (fun _ => Ico (1 / 6) (rowTime g 2)) ∪
            cubeBand (archWindow g b) D {t | arch t 2 ≤ 2}),
          ((rowCubeFigure g row X φ).map (cubeShrink g s)).2) := by
  set F := (rowCubeFigure g row X φ).map (cubeShrink g s) with hF
  set rc := rowChart g Shrink.id
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 6 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h19, t1⟩ := rowTime_mem_Ioo g h1
  obtain ⟨t2, -⟩ := rowTime_mem_Ioo g (u := 2) ⟨by norm_num, by norm_num⟩
  have t21 : rowTime g 2 < rowTime g 1 := strictAnti_rowTime g (by norm_num)
  have hband : pushPoint rc '' cubeBand (archWindow g b) D {t | arch t 2 < 1} =
      archBand (σ.outWindow (R := DecoratedSurface.empty) (Handlebody.bordism g)) D
        {t | arch t 2 < 1} := by
    refine image_pushPoint_cubeBand D
      (fun t _ => (contDiff_archWindow g b).differentiable (by simp) _) (fun t ht => ?_)
      fun t ht => ?_
    · exact ((contMDiffOn_rowChart g Shrink.id).contMDiffAt ((isOpen_rowNhd g Shrink.id).mem_nhds
        (eventually_rowChart_archWindow g b
          (lt_trans (show arch t 2 < 1 from ht) (by norm_num))).self_of_nhds.1)).mdifferentiableAt
        (by simp)
    · filter_upwards [eventually_rowChart_archWindow g b
        (lt_trans (show arch t 2 < 1 from ht) (by norm_num : (1 : ℝ) < 6))] with p hp
      exact hp.2.trans (congrArg (fun y => (Handlebody.bordism g).outCollar (halfLineMk (p 2), y))
        (hplane _).symm)
  have hspot : ∀ a ∈ capLegs b D, ∃ top, (a.1, (27 / 10 : ℝ)) =
      (siteDisc g 1 b).place (squash (tubeWidth 1) (Site.legFoot top)) := fun a ha => by
    simp only [capLegs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨false, ?_⟩
      rw [place_siteDisc_foot]
      norm_num [capCentre, outward]
      ring
    · refine ⟨true, ?_⟩
      rw [place_siteDisc_foot]
      norm_num [capCentre, outward]
  -- a point of the filling is under a leg when it is on a leg above the time of depth `1`
  have hleg : ∀ z ∈ F.1, (rc z.1 ∈ legsBelow (R := DecoratedSurface.empty)
      (S := (⟨Handlebody.extendedSurface g, m, hm, hi⟩ : DecoratedSurface C))
      (Handlebody.bordism g) σ ↔
        rowTime g 1 < z.1.2.2 ∧ ∃ a ∈ capLegs b D, z.1.1 = Handlebody.xinv g a.1) := by
    intro z hz
    rcases lt_or_ge (rowTime g 1) z.1.2.2 with ht | ht
    swap
    · exact iff_of_false (fun h => (ht.not_gt ((rowChart_mem_collarBelow_iff hz h1).1
        (legsBelow_subset σ le_rfl h))).elim) fun h => ht.not_gt h.1
    obtain ⟨a, ha, _, ⟨v, hv, rfl⟩, x, -, y, -, w, rfl⟩ :=
      (sep_shrunkFigure_high h1).subset ⟨hz, ht⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨hq, hfoot⟩ := xinv_rowSpot_mem_rowTopFace (g := g) (s := s) row.length i
    have hv6 : v ∈ Ioc (0 : ℝ) 6 := ⟨hv.1, by linarith [hv.2]⟩
    refine Iff.trans ?_ (and_iff_right ht).symm
    refine (iff_of_eq (congrArg (fun x => x ∈ legsBelow (R := DecoratedSurface.empty)
      (S := (⟨Handlebody.extendedSurface g, m, hm, hi⟩ : DecoratedSurface C))
      (Handlebody.bordism g) σ) (rowChart_rowTime g Shrink.id hq hv6).2)).trans ?_
    constructor
    · rintro ⟨q, ⟨-, top, e⟩, e'⟩
      have e2 : q.2 = rowStrip g Shrink.id (Handlebody.xinv g (rowSpot s row.length i).1, 1 / 2) :=
        congrArg Prod.snd ((Handlebody.bordism g).injective_outCollar e')
      rw [e, show (σ.mark top).pt = σ.plane (Site.legFoot top) from rfl, hplane, TopDisc.map,
        rowStrip] at e2
      have e3 := injOn_topPoint g ((siteDisc g 1 b).place_mem _)
        (hfoot.symm ▸ rowSpot_mem s row.length i) e2
      rw [hfoot, place_siteDisc_foot] at e3
      refine ⟨(capCentre b + 9 / 50 * outward top, D, !top), ?_, ?_⟩
      · cases top <;> simp [capLegs, outward, sub_eq_add_neg]
      · exact congrArg (Handlebody.xinv g) (congrArg Prod.fst e3).symm
    · rintro ⟨c, hc, e⟩
      obtain ⟨top, htop⟩ := hspot c hc
      refine ⟨(halfLineMk v, _), ⟨?_, top, ?_⟩, rfl⟩
      · rw [halfLineCoord_mk_of_nonneg hv.1.le]
        exact hv.2
      · show rowStrip g Shrink.id _ = σ.plane _
        rw [hplane, TopDisc.map, ← htop, rowStrip, hfoot]
        exact congrArg (topPoint g) (Prod.ext ((Handlebody.strictMono_xinv g).injective e) rfl)
  have hne : ∀ a ∈ lL ++ lR, ∀ c ∈ capLegs b D, a.1 ≠ c.1 := fun a ha c hc e => by
    have := hfar a ha
    rw [e, abs_sub_capCentre_of_mem_capLegs hc] at this
    norm_num at this
  have hsplit : cubeLines g (rowLegs s row) (fun _ => Ico (1 / 6 : ℝ) 1) =
      cubeLines g (lL ++ lR) (fun _ => Ico (1 / 6 : ℝ) 1) ∪
        cubeLines g (capLegs b D) (fun _ => Ico (1 / 6 : ℝ) 1) := by
    simp only [hlegs, cubeLines_append]
    tauto_set
  -- the cube figure
  have hcube : {z ∈ F.1 | ¬(rowTime g 1 < z.1.2.2 ∧
        ∃ a ∈ capLegs b D, z.1.1 = Handlebody.xinv g a.1)} ∪
        cubeBand (archWindow g b) D {t | arch t 2 < 1} =
      cubeLines g (lL ++ lR) (fun _ => Ico (1 / 6 : ℝ) 1) ∪ loopRibbons g X ∪
        cubeLines g (capLegs b D) (fun _ => Ico (1 / 6) (rowTime g 2)) ∪
        cubeBand (archWindow g b) D {t | arch t 2 ≤ 2} := by
    have hlegband := cubeBand_legs (g := g) (b := b) D (J := Icc 1 2) Subset.rfl
    ext z
    constructor
    · rintro (⟨hz, hz'⟩ | ⟨t, ht, r⟩)
      · rw [hF] at hz
        rcases fst_shrunkFigure.subset hz with hz | hz
        · rcases hsplit.subset hz with hz | ⟨a, ha, t, ht, r⟩
          · exact Or.inl (Or.inl (Or.inl hz))
          · have hle : t ≤ rowTime g 1 := by
              obtain ⟨x, -, y, -, w, rfl⟩ := r
              exact not_lt.1 fun h => hz' ⟨h, a, ha, rfl⟩
            rcases lt_or_ge t (rowTime g 2) with h | h
            · exact Or.inl (Or.inr ⟨a, ha, t, ⟨ht.1, h⟩, r⟩)
            · obtain ⟨u, hu, e⟩ := intermediate_value_Icc' (show (1 : ℝ) ≤ 2 by norm_num)
                (continuous_rowTime g).continuousOn ⟨h, hle⟩
              obtain ⟨t', ht', r'⟩ := hlegband.ge ⟨a, ha, t, ⟨u, hu, e⟩, r⟩
              exact Or.inr ⟨t', (show arch t' 2 ∈ Icc (1 : ℝ) 2 from ht').2, r'⟩
        · exact Or.inl (Or.inl (Or.inr hz))
      · exact Or.inr ⟨t, show arch t 2 ≤ 2 from le_of_lt (lt_of_lt_of_le ht (by norm_num)), r⟩
    · rintro (((hz | hz) | ⟨a, ha, t, ht, r⟩) | ⟨t, ht, r⟩)
      · refine Or.inl ⟨hF ▸ fst_shrunkFigure.ge (Or.inl (hsplit.ge (Or.inl hz))), ?_⟩
        obtain ⟨a, ha, t, -, x, -, y, -, w, rfl⟩ := hz
        rintro ⟨-, c, hc, e⟩
        exact hne a ha c hc ((Handlebody.strictMono_xinv g).injective e)
      · refine Or.inl ⟨hF ▸ fst_shrunkFigure.ge (Or.inr hz), fun h => ?_⟩
        obtain ⟨q, -, -, -, hle⟩ := exists_of_mem_loopRibbons hz
        linarith [h.1]
      · refine Or.inl ⟨hF ▸ fst_shrunkFigure.ge (Or.inl (hsplit.ge (Or.inr
          ⟨a, ha, t, ⟨ht.1, lt_trans (lt_trans ht.2 t21) t1⟩, r⟩))), ?_⟩
        obtain ⟨x, -, y, -, w, rfl⟩ := r
        exact fun h => lt_irrefl _ ((h.1.trans ht.2).trans t21)
      · rcases lt_or_ge (arch t 2) 1 with h | h
        · exact Or.inr ⟨t, h, r⟩
        obtain ⟨a, ha, t', ⟨u, hu, rfl⟩, r'⟩ := hlegband.subset
          (show z ∈ _ from ⟨t, show arch t 2 ∈ Icc (1 : ℝ) 2 from ⟨h, ht⟩, r⟩)
        have hle : rowTime g u ≤ rowTime g 1 := (strictAnti_rowTime g).antitone hu.1
        have hge : rowTime g 2 ≤ rowTime g u := (strictAnti_rowTime g).antitone hu.2
        refine Or.inl ⟨hF ▸ fst_shrunkFigure.ge (Or.inl (hsplit.ge (Or.inr
          ⟨a, ha, _, ⟨by linarith, by linarith⟩, r'⟩))), ?_⟩
        obtain ⟨x, -, y, -, w, rfl⟩ := r'
        exact fun h => hle.not_gt h.1
  have hfig := (figure_rowFilling_cube (g := g) (s := s) (X := X) (φ := φ))
  refine Prod.ext ?_ (congrArg Prod.snd hfig :)
  show {z ∈ (rowFilling g s row X φ).graph.figure.1 | z.1 ∉ _} ∪ archBand _ _ _ =
    pushPoint rc '' _
  rw [hfig, hcol]
  refine (congrArg (_ ∪ ·) hband.symm).trans ?_
  show {z ∈ pushPoint rc '' F.1 | z.1 ∉ _} ∪ pushPoint rc '' _ = pushPoint rc '' _
  rw [← hcube, image_union]
  refine congrArg (· ∪ _) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, fun h' => h ((hleg z hz).2 h')⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, fun h' => h ((hleg z hz).1 h')⟩

end FieldTheoryResults.DGGPR

end
