import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureArcs
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Arms
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Pieces

/-!
# The middle of the figure of a cup or cap against its direction

The middle part of the figure consists of an arc, a crossing, a twist beside a vertical strand and
slides. Placed in the slice they make the turned middle with its normals.

## Main results

* `RibbonSkein.OtherBridge.isPieces_middle_cupTurn`, `isPieces_middle_capTurn`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

namespace RibbonSkein.OtherBridge

open Canon (CouponColour SlicedTangle)
open RibbonDiagramB.OtherBridge (generatorExpression nestPair)

universe u v

variable {C : Type u} [Category.{v} C]

/-- A retraction of nothing is nothing. -/
theorem map_placeBox_bot (y κ h w : ℝ) : (⊥ : Figure C).map (placeBox y κ h w) = ⊥ := by
  simp [Figure.map]
  rfl

/-- A placed figure of graphs consists of arms of the turned middle. -/
theorem IsPieces.toArms {ι : Type*} {F : Figure C} {X Y : ι → ℝ → ℝ}
    {n : ι → ℝ → ℝ × ℝ × ℝ} {σ : ι → ℝ} {k : ι → C}
    (hF : IsPieces F (fun i => graphCurve (X i) (Y i)) n (fun _ => Icc 0 1) σ k)
    (hX : ∀ i, Differentiable ℝ (X i)) (hY : ∀ i, Differentiable ℝ (Y i)) (top : Bool) (L : ℕ)
    (V : C) (arm : ι → Fin 2) (y κ h₀ w : ℝ) {lo hi : ℝ} (hw : 0 < w) (hlo : lo = h₀)
    (hhi : hi = h₀ + w) (hσ : ∀ i, σ i = outward (armUp (!top) (arm i))) (hk : ∀ i, k i = V)
    (hmoved : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      turnMoved top L (turnBack top (arm i) (h₀ + w * t)) = (X i t, y + κ * Y i t, h₀ + w * t))
    (hn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ),
      ((n i t).1, κ * (n i t).2.1, w * (n i t).2.2) =
        c • turnNormal top (turnBack top (arm i) (h₀ + w * t))) :
    IsPieces (F.map (placeBox y κ h₀ w)) (fun _ : Unit => turnMoved top L)
      (fun _ => turnNormal top) (fun _ => ⋃ i, turnBack top (arm i) '' Icc lo hi)
      (fun _ => outward top) fun _ => V := by
  subst hlo hhi
  have hg : ∀ i, Differentiable ℝ (graphCurve (X i) (Y i)) := fun i t =>
    (hasDerivAt_graphCurve (hX i t) (hY i t)).differentiableAt
  have hp := hF.place hg y κ lo w
  choose c hc hc' using fun i t => exists_hasDerivAt_turnBack top (arm i) (lo + w * t)
  have hr := hp.reparam (η := fun _ => turnMoved top L) (m := fun _ => turnNormal top)
    (φ := fun i t => turnBack top (arm i) (lo + w * t))
    (φ' := fun i t => c i t * w * turnBackSign top (arm i))
    (ε := fun i => turnBackSign top (arm i)) (ρ := fun _ => outward top) (τ := fun _ => V)
    (fun _ => zero_lt_one) (fun i => (differentiable_placeBox _ _ _ _).comp (hg i))
    (fun _ => differentiable_turnMoved top L)
    (fun i t _ => (HasDerivAt.comp (h := fun t => lo + w * t) t (hc' i t)
      (((hasDerivAt_id' t).const_mul w).const_add lo)).congr_deriv (by ring))
    (fun i t ht => (hmoved i t ht).symm)
    (fun i t _ => ⟨c i t * w, mul_pos (hc i t) hw, rfl⟩) hn
    (fun i => by rw [hσ, turnBackSign]; cases armUp (!top) (arm i) <;> simp [outward]) hk
  refine hr.merge.congr_params fun _ => iUnion_congr fun i => ?_
  rw [← image_image (turnBack top (arm i)) (fun t => lo + w * t)]
  congr 1
  rw [← image_image (fun t => lo + t) (fun t => w * t), image_mul_left_Icc hw.le zero_le_one,
    image_const_add_Icc]
  simp

/-- The crossing seen at the levels of a cap. -/
theorem crossPoint_capLevel {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    crossPoint (turnLevel false (21 / 32 + 1 / 64 * t)) =
      ⟨1 - 2 * smoothStep (4 / 9) (5 / 9) t,
        smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t⟩ := by
  rcases le_or_gt t (8 / 9) with h | h
  · have hd : turnLevel false (21 / 32 + 1 / 64 * t) = (1 - t) / 2 := by
      rw [show 21 / 32 + 1 / 64 * t = turnHeight false ((1 - t) / 2) by
        rw [turnHeight_cap_of_mem ⟨by linarith, by linarith [ht.1]⟩]; ring, turnLevel_turnHeight]
    have e1 := smoothStep_one_sub (a := 4 / 9) (b := 5 / 9) (by norm_num) t
    have e2 := smoothStep_one_sub (a := 7 / 9) (b := 8 / 9) (by norm_num) t
    have e3 := smoothStep_one_sub (a := 1 / 9) (b := 2 / 9) (by norm_num) t
    norm_num at e1 e2 e3
    rw [hd, crossPoint, show 2 * ((1 - t) / 2) = 1 - t by ring, e1, e2, e3]
    apply Complex.ext
    · simp; ring
    · simp
  · have hd : turnLevel false (21 / 32 + 1 / 64 * t) ≤ 1 / 18 := turnLevel_le (by
      rw [turnHeight_cap_of_mem ⟨le_rfl, by norm_num⟩]
      simp [outward]
      linarith)
    rw [crossPoint_of_le hd, smoothStep_of_ge (a := 4 / 9) (by norm_num) (by linarith),
      smoothStep_of_ge (a := 1 / 9) (by norm_num) (by linarith),
      smoothStep_of_ge (a := 7 / 9) (by norm_num) h.le]
    apply Complex.ext <;> norm_num

/-- The arms in the crossing, in the coordinates of the crossing. -/
theorem turnMoved_crossing (top : Bool) (L : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    turnMoved top L (turnBack top i (21 / 32 + 1 / 64 * t)) =
      (crossX (if turnRight top i then 1 / 4 else -(1 / 4)) t,
        1 / 2 + 1 / 4 * (if turnRight top i then crossY (1 / 4) (3 / 4) t
          else crossY (3 / 4) (1 / 4) t),
        21 / 32 + 1 / 64 * t) ∧
      turnNormal top (turnBack top i (21 / 32 + 1 / 64 * t)) = (1, 0, 0) := by
  have hd : turnLevel top (21 / 32 + 1 / 64 * t) ∈ Icc (0 : ℝ) (1 / 2) := by
    constructor
    · refine le_turnLevel ?_
      cases top
      · rw [turnHeight_cap_of_le le_rfl]; simp [outward]; linarith [ht.2]
      · simp [turnHeight, outward]; linarith [ht.1]
    · refine turnLevel_le ?_
      cases top
      · rw [turnHeight_cap_of_mem ⟨by norm_num, le_rfl⟩]; simp [outward]; linarith [ht.1]
      · simp [turnHeight, outward]; linarith [ht.2]
  refine ⟨?_, turnNormal_back_of_le top i hd⟩
  rw [turnMoved_back_low top L i ⟨hd.1, by linarith [hd.2]⟩]
  cases top
  · rw [crossPoint_capLevel ht]
    split_ifs <;> simp [crossX, crossY, outward] <;> constructor <;> ring
  · have hl : turnLevel true (21 / 32 + 1 / 64 * t) = t / 2 := by
      rw [show 21 / 32 + 1 / 64 * t = turnHeight true (t / 2) by simp [turnHeight]; ring,
        turnLevel_turnHeight]
    rw [hl, crossPoint, show 2 * (t / 2) = t by ring]
    split_ifs <;> simp [crossX, crossY, outward] <;> constructor <;> ring

/-- The arms beside the crossing. -/
theorem turnMoved_twist (top : Bool) (L : ℕ) (i : Fin 2) {h : ℝ}
    (hh : h ∈ bif top then Icc (43 / 64 : ℝ) (11 / 16) else Icc (5 / 8) (21 / 32)) :
    turnMoved top L (turnBack top i h) = (1 / 2, 1 / 2 + armEnd i / 4, h) ∧
      1 / 2 ≤ turnLevel top h := by
  have hd : 1 / 2 ≤ turnLevel top h := by
    refine le_turnLevel ?_
    cases top <;> simp only [cond_true, cond_false, mem_Icc] at hh
    · rw [turnHeight_cap_of_mem ⟨by norm_num, le_rfl⟩]; simp [outward]; linarith [hh.2]
    · simp [turnHeight, outward]; linarith [hh.1]
  refine ⟨?_, hd⟩
  rw [turnMoved_back_high top L i (by linarith), armY_eq_middle]
  cases top <;> simp only [cond_true, cond_false, mem_Icc] at hh <;>
    constructor <;> linarith [hh.1, hh.2]

/-- The slides of the arms into the middle and out of it. -/
theorem armY_struct (L : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    armY L i (11 / 16 + 1 / 16 * t) = 1 / 2 + 1 / 4 * slidePath (armEnd i) (rowPos i) t ∧
      armY L i (1 / 2 + 1 / 8 * t) = 1 / 2 + 1 / 4 * slidePath (rowPos i) (armEnd i) t ∧
      armY L i (3 / 4 + 1 / 4 * t) = slidePath (1 / 2 + 1 / 4 * rowPos i) (rowPos (L + i)) t ∧
      armY L i (0 + 1 / 2 * t) = slidePath (rowPos (L + i)) (1 / 2 + 1 / 4 * rowPos i) t := by
  have hf := (isFlatPath_armInner i).comp_affine (1 / 2) (1 / 4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [armY, wrapPath_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩, armInner,
      wrapPath_of_ge (isFlatPath_const _) (by linarith [ht.1])]
    ring_nf
  · rw [armY, wrapPath_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩, armInner,
      wrapPath_of_le (isFlatPath_const _) (by linarith [ht.2])]
    ring_nf
  · rw [armY, wrapPath_of_ge hf (by linarith [ht.1]),
      show armInner i 1 = rowPos i from wrapPath_one (isFlatPath_const _) _ _]
    ring_nf
  · rw [armY, wrapPath_of_le hf (by linarith [ht.2]),
      show armInner i 0 = rowPos i from wrapPath_zero (isFlatPath_const _) _ _]
    ring_nf

/-- The slides of a cup above the twist. -/
theorem turnMoved_cupSlide (L : ℕ) (i : Fin 2) {h : ℝ} (hh : 11 / 16 ≤ h) :
    turnMoved true L (turnBack true i h) = (1 / 2, armY L i h, h) ∧
      turnNormal true (turnBack true i h) = (1, 0, 0) := by
  have hd : 1 ≤ turnLevel true h := le_turnLevel (by simp [turnHeight, outward]; linarith)
  exact ⟨turnMoved_back_high true L i (by linarith), turnNormal_back_of_ge true i (by linarith)⟩

/-- The slides of a cap below the twist. -/
theorem turnMoved_capSlide (L : ℕ) (i : Fin 2) {h : ℝ} (hh : h ≤ 5 / 8) :
    turnMoved false L (turnBack false i h) = (1 / 2, armY L i h, h) ∧
      turnNormal false (turnBack false i h) = (1, 0, 0) := by
  have hd : 1 ≤ turnLevel false h := le_turnLevel (by
    rw [turnHeight_cap_of_ge (by norm_num)]; simp [outward]; linarith)
  exact ⟨turnMoved_back_high false L i (by linarith), turnNormal_back_of_ge false i (by linarith)⟩

/-- The arc in the middle of a turned cup or cap. -/
theorem isPieces_arc_placed (top : Bool) (L : ℕ) (V : C) :
    IsPieces ((Boundary.arcsFigure top 0 (RibbonDiagramB.point (V, true))).map
        (placeBox (1 / 2) (1 / 4) (bif top then 5 / 8 else 43 / 64)
          (bif top then 1 / 32 else 1 / 64)))
      (fun _ : Unit => turnMoved top L) (fun _ => turnNormal top) (fun _ => Icc 0 1)
      (fun _ => outward top) fun _ => V := by
  obtain ⟨hA, hAf⟩ := figureCores_arc top true V
  rw [show -outward true = (-1 : ℝ) by simp [outward]] at hA
  have hp : IsPieces (Boundary.arcsFigure top 0 (RibbonDiagramB.point (V, true)))
      (fun _ : Unit => arc top 0 (1 / 2, 1 / 2)) (fun _ _ => (1, 0, 0)) (fun _ => Icc 0 1)
      (fun _ => -1) fun _ => V :=
    ⟨hA.trans (iUnion_const _).symm, fun z hz => by
      obtain ⟨t, ht, r, -, he⟩ := hA.subset (mem_image_of_mem _ hz)
      exact ⟨(), t, ht, congrArg Prod.fst he, hAf z hz⟩, Boundary.arcsFigure_snd ..⟩
  have hd : Differentiable ℝ (arc top 0 (1 / 2, 1 / 2)) :=
    (contDiff_arc top 0 _).differentiable (by simp)
  have hr := (hp.place (fun _ => hd) (1 / 2) (1 / 4) (bif top then 5 / 8 else 43 / 64)
    (bif top then 1 / 32 else 1 / 64)).reparam (η := fun _ => turnMoved top L)
    (m := fun _ => turnNormal top) (φ := fun _ t => bif top then 1 - t else t)
    (φ' := fun _ _ => bif top then -1 else 1) (ε := fun _ => bif top then -1 else 1)
    (ρ := fun _ => outward top) (τ := fun _ => V) (fun _ => zero_lt_one)
    (fun _ => (differentiable_placeBox _ _ _ _).comp hd) (fun _ => differentiable_turnMoved top L)
    (fun _ t _ => by
      cases top
      exacts [hasDerivAt_id t, (hasDerivAt_id t).const_sub 1])
    (fun _ t ht => by
      show placeBox _ _ _ _ (arc top 0 (1 / 2, 1 / 2) t) =
        turnMoved top L (bif top then 1 - t else t)
      have hσ : arcHeight (bif top then 1 - t else t) = arcHeight t := by
        cases top
        exacts [rfl, arcHeight_one_sub t]
      have h0 : (plainArc (bif top then 1 - t else t)).2 ≤ 0 := by
        show -arcHeight _ ≤ 0
        rw [hσ]
        linarith [arcHeight_nonneg ht]
      rw [turnMoved, turnPlain_eq_turnCube top L (by linarith), turnCurve,
        crossPoint_of_le (by linarith)]
      have hS := smoothStep_third_one_sub t
      have h0' := arcHeight_nonneg ht
      cases top
      · simp [placeBox, arc, turnCube, plainArc, level, outward,
          turnHeight_cap_of_le (show -arcHeight t ≤ 0 by linarith)]
        constructor <;> ring
      · simp only [cond_true] at hσ ⊢
        simp [placeBox, arc, turnCube, plainArc, level, outward, turnHeight, hσ]
        simp only [one_div] at hS
        rw [hS]
        constructor <;> ring)
    (fun _ t _ => ⟨1, one_pos, by cases top <;> simp⟩)
    (fun _ t ht => ⟨1, one_pos, by
      have hq : twistPoint ((bif top then 1 - t else t) - 1) = 1 := by
        rw [← exp_twistLog, twistLog_of_le, Complex.exp_zero]
        cases top <;> simp only [cond_true, cond_false] <;> linarith [ht.1, ht.2]
      simp [turnNormal, hq]⟩)
    (fun _ => by cases top <;> simp [outward]) fun _ => rfl
  refine hr.congr_params fun _ => ?_
  cases top
  · exact image_id' _
  · show (fun t : ℝ => 1 - t) '' Icc 0 1 = _
    rw [image_const_sub_Icc]
    norm_num

/-- The crossing in the middle of a turned cup or cap. -/
theorem isPieces_cross_placed (top : Bool) (L : ℕ) (V : C) :
    IsPieces (((RibbonDiagramB.point (V, true)).tubeFigure
          (Block.cross Block.front Block.lHalf Block.rHalf) ⊔
        (RibbonDiagramB.point (V, false)).tubeFigure
          (Block.cross Block.back Block.rHalf Block.lHalf)).map
        (placeBox (1 / 2) (1 / 4) (21 / 32) (1 / 64)))
      (fun _ : Unit => turnMoved top L) (fun _ => turnNormal top)
      (fun _ => ⋃ i, turnBack top i '' Icc (21 / 32) (43 / 64)) (fun _ => outward top)
      fun _ => V := by
  set j : Fin 2 := bif top then 1 else 0 with hj
  have hj' : turnRight top j ∧ ¬ turnRight top j.rev := by
    cases top <;> simp [hj, turnRight]
  have hup : armUp (!top) j = true ∧ armUp (!top) j.rev = false := by
    cases top <;> simp [hj, armUp]
  have hmain : ∀ (a side : Bool) (l : Fin 2), (turnRight top l ↔ side = true) →
      armUp (!top) l = a →
      IsPieces (((RibbonDiagramB.point (V, a)).tubeFigure
          (Block.cross (bif side then Block.front else Block.back)
            (bif side then Block.lHalf else Block.rHalf)
            (bif side then Block.rHalf else Block.lHalf))).map
          (placeBox (1 / 2) (1 / 4) (21 / 32) (1 / 64)))
        (fun _ : Unit => turnMoved top L) (fun _ => turnNormal top)
        (fun _ => ⋃ _ : Fin 1, turnBack top l '' Icc (21 / 32) (43 / 64)) (fun _ => outward top)
        fun _ => V := by
    intro a side l hl ha
    have hg := (hasGraphs_cross ((V, a) : C × Bool) side side).isPieces
    refine hg.toArms (fun _ => (isFlatPath_crossX _).contDiff.differentiable (by simp))
      (fun _ => by cases side <;> exact (isFlatPath_crossY _ _).contDiff.differentiable (by simp))
      top L V (fun _ => l) _ _ _ _ (by norm_num) rfl (by norm_num) (fun _ => by rw [ha])
      (fun _ => rfl) (fun _ t ht => ?_) fun _ t ht => ?_
    · rw [(turnMoved_crossing top L l ht).1]
      cases side
      · simp [if_neg (mt hl.1 (by simp))]
      · simp [if_pos (hl.2 rfl)]
    · exact ⟨1, one_pos, by rw [(turnMoved_crossing top L l ht).2]; simp⟩
  rw [Figure.map_sup]
  refine ((hmain true true j (iff_of_true hj'.1 rfl) hup.1).sup
    (hmain false false j.rev (iff_of_false hj'.2 (by simp)) hup.2)).congr_params
      fun _ => ?_
  ext t
  cases top <;> simp [hj, Fin.exists_fin_two, or_comm]

/-- The strand beside the twist. -/
theorem isPieces_beside_placed (top : Bool) (L : ℕ) (V : C) :
    IsPieces ((RibbonDiagramB.point (V, false)).cylinder.map
        (placeBox (bif top then 1 / 2 else 5 / 8) (1 / 8) (bif top then 43 / 64 else 5 / 8)
          (bif top then 1 / 64 else 1 / 32)))
      (fun _ : Unit => turnMoved top L) (fun _ => turnNormal top)
      (fun _ => ⋃ _ : Fin 1, turnBack top (bif top then 0 else 1) ''
        bif top then Icc (43 / 64) (11 / 16) else Icc (5 / 8) (21 / 32))
      (fun _ => outward top) fun _ => V := by
  have hg := (hasGraphs_cylinder (A := RibbonDiagramB.point (V, false)) (n := 1)
    (fun _ => (V, false)) (fun _ => 1 / 2) range_const.symm).isPieces
  cases top <;>
    refine hg.toArms (fun _ => differentiable_const _) (fun _ => differentiable_const _) _ L V
      (fun _ => _) _ _ _ _ (by norm_num) rfl (by norm_num) (fun _ => by simp [armUp])
      (fun _ => rfl) (fun _ t ht => ?_) fun _ t ht => ⟨1, one_pos, ?_⟩
  all_goals simp only [cond_true, cond_false]
  · rw [(turnMoved_twist false L 1 (h := 5 / 8 + 1 / 32 * t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
    norm_num [armEnd]
  · have h2 := (turnMoved_twist false L 1
      (h := 5 / 8 + 1 / 32 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
    rw [turnNormal_back false _ (by simpa using le_trans (by norm_num) h2)]
    simp [turnRight]
  · rw [(turnMoved_twist true L 0 (h := 43 / 64 + 1 / 64 * t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
    norm_num [armEnd]
  · have h2 := (turnMoved_twist true L 0
      (h := 43 / 64 + 1 / 64 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
    rw [turnNormal_back true _ (by simpa using le_trans (by norm_num) h2)]
    simp [turnRight]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The twist in the middle of a turned cup or cap. -/
theorem isPieces_twist_placed (top : Bool) (L : ℕ) (V : C) :
    IsPieces (((RibbonDiagramB.point (V, true)).tubeFigure Block.fullTurn).map
        (placeBox (bif top then 5 / 8 else 1 / 2) (1 / 8) (bif top then 43 / 64 else 5 / 8)
          (bif top then 1 / 64 else 1 / 32)))
      (fun _ : Unit => turnMoved top L) (fun _ => turnNormal top)
      (fun _ => ⋃ _ : Fin 1, turnBack top (bif top then 1 else 0) ''
        bif top then Icc (43 / 64) (11 / 16) else Icc (5 / 8) (21 / 32))
      (fun _ => outward top) fun _ => V := by
  have hg := isPieces_tube_point ((V, true) : C × Bool) Block.contDiff_fullTurn
    (X := fun _ => 1 / 2) (Y := fun _ => 1 / 2) fun t => Block.fullTurn_app_centre t
  cases top <;>
    refine hg.toArms (fun _ => differentiable_const _) (fun _ => differentiable_const _) _ L V
      (fun _ => _) _ _ _ _ (by norm_num) rfl (by norm_num) (fun _ => by simp [armUp])
      (fun _ => rfl) (fun _ t ht => ?_) fun _ t ht => ⟨_, Block.fullTurn_scale_pos t, ?_⟩
  all_goals simp only [cond_true, cond_false]
  · rw [(turnMoved_twist false L 0 (h := 5 / 8 + 1 / 32 * t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
    norm_num [armEnd]
  · have h2 := (turnMoved_twist false L 0
      (h := 5 / 8 + 1 / 32 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
    have hang : twistPoint (turnLevel false (5 / 8 + 1 / 32 * t)) =
        ⟨Real.cos (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t),
          Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) / 2⟩ := by
      rcases le_or_gt t (5 / 9) with h | h
      · have hl : turnLevel false (5 / 8 + 1 / 32 * t) = 1 - t / 2 := by
          rw [show 5 / 8 + 1 / 32 * t = turnHeight false (1 - t / 2) by
            rw [turnHeight_cap_of_ge (by linarith)]; ring, turnLevel_turnHeight]
        have e := smoothStep_one_sub (a := 4 / 9) (b := 5 / 9) (by norm_num) t
        norm_num at e
        rw [hl, twistPoint, twistAngle, show 2 * (1 - t / 2) - 1 = 1 - t by ring, e,
          show 2 * Real.pi * (1 - smoothStep (4 / 9) (5 / 9) t) =
            2 * Real.pi - 2 * Real.pi * smoothStep (4 / 9) (5 / 9) t by ring,
          Real.cos_two_pi_sub, Real.sin_two_pi_sub]
        simp [neg_div]
      · have hl : turnLevel false (5 / 8 + 1 / 32 * t) ≤ 13 / 18 := turnLevel_le (by
          rw [turnHeight_cap_of_ge le_rfl]; simp [outward]; linarith)
        rw [twistPoint, twistAngle, smoothStep_of_ge (a := 4 / 9) (by norm_num) h.le,
          smoothStep_of_le (a := 4 / 9) (by norm_num) (by linarith)]
        simp
    rw [turnNormal_back false _ (by simpa using le_trans (by norm_num) h2),
      if_pos (by simp [turnRight])]
    simp only [hang]
    simp [Block.fullTurn, Block.spin, Block.lin, outward]
    ring
  · rw [(turnMoved_twist true L 1 (h := 43 / 64 + 1 / 64 * t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]
    norm_num [armEnd]
  · have h2 := (turnMoved_twist true L 1
      (h := 43 / 64 + 1 / 64 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
    have hl : turnLevel true (43 / 64 + 1 / 64 * t) = (1 + t) / 2 := by
      rw [show 43 / 64 + 1 / 64 * t = turnHeight true ((1 + t) / 2) by simp [turnHeight]; ring,
        turnLevel_turnHeight]
    rw [turnNormal_back true _ (by simpa using le_trans (by norm_num) h2),
      if_pos (by simp [turnRight])]
    simp only [hl]
    rw [twistPoint, twistAngle, show 2 * ((1 + t) / 2) - 1 = t by ring]
    simp [Block.fullTurn, Block.spin, Block.lin, outward]
    ring

end RibbonSkein.OtherBridge
