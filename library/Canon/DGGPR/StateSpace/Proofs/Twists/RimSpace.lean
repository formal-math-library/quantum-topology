/-
The drawing outside the handlebody turned in a hole, in space.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.OffSolid
import Canon.DGGPR.StateSpace.Proofs.Twists.RimExtension
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedSlide

/-!
# The turned drawing outside the handlebody

The turn in a hole moves the part of a closing outside the handlebody only in the slide of the
linking feet, where the frame of the closing is flat.  So in space the turned drawing is the
drawing with the turned slide.

## Main results

* `FieldTheoryResults.DGGPR.isClear_turnedSlide`: the turned slide lands off the handlebody.
* `FieldTheoryResults.DGGPR.map_rimTurn_linkDrawing`: the turned drawing.
-/

open scoped ContDiff Topology
open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB DGGPR.StateSpace
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot Foot footColour linkRow cubePlace closeMap
  closeMap_cubePlace layerMap segFigure slideLanes slideSpace differentiable_layerMap
  labels_linkRow_mem rimTurn rimAngle rimTime rimCentre)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} (j : Fin (g + 1))

/-! ### Where the turn is trivial -/

/-- Near a point left of `3/2` nothing is turned. -/
theorem rimTurn_eventuallyEq_of_fst_lt {q : ℝ × ℝ × ℝ} (hq : q.1 < 3 / 2) :
    rimTurn g j (-rimAngle) =ᶠ[𝓝 q] id := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hq] with x hx
  exact rimTurn_of_fst_lt j _ hx

/-- Near a point of nonpositive height nothing is turned. -/
theorem rimTurn_eventuallyEq_of_thd_nonpos {q : ℝ × ℝ × ℝ} (hq : q.2.2 ≤ 0) :
    rimTurn g j (-rimAngle) =ᶠ[𝓝 q] id := by
  refine DefectTQFT.HandlebodyModel.rimTurn_eventuallyEq_id
    (fun _ => DefectTQFT.HandlebodyModel.neg_rimAngle_int) ?_
  rintro ⟨h, hh, e⟩
  exact (DefectTQFT.HandlebodyModel.rimWindow_bounds
    ⟨h, ⟨by linarith [hh.1], by linarith [hh.2]⟩, e⟩).1.not_ge hq

variable (s : Shrink)

/-- The frame keeps what is left of `3/2` there. -/
theorem cofillingFrame_fst_lt {p : ℝ × ℝ × ℝ} (hp : (closeMap g p).1 < 3 / 2) :
    (cofillingFrame g s p).1 < 3 / 2 := by
  show s.extend (closeMap g p).1 < 3 / 2
  rcases le_or_gt (closeMap g p).1 (11 / 10) with h | h
  · have := s.strictMono_extend.monotone h
    rw [s.extend_of_le_abs (q := 11 / 10) (by norm_num)] at this
    linarith
  · rw [s.extend_of_le_abs (le_abs.2 (Or.inl h.le))]
    exact hp

/-- Right of the cut and above the stretch the frame of the outside is flat. -/
theorem cofillingFrame_squeeze_of_ge {r : ℝ × ℝ × ℝ} (hq : 6 / 5 ≤ (closeMap g r).1)
    (hu : 34 / 100 ≤ r.2.2) : cofillingFrame g s (squeeze true r) = closeMap g r := by
  have hτ : 7 / 16 < (squeeze true r).2.2 := by
    simp [squeeze, level]
    linarith
  have e : doubleHeight (squeeze true r) = r :=
    Prod.ext rfl (Prod.ext rfl (by simp [doubleHeight, squeeze, level]; ring))
  have e' : closingStretch g r = r := by
    simp only [closingStretch, rowBand_eq_zero g (Or.inl hq), zero_mul, add_zero,
      stretchLevel_of_ge hu]
  rw [(cofillingFrame_eventuallyEq g s hτ).eq_of_nhds]
  simp only [closingFrame, Function.comp_apply, e, e']
  exact closingBend_of_ge g s hq

/-- Near such a point it is flat. -/
theorem cofillingFrame_squeeze_eventuallyEq {p : ℝ × ℝ × ℝ} (hq : 6 / 5 < (closeMap g p).1)
    (hu : 34 / 100 < p.2.2) :
    (fun r => cofillingFrame g s (squeeze true r)) =ᶠ[𝓝 p] closeMap g := by
  have h1 : ∀ᶠ r in 𝓝 p, 6 / 5 < (closeMap g r).1 :=
    (DefectTQFT.HandlebodyModel.contDiff_closeMap g).continuous.fst.continuousAt.eventually
      (lt_mem_nhds hq)
  have h2 : ∀ᶠ r in 𝓝 p, 34 / 100 < r.2.2 :=
    ((continuous_snd.comp continuous_snd).continuousAt (x := p)).eventually (lt_mem_nhds hu)
  filter_upwards [h1, h2] with r hr hr'
  exact cofillingFrame_squeeze_of_ge s hr.le hr'.le

variable {C : Type u} [Category.{v} C]

/-- The turn is trivial near the image of a point of the frame. -/
abbrev IsRimFixed (p : ℝ × ℝ × ℝ) : Prop :=
  rimTurn g j (-rimAngle) =ᶠ[𝓝 (cofillingFrame g s (squeeze true p))] id

/-- A point of the middle plane in the frame of the flat part is not turned. -/
theorem isRimFixed_of_middle {p : ℝ × ℝ × ℝ} (hx : p.1 = 1 / 2) (hu : 34 / 100 ≤ p.2.2) :
    IsRimFixed j s p := by
  rcases lt_or_ge (closeMap g p).1 (3 / 2) with h | h
  · exact rimTurn_eventuallyEq_of_fst_lt j (cofillingFrame_fst_lt s h)
  · refine rimTurn_eventuallyEq_of_thd_nonpos j (le_of_eq ?_)
    rw [cofillingFrame_squeeze_of_ge s (by linarith) hu]
    simp [closeMap, hx]

/-! ### The slide -/

/-- The turn fixes the points of the slide. -/
theorem rimTurn_slideCurve {x : HoleFoot} (hx : x.1 = .back ∨ x.1 = .front) (hxj : x.2 < g + 1)
    (t : ℝ) : rimTurn g j (-rimAngle) (DefectTQFT.HandlebodyModel.slideCurve g x t) =
      DefectTQFT.HandlebodyModel.slideCurve g x t := by
  by_cases ht : x = (Foot.front, (j : ℕ)) ∧ t ∈ rimTime j '' Icc (4 / 9) (5 / 9)
  · obtain ⟨rfl, h, hh, rfl⟩ := ht
    have hwin : h ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [(DefectTQFT.HandlebodyModel.deriv_slideCurve hwin).1]
    exact DefectTQFT.HandlebodyModel.rimTurn_rimCentre j _ hwin
  · exact (rimTurn_eventuallyEq_of_slide j hx hxj ht).eq_of_nhds

/-- The differential of the coordinates of the slide is injective. -/
theorem injective_fderiv_slideSpace (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (slideSpace g) p) := by
  intro a b h
  simp only [fderiv_slideSpace, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (mul_left_cancel₀ (by positivity) h3)
    (Prod.ext (mul_left_cancel₀ (by positivity) h1) (by linarith))

theorem injective_slideSpace : Function.Injective (slideSpace g) := by
  intro a b h
  have h' := DefectTQFT.HandlebodyModel.injective_closeMap g h
  simp only [layerMap, Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (Prod.ext h'.2.1 (by linarith [h'.2.2]))

/-- A point of the figure of moving points is on their curves. -/
theorem exists_curve_of_mem_figure {ι : Type*} (W : MovingPoints ι C)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ W.figure.1) :
    ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, z.1 = W.curve i t := by
  rw [MovingPoints.figure_eq_iSup_curveFigure] at hz
  simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
  obtain ⟨i, t, ht, a, -, b, -, c, rfl⟩ := hz
  exact ⟨i, t, ht, rfl⟩

theorem snd_figure_movingPoints {ι : Type*} (W : MovingPoints ι C) : W.figure.2 = ∅ := by
  rw [MovingPoints.figure_eq_iSup_curveFigure]
  simp [Prod.snd_iSup, curveFigure]

/-- The image of an image, when the second map is differentiable at the images of the ribbons. -/
theorem map_map_of_differentiableAt {F : Figure C} {f h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : Differentiable ℝ f) (hh : ∀ z ∈ F.1, DifferentiableAt ℝ h (f z.1)) :
    (F.map f).map h = F.map (h ∘ f) := by
  refine Prod.ext ?_ ?_
  · simp only [Figure.map, image_image]
    refine image_congr fun z hz => ?_
    rw [fderiv_comp z.1 (hh z hz) (hf z.1)]
    rfl
  · simp only [Figure.map, image_image]
    rfl

/-- Frames that agree or are both not turned show one turned figure. -/
theorem map_comp_eq_of_agree {S₀ S₁ : Figure C} {T E G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hS : S₀.map (T ∘ E) = S₁.map E) (h₀ : S₀.2 = ∅) (h₁ : S₁.2 = ∅) (hE : Function.Injective E)
    (hE' : ∀ p, Function.Injective (fderiv ℝ E p)) (hEc : Continuous E) (hGc : Continuous G)
    (hfix : ∀ z ∈ S₀.1, T (E z.1) = E z.1)
    (hG : ∀ z ∈ S₀.1, G =ᶠ[𝓝 z.1] E ∨ (T =ᶠ[𝓝 (E z.1)] id ∧ T =ᶠ[𝓝 (G z.1)] id)) :
    S₀.map (T ∘ G) = S₁.map G := by
  let push : (ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C →
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C := fun f z =>
    (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2)
  have key : ∀ z₀ ∈ S₀.1, ∀ z₁, push (T ∘ E) z₀ = push E z₁ → push (T ∘ G) z₀ = push G z₁ := by
    intro z₀ hz₀ z₁ h
    obtain ⟨p₁, v₁, ν₁, c₁⟩ := z₁
    obtain ⟨p₀, v₀, ν₀, c₀⟩ := z₀
    obtain ⟨h1, h2, h3, rfl⟩ := by simpa only [push, Prod.mk.injEq] using h
    obtain rfl : p₁ = p₀ := hE (h1.symm.trans (hfix _ hz₀))
    rcases hG _ hz₀ with hag | ⟨hTE, hTG⟩
    · have hTag : T ∘ G =ᶠ[𝓝 p₁] T ∘ E := hag.fun_comp T
      simp only [push, hTag.eq_of_nhds, hTag.fderiv_eq, hag.eq_of_nhds, hag.fderiv_eq]
      exact h
    · have hE₁ : T ∘ E =ᶠ[𝓝 p₁] E := hTE.comp_tendsto (hEc.tendsto _)
      have hG₁ : T ∘ G =ᶠ[𝓝 p₁] G := hTG.comp_tendsto (hGc.tendsto _)
      rw [hE₁.fderiv_eq] at h2 h3
      obtain rfl := hE' _ h2
      obtain rfl := hE' _ h3
      simp only [push, hG₁.eq_of_nhds, hG₁.fderiv_eq]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (by simp [Figure.map, h₀, h₁])
  · rintro ⟨z₀, hz₀, rfl⟩
    obtain ⟨z₁, hz₁, e⟩ := (congrArg Prod.fst hS).subset ⟨z₀, hz₀, rfl⟩
    exact ⟨z₁, hz₁, (key z₀ hz₀ z₁ e.symm).symm⟩
  · rintro ⟨z₁, hz₁, rfl⟩
    obtain ⟨z₀, hz₀, e⟩ := (congrArg Prod.fst hS).symm.subset ⟨z₁, hz₁, rfl⟩
    exact ⟨z₀, hz₀, key z₀ hz₀ z₁ e⟩

variable (X Y : ℕ → C)

/-- The slide turned, in its own coordinates. -/
theorem map_rimTurn_linkSlide :
    (linkSlide g X Y).map (rimTurn g j (-rimAngle) ∘ slideSpace g) =
      (turnedSlide g X Y j).map (slideSpace g) :=
  map_rimTurn_slideLanes j _ _ (fun _ h => (labels_linkRow_mem.1 h).1) _ _
    (List.getElem_idxOf (turnIndex g j).2)

/-- A point of the slide is a point of the curve of a foot, and fixed by the turn. -/
theorem linkSlide_point {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (linkSlide g X Y).1) :
    rimTurn g j (-rimAngle) (slideSpace g z.1) = slideSpace g z.1 ∧
      z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ (z.1.1, z.1.2.1) ∈ openSquare := by
  obtain ⟨i, t, ht, e⟩ := exists_curve_of_mem_figure _ hz
  rw [e]
  refine ⟨rimTurn_slideCurve j (x := (labels (linkRow (g + 1))).get i)
    (labels_linkRow_mem.1 (List.get_mem _ i)).1 (labels_linkRow_mem.1 (List.get_mem _ i)).2 t,
    ht, ?_⟩
  exact (slideLanes (g := g) (fun _ h => (labels_linkRow_mem.1 h).2)
    (DefectTQFT.HandlebodyModel.nodup_linkRow g)).pos_mem i t

/-- The points of the turned slide are those of the slide. -/
theorem exists_mem_linkSlide {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (turnedSlide g X Y j).1) : ∃ z₀ ∈ (linkSlide g X Y).1, z.1 = z₀.1 := by
  obtain ⟨z₀, hz₀, e⟩ :=
    (congrArg Prod.fst (map_rimTurn_linkSlide j X Y)).symm.subset ⟨z, hz, rfl⟩
  refine ⟨z₀, hz₀, injective_slideSpace (g := g) ?_⟩
  exact (congrArg Prod.fst e).symm.trans (linkSlide_point j X Y hz₀).1

/-- **The turned slide lands off the handlebody.** -/
theorem isClear_turnedSlide :
    IsClear g s ((turnedSlide g X Y j).map (layerMap (3 / 8) (1 / 16))) := by
  refine pointsSatisfy_map (fun z hz => ?_) (by simp [turnedSlide, snd_figure_movingPoints])
  obtain ⟨z₀, hz₀, e⟩ := exists_mem_linkSlide j X Y hz
  rw [e]
  exact (isClear_linkSlide (s := s) X Y).1 _ ⟨z₀, hz₀, rfl⟩

/-- The turned slide layer in the frame of the outside. -/
theorem map_rimTurn_slideLayer :
    (((linkSlide g X Y).map (layerMap (3 / 8) (1 / 16))).map (squeeze true)).map
        (rimTurn g j (-rimAngle) ∘ cofillingFrame g s) =
      (((turnedSlide g X Y j).map (layerMap (3 / 8) (1 / 16))).map (squeeze true)).map
        (cofillingFrame g s) := by
  have hsq : Differentiable ℝ (squeeze true) := fun p =>
    (hasFDerivAt_squeeze true p).differentiableAt
  have hl := differentiable_layerMap (3 / 8) (1 / 16)
  have hF := (contDiff_cofillingFrame g s).differentiable (by simp)
  have hflat : ∀ p : ℝ × ℝ × ℝ, 6 / 5 < (slideSpace g p).1 → 0 ≤ p.2.2 →
      (cofillingFrame g s ∘ squeeze true ∘ layerMap (3 / 8) (1 / 16)) =ᶠ[𝓝 p] slideSpace g :=
    fun p hq hu => (cofillingFrame_squeeze_eventuallyEq s hq
      (by simp [layerMap]; linarith)).comp_tendsto ((hl.continuous).tendsto p)
  have hS := map_comp_eq_of_agree (T := rimTurn g j (-rimAngle))
    (G := cofillingFrame g s ∘ squeeze true ∘ layerMap (3 / 8) (1 / 16))
    (map_rimTurn_linkSlide j X Y) (by simp [linkSlide, snd_figure_movingPoints])
    (by simp [turnedSlide, snd_figure_movingPoints]) injective_slideSpace
    injective_fderiv_slideSpace
    ((DefectTQFT.HandlebodyModel.differentiable_slideSpace (g := g)).continuous)
    (hF.continuous.comp (hsq.continuous.comp hl.continuous))
    (fun z hz => (linkSlide_point j X Y hz).1) fun z hz => by
      obtain ⟨-, ht, -⟩ := linkSlide_point j X Y hz
      rcases lt_or_ge (slideSpace g z.1).1 (3 / 2) with h | h
      · exact Or.inr ⟨rimTurn_eventuallyEq_of_fst_lt j h,
          rimTurn_eventuallyEq_of_fst_lt j (cofillingFrame_fst_lt s h)⟩
      · exact Or.inl (hflat z.1 (by linarith) ht.1)
  rw [Figure.map_map hl hsq, Figure.map_map hl hsq, map_map_of_differentiableAt (hsq.comp hl),
    Figure.map_map (hsq.comp hl) hF]
  · exact hS
  intro z hz
  refine DifferentiableAt.comp _ ?_ (hF _)
  refine DefectTQFT.HandlebodyModel.differentiableAt_rimTurn j
    DefectTQFT.HandlebodyModel.contDiff_rimAngle.neg
    (fun _ => DefectTQFT.HandlebodyModel.neg_rimAngle_int) ?_
  exact cofillingFrame_squeeze_notMem ((isClear_linkSlide (s := s) X Y).1 _ ⟨z, hz, rfl⟩)

variable [MonoidalCategory C] [RightRigidCategory C] (R : FreeMonoidalCategory (C × Bool))

/-- The linking part is its rest and the layer of the slide. -/
theorem linkPartWith_eq_sup
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) (Ly : Figure C) :
    linkPartWith g R X Y f Ly =
      linkPartWith g R X Y f ⊥ ⊔ Ly.map (layerMap (3 / 8) (1 / 16)) := by
  have h0 : (⊥ : Figure C).map (layerMap (3 / 8) (1 / 16)) = ⊥ := by
    simp [Figure.map]
    rfl
  simp only [linkPartWith, feetPart, h0, bot_sup_eq]
  ac_rfl

/-- The rest of the linking part is not turned. -/
theorem isRimFixed_linkPartWith_bot
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    PointsSatisfy (IsRimFixed j s) (linkPartWith g R X Y f ⊥) := by
  have hq : ∀ p : ℝ × ℝ × ℝ, p.2.1 ≤ cubePlace g (9 / 10) → (closeMap g p).1 < 3 / 2 := by
    intro p hy
    have e := closeMap_cubePlace g p.1 (9 / 10) p.2.2
    simp only [closeMap] at e ⊢
    have := mul_le_mul_of_nonneg_left (show 2 * p.2.1 - 1 ≤ 2 * cubePlace g (9 / 10) - 1 by
      linarith) (show (0 : ℝ) ≤ 3 * g + 6 by positivity)
    linarith
  refine pointsSatisfy_linkPartWith (Q := IsRimFixed j s) R X Y
    (fun p _ hy _ => rimTurn_eventuallyEq_of_fst_lt j (cofillingFrame_fst_lt s (hq p hy)))
    (fun p _ hy => rimTurn_eventuallyEq_of_fst_lt j (cofillingFrame_fst_lt s (hq p (hy.trans ?_))))
    (fun p hx _ hu _ => ?_) f ⟨fun z hz => ?_, fun w hw => ?_⟩
  · refine le_trans ?_ half_le_cubePlace
    have := one_div_le_one_div_of_le (show (0 : ℝ) < 6 by norm_num)
      (show (6 : ℝ) ≤ 3 * g + 6 by linarith [g.cast_nonneg (α := ℝ)])
    linarith
  · exact isRimFixed_of_middle j s hx hu
  · obtain ⟨_, hz', -⟩ := hz
    exact hz'.elim
  · obtain ⟨_, hw', -⟩ := hw
    exact hw'.elim

/-- **The turned drawing outside the handlebody**, in space, is the drawing with the turned
slide. -/
theorem map_rimTurn_linkDrawing
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) {F₀ F₁ : Figure C}
    (hF₀ : F₀ = rowLines g R 0 (1 / 2) ⊔ (linkPart g R X Y f).map (squeeze true))
    (hF₁ : F₁ = rowLines g R 0 (1 / 2) ⊔
      (linkPartWith g R X Y f (turnedSlide g X Y j)).map (squeeze true)) :
    Figure.map (rimTurn g j (-rimAngle) ∘ cofillingFrame g s)
        ({z ∈ F₀.1 | z.1 ∈ openCube}, F₀.2) =
      Figure.map (cofillingFrame g s) ({z ∈ F₁.1 | z.1 ∈ openCube}, F₁.2) := by
  have hF := (contDiff_cofillingFrame g s).differentiable (by simp)
  set A := rowLines g R 0 (1 / 2) ⊔ (linkPartWith g R X Y f ⊥).map (squeeze true)
  have hsplit : ∀ Ly : Figure C, rowLines g R 0 (1 / 2) ⊔
      (linkPartWith g R X Y f Ly).map (squeeze true) =
      A ⊔ (Ly.map (layerMap (3 / 8) (1 / 16))).map (squeeze true) := fun Ly => by
    rw [linkPartWith_eq_sup X Y R f Ly, Figure.map_sup, sup_assoc]
  have hcube : ∀ Ly : Figure C, (∀ z ∈ Ly.1, ∃ z₀ ∈ (linkSlide g X Y).1, z.1 = z₀.1) →
      ({z ∈ (A ⊔ (Ly.map (layerMap (3 / 8) (1 / 16))).map (squeeze true)).1 | z.1 ∈ openCube},
          (A ⊔ (Ly.map (layerMap (3 / 8) (1 / 16))).map (squeeze true)).2) =
        ({z ∈ A.1 | z.1 ∈ openCube}, A.2) ⊔
          (Ly.map (layerMap (3 / 8) (1 / 16))).map (squeeze true) := fun Ly hLy => by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
    · rintro ⟨h | h, hc⟩
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr h
    · rintro (⟨h, hc⟩ | h)
      · exact ⟨Or.inl h, hc⟩
      · refine ⟨Or.inr h, ?_⟩
        obtain ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ := h
        obtain ⟨z₀, hz₀, e⟩ := hLy z₁ hz₁
        obtain ⟨-, ⟨t0, t1⟩, hsq⟩ := linkSlide_point j X Y hz₀
        rw [← e] at hsq t0 t1
        refine ⟨?_, ?_, ?_⟩
        · simpa [layerMap, squeeze, openSquare] using hsq
        all_goals (simp [layerMap, squeeze, level]; linarith)
  rw [hF₀, hF₁, linkPart, hsplit, hsplit, hcube _ fun z hz => ⟨z, hz, rfl⟩,
    hcube _ fun z hz => exists_mem_linkSlide j X Y hz, Figure.map_sup, Figure.map_sup,
    map_rimTurn_slideLayer j s X Y]
  refine congrArg₂ _ (Figure.map_congr (fun z hz => ?_) fun w hw q => ?_) rfl
  · refine (?_ : rimTurn g j (-rimAngle) =ᶠ[𝓝 (cofillingFrame g s z.1)] id).comp_tendsto
      (hF.continuous.tendsto z.1)
    obtain ⟨hz | ⟨z', hz', rfl⟩, -⟩ := hz
    · simp only [rowLines, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨i, t, ht, a, -, b, -, c, rfl⟩ := hz
      refine rimTurn_eventuallyEq_of_fst_lt j (cofillingFrame_fst_lt s ?_)
      show (closeMap g (1 / 2, cubePlace g _, t)).1 < 3 / 2
      rw [closeMap_cubePlace]
      linarith [(Handlebody.rowPlace_mem (RibbonDiagramB.ends R).length i).2]
    · exact (isRimFixed_linkPartWith_bot j s X Y R f).1 z' hz'
  · rcases hw with hw | ⟨w', hw', rfl⟩
    · simp [rowLines, Prod.snd_iSup, segFigure] at hw
    · exact ((isRimFixed_linkPartWith_bot j s X Y R f).2 w' hw' q).eq_of_nhds

end FieldTheoryResults.DGGPR

end
