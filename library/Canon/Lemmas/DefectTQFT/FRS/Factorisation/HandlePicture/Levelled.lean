/-
The picture of the two caps has the value of the handle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Order

/-!
# The picture and the handle

With legs that turn once at most, the heights of the picture of the two caps fit the sideways
curves of the handle, and at each height the points of the picture stand in the order of those
curves.  So the picture has the value of the handle; with any legs, as the value does not depend
on their directions.

## Main results

* `DefectTQFT.FRS.presentedVal_pictureCurves_eq_handle`: the value.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace DefectTQFT.FRS

variable {r : ℝ → ℝ} {τ : ℝ}

/-- Two points of the plane of the centres which at equal heights keep their sides stay apart
while the places move. -/
theorem stageApart_levelled {x x' y y' v v' : ℝ} (h : v = v' → SameOrder x y x' y') :
    StageApart (1 / 2, x / 40, v / 40) (1 / 2, x' / 40, v / 40) (1 / 2, y / 40, v' / 40)
      (1 / 2, y' / 40, v' / 40) := by
  have key : ∀ {a b : ℝ}, a < b → a / 40 < b / 40 := fun h => by linarith
  rcases eq_or_ne v v' with rfl | hv
  · have hs := h rfl
    have hne : x' / 40 ≠ y' / 40 := by
      rcases hs with ⟨-, h⟩ | ⟨-, h⟩
      exacts [(key h).ne, (key h).ne']
    refine ⟨Or.inl ?_, Or.inl hne, Or.inl hne⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨key h1, key h2⟩, Or.inr ⟨key h1, key h2⟩]
  · have hv' : v / 40 ≠ v' / 40 := fun e => hv (by linarith)
    refine ⟨Or.inr (Or.inr hv'), Or.inr (Or.inr hv'), Or.inr (Or.inr ?_)⟩
    rcases lt_or_gt_of_ne hv with h | h
    exacts [Or.inl ⟨key h, key h⟩, Or.inr ⟨key h, key h⟩]

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {M N U U' : C} {f' : N ⊗ U' ⟶ M} {h : (U'ᘁ : C) ⟶ U} {f : M ⊗ U ⟶ N} {a : ℝ}

/-- The picture with legs that turn once at most has the value of the handle. -/
theorem presentedVal_turnCurves_eq_handle (hθ : TensorCat.IsRibbon θ) (hr : IsHandleRadius r)
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (ha : 0 < a) {T : Diagram (stripEnds M N) (stripEnds M N)}
    (hT : T.shape = (pictureCurves r turnCot a τ).shape (handleColouring f' h f)) :
    T.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      (handleDrawing f' h f).presentedVal hθ (isCentred_stripEnds M N)
        (isCentred_stripEnds M N) := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨E₀, hE₀⟩ := (H.isGood f' h f).exists_diagram (isCentred_stripEnds M N)
    (isCentred_stripEnds M N)
  refine Eq.trans ?_ (H.presentedVal_eq hθ isHandleHeights_handle hE₀ handleDrawing_shape)
  set P := pictureCurves r turnCot a τ
  set P' := gridCurves handleGraph handleAcross (turnPictureHeight r τ)
    (levelledBox (pictureLow r τ) (pictureHigh r τ))
  set D := T.ofShape _ hT
  rw [show T = D from (T.ofShape_eq _ hT).symm]
  obtain ⟨c₁, hc₁, c₂, hc₂, c₄, hc₄, ⟨d₁, x₁⟩, ⟨d₂, -, x₂⟩, ⟨d₄, -, x₄⟩⟩ :=
    exists_pictureTurns hr hτ
  have hplaque : ∀ c q, ((1 / 2 : ℝ), P'.square c q) = ((1 / 2 : ℝ),
      ((handleBox c).left + (handleBox c).width * q.1) / 40,
      (pictureLow r τ c + (pictureHigh r τ c - pictureLow r τ c) * q.2) / 40) := fun c q => by
    rw [show P'.square c q = _ from square_gridCurves c q]
    rfl
  have hplaque' : ∀ c q, ((1 / 2 : ℝ), P.square c q) = ((1 / 2 : ℝ),
      ((pictureBox r a τ c).left + (pictureBox r a τ c).width * q.1) / 40,
      (pictureLow r τ c + (pictureHigh r τ c - pictureLow r τ c) * q.2) / 40) := fun c q => by
    rw [show P.square c q = _ from square_gridCurves c q]
    fin_cases c <;> simp [pictureLow, pictureHigh, pictureBox]
  have hwidth : ∀ c, 0 < (pictureBox r a τ c).width ∧ 0 < (handleBox c).width ∧
      pictureLow r τ c < pictureHigh r τ c := fun c => by
    obtain ⟨-, l2, -, l4, -, l6, -⟩ := H.levels
    fin_cases c <;> refine ⟨?_, ?_, by assumption⟩ <;>
      simp only [pictureBox, handleBox] <;> linarith
  refine presentedVal_eq_of_stagewise hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) D E₀
    (fun _ => rfl) (fun i s => ((1 / 2 : ℝ), P'.curve i s))
    (fun c q => ((1 / 2 : ℝ), P'.square c q))
    hE₀ (fun _ _ => rfl) (fun b hb => ?_) (fun i j s hs s' hs' hne => ?_) (fun i s hs => ?_)
    (fun c x => ((pictureBox r a τ c).left + (pictureBox r a τ c).width * x) / 40)
    (fun c t => (pictureLow r τ c + (pictureHigh r τ c - pictureLow r τ c) * t) / 40)
    (fun c x => ((handleBox c).left + (handleBox c).width * x) / 40)
    (fun c t => (pictureLow r τ c + (pictureHigh r τ c - pictureLow r τ c) * t) / 40)
    (fun c => ?_) (fun c c' hne q hq q' hq' => ?_) (fun i c s hs q hq => ?_)
  · show ((1 / 2 : ℝ), handleAcross b.1 (level b.2) / 40,
        turnPictureHeight r τ b.1 (level b.2) / 40) =
      ((1 / 2 : ℝ), (picturePoint r turnCot τ b.1 (level b.2)).1 / 40,
        turnPictureHeight r τ b.1 (level b.2) / 40)
    have e2 := hr.toIsLineRadius.archPoint_archFinish
    have u2 : handleAcross 2 1 = 10 := (handleAcross_two 1).2.2.1 (by norm_num)
    have u4 : handleAcross 4 0 = 10 := (handleAcross_four 0).2.1 (by norm_num)
    rcases (handle_isFree_iff b).1 hb with rfl | rfl | rfl | rfl <;>
      simp [picturePoint, level, capGrid, e2, u2, u4] <;> norm_num [handleAcross]
  · exact stageApart_levelled fun e =>
      sameOrder_picture hr hτ i j hs hs' (fun h h' => hne (Prod.ext h h')) e
  · have hw := (H.contDiff i).differentiable (by simp) s
    have hv : deriv (fun s => ((1 / 2 : ℝ), P.curve i s)) s = (0,
        deriv (fun s => (picturePoint r turnCot τ i s).1) s / 40,
        deriv (turnPictureHeight r τ i) s / 40) := by
      have hu : DifferentiableAt ℝ (fun s => (picturePoint r turnCot τ i s).1) s := by
        have h1 := ((D.strand_contDiff i).differentiable (by simp) s).snd.fst.const_mul 40
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
          show (picturePoint r turnCot τ i x).1 = 40 * ((picturePoint r turnCot τ i x).1 / 40)
          ring)
      exact ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
        ((hu.hasDerivAt.div_const 40).prodMk (hw.hasDerivAt.div_const 40))).deriv
    have hv' : deriv (fun s => ((1 / 2 : ℝ), P'.curve i s)) s =
        (0, deriv (handleAcross i) s / 40, deriv (turnPictureHeight r τ i) s / 40) :=
      ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
        ((((contDiff_handleAcross i).differentiable (by simp) s).hasDerivAt.div_const 40).prodMk
          (hw.hasDerivAt.div_const 40))).deriv
    show StageSteep (deriv (fun s => ((1 / 2 : ℝ), P.curve i s)) s) _
    rw [hv, hv']
    by_cases h0 : deriv (turnPictureHeight r τ i) s = 0
    · have hne := H.regular i hs h0
      refine ⟨Or.inr ?_, Or.inl (div_ne_zero hne (by norm_num))⟩
      dsimp only
      suffices h : 0 < deriv (fun s => (picturePoint r turnCot τ i s).1) s *
          deriv (handleAcross i) s by nlinarith
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] at h0 hne ⊢
      · exact absurd h0 (H.rise s hs).1.ne'
      · obtain rfl : s = c₁ := by_contra fun hsc => d₁ s hs hsc h0
        refine mul_pos_of_neg_of_neg x₁ ?_
        have hd : ∀ {a b : ℝ}, DifferentiableAt ℝ (smoothStep a b) s := fun {a b} =>
          (contDiff_smoothStep a b).differentiable (by simp) s
        simp only [handleAcross]
        rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_add, deriv_const_mul _ hd,
          deriv_const_mul _ hd, deriv_smoothStep_of_gt (by norm_num) (by linarith [hc₁.1])]
        linarith [deriv_smoothStep_pos (by norm_num) hc₁]
      · obtain rfl : s = c₂ := by_contra fun hsc => d₂ s hs hsc h0
        refine mul_pos_of_neg_of_neg x₂ ?_
        have hd : ∀ {a b : ℝ}, DifferentiableAt ℝ (smoothStep a b) s := fun {a b} =>
          (contDiff_smoothStep a b).differentiable (by simp) s
        simp only [handleAcross]
        rw [deriv_const_sub, deriv_const_mul _ hd]
        linarith [deriv_smoothStep_pos (by norm_num) hc₂]
      · exact absurd h0 (H.rise s hs).2.1.ne'
      · obtain rfl : s = c₄ := by_contra fun hsc => d₄ s hs hsc h0
        refine mul_pos x₄ ?_
        have hd : ∀ {a b : ℝ}, DifferentiableAt ℝ (smoothStep a b) s := fun {a b} =>
          (contDiff_smoothStep a b).differentiable (by simp) s
        simp only [handleAcross]
        rw [deriv_const_add, deriv_const_mul _ hd]
        linarith [deriv_smoothStep_pos (by norm_num) hc₄]
      · exact absurd h0 (H.rise s hs).2.2.ne'
    · have h := div_ne_zero h0 (show (40 : ℝ) ≠ 0 by norm_num)
      exact ⟨Or.inl h, Or.inr (mul_self_pos.2 h)⟩
  · obtain ⟨w1, w2, w3⟩ := hwidth c
    have hd : ∀ l w x : ℝ, deriv (fun x => (l + w * x) / 40) x = w / 40 := fun l w x =>
      (((((hasDerivAt_id x).const_mul w).const_add l).div_const 40).congr_deriv (by ring)).deriv
    refine ⟨⟨fun q => hplaque' c q, ⟨by fun_prop, by fun_prop⟩, fun x _ => ?_, fun x _ => ?_⟩,
      fun q => hplaque c q, ⟨by fun_prop, by fun_prop⟩, fun x _ => ?_, fun x _ => ?_⟩ <;>
      rw [hd] <;> refine div_pos ?_ (by norm_num) <;> linarith
  · change Fin 3 at c c'
    show StageApart ((1 / 2 : ℝ), P.square c q) _ ((1 / 2 : ℝ), P.square c' q') _
    erw [hplaque', hplaque', hplaque, hplaque]
    refine stageApart_levelled fun e => absurd e ?_
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
    have hb : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
        pictureLow r τ c ≤ pictureLow r τ c + (pictureHigh r τ c - pictureLow r τ c) * t ∧
        pictureLow r τ c + (pictureHigh r τ c - pictureLow r τ c) * t ≤ pictureHigh r τ c :=
      fun c t ht => ⟨by nlinarith [(hwidth c).2.2, ht.1], by nlinarith [(hwidth c).2.2, ht.2]⟩
    have hb1 := hb c q.2 hq.2
    have hb2 := hb c' q'.2 hq'.2
    intro e
    fin_cases c <;> fin_cases c' <;> first
      | exact absurd rfl hne
      | (simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hb1 hb2 e; linarith)
  · change Fin 6 at i
    change Fin 3 at c
    show _ ∨ StageApart ((1 / 2 : ℝ), P.curve i s) _ ((1 / 2 : ℝ), P.square c q) _
    erw [hplaque', hplaque]
    rcases eq_or_ne (turnPictureHeight r τ i s)
      (pictureLow r τ c + (pictureHigh r τ c - pictureLow r τ c) * q.2) with e | e
    · rcases sameOrder_box hr hτ a i c hs hq e with h | h
      · exact Or.inl h
      · exact Or.inr (stageApart_levelled fun _ => h)
    · exact Or.inr (stageApart_levelled fun e' => absurd e' e)

/-- **The picture has the value of the handle.** -/
theorem presentedVal_pictureCurves_eq_handle (hθ : TensorCat.IsRibbon θ) (hr : IsHandleRadius r)
    {q : Bool → ℝ → ℝ} (hq : ∀ b, IsLegCot b (q b)) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : a ∈ Ioo (0 : ℝ) 1) {T : Diagram (stripEnds M N) (stripEnds M N)}
    (hT : T.shape = (pictureCurves r q a τ).shape (handleColouring f' h f)) :
    T.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      (handleDrawing f' h f).presentedVal hθ (isCentred_stripEnds M N)
        (isCentred_stripEnds M N) := by
  obtain ⟨E, hE⟩ := (pictureCurves_isGood f' h f hr isLegCot_turnCot ha hτ).exists_diagram
    (isCentred_stripEnds M N) (isCentred_stripEnds M N)
  exact (presentedVal_pictureCurves_congr f' h f hθ hr hq isLegCot_turnCot ha hτ hT hE).trans
    (presentedVal_turnCurves_eq_handle hθ hr hτ ha.1 hE)

end Value

end DefectTQFT.FRS

end
