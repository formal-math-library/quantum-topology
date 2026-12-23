/-
Loops of an arc ball with the crossing-free order have the value of the loop on the grid.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BallLoop.Value
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Stagewise

/-!
# Comparing loops of an arc ball

A drawing on the graph of the loop, framed towards the viewer, whose left ribbon rises and whose
right ribbon, wherever it has one height twice, is further left the second time, is moved in
stages to a drawing on the grid.  So only orders and signs are needed for its value.

## Main definitions

* `DefectTQFT.FRS.IsBallLoopOrdered`: the orders and signs.

## Main results

* `DefectTQFT.FRS.presentedVal_of_isBallLoopOrdered`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace DefectTQFT.FRS

/-- The orders and signs of a drawn loop with upright rectangles `Q 0 × Z 0` at the bottom and
`Q 1 × Z 1` on the left ribbon: no two of its points meet in the projection, and where it is
horizontal it runs to the left. -/
structure IsBallLoopOrdered (γ : Fin 2 → ℝ → ℝ × ℝ × ℝ) (Q Z : Fin 2 → ℝ → ℝ) : Prop where
  bottom : (γ 0 0).2.2 = Z 0 1 ∧ (γ 1 0).2.2 = Z 0 1
  top : (γ 0 1).2.2 = Z 1 0 ∧ (γ 1 1).2.2 = Z 1 1
  rising : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (γ 0) s).2.2
  leaving : ∀ s ∈ Ioc (0 : ℝ) 1, Z 0 1 < (γ 1 s).2.2
  arriving : ∃ t < (1 : ℝ), ∀ s ∈ Ioo t 1, Z 1 1 < (γ 1 s).2.2
  beside : ∀ s ∈ Ico (0 : ℝ) 1, (γ 1 s).2.2 ∈ Icc (Z 1 0) (Z 1 1) → Q 1 1 < (γ 1 s).2.1
  right : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    (γ 0 s).2.2 = (γ 1 s').2.2 → (γ 0 s).2.1 < (γ 1 s').2.1
  order : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    s < s' → (γ 1 s).2.2 = (γ 1 s').2.2 → (γ 1 s').2.1 < (γ 1 s).2.1
  turn : ∀ s ∈ Icc (0 : ℝ) 1, (deriv (γ 1) s).2.2 = 0 → (deriv (γ 1) s).2.1 < 0

/-- A turn which runs strictly to the left and keeps clear of the upper rectangle up to `t`. -/
def loopSlant (t s : ℝ) : ℝ :=
  22 - 2 * s - 6 * smoothStep t 1 s

theorem strictAnti_loopSlant {t : ℝ} (ht : t < 1) : StrictAnti (loopSlant t) := fun s s' h => by
  simp only [loopSlant]
  linarith [monotone_smoothStep ht h.le]

theorem deriv_loopSlant_neg {t : ℝ} (ht : t < 1) (s : ℝ) : deriv (loopSlant t) s < 0 := by
  have hd := ((contDiff_smoothStep t 1).differentiable (by simp) s).hasDerivAt
  have h : HasDerivAt (loopSlant t) (-(2 * 1) - 6 * deriv (smoothStep t 1) s) s :=
    (((hasDerivAt_id' s).const_mul 2).const_sub 22).sub (hd.const_mul 6)
  rw [h.deriv]
  linarith [(monotone_smoothStep ht).deriv_nonneg (x := s)]

theorem loopSlant_of_le {t s : ℝ} (ht : t < 1) (hs : s ≤ t) : loopSlant t s = 22 - 2 * s := by
  simp only [loopSlant]
  rw [smoothStep_of_le ht hs]
  ring

theorem loopSlant_isLoopTurn {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) : IsLoopTurn (loopSlant t) where
  smooth := (contDiff_const.sub (contDiff_const.mul contDiff_id)).sub
    (contDiff_const.mul (contDiff_smoothStep _ _))
  start := by
    rw [loopSlant_of_le ht.2 (by linarith [ht.1])]
    norm_num
  finish := by
    simp only [loopSlant]
    rw [smoothStep_of_ge ht.2 le_rfl]
    norm_num
  mem s hs := by
    simp only [loopSlant]
    constructor <;> linarith [hs.1, hs.2, smoothStep_nonneg t 1 s, smoothStep_le_one t 1 s]
  clear s hs := by
    rw [loopSlant_of_le ht.2 (by linarith [ht.1, hs.2])]
    linarith [hs.2]
  turn := deriv_loopSlant_neg ht.2 _
  straddle _ _ h h' := strictAnti_loopSlant ht.2 (h.trans h')

/-- Two points stay apart in the stages if, where their heights agree, they keep the order of
their places, and if, where their final places agree, they keep the order of their heights. -/
theorem stageApart_of_orders {p p' q q' : ℝ × ℝ × ℝ}
    (hx : p.2.2 = q.2.2 → SameOrder p.2.1 q.2.1 p'.2.1 q'.2.1)
    (hz : p'.2.1 = q'.2.1 → SameOrder p.2.2 q.2.2 p'.2.2 q'.2.2) : StageApart p p' q q' := by
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_ne p.2.2 q.2.2 with h | h
    exacts [Or.inl (hx h), Or.inr (Or.inr h)]
  · rcases eq_or_ne p.2.2 q.2.2 with h | h
    · rcases hx h with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [Or.inl h'.ne, Or.inl h'.ne']
    · exact Or.inr (Or.inr h)
  · rcases eq_or_ne p'.2.1 q'.2.1 with h | h
    exacts [Or.inr (Or.inr (hz h)), Or.inl h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : C}

/-- The velocity of a ribbon on the grid. -/
theorem deriv_ballLoopDrawing {f : ℝ → ℝ} (hf : IsLoopTurn f) (a : 𝟙_ C ⟶ X ⊗ Y)
    (e : X ⟶ (Yᘁ : C)) (r : Fin 2) (s : ℝ) :
    deriv ((ballLoopDrawing hf a e).strand r) s =
      (0, deriv (ballLoopAcross f r) s / 40, deriv (ballLoopHeight r) s / 40) :=
  ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
    (((contDiff_ballLoopAcross hf r).differentiable (by simp) s).hasDerivAt.div_const 40 |>.prodMk
      (((contDiff_ballLoopHeight r).differentiable (by simp) s).hasDerivAt.div_const 40))).deriv

/-- The rectangles of the grid are upright. -/
theorem isUprightBox_ballLoopDrawing {f : ℝ → ℝ} (hf : IsLoopTurn f) (a : 𝟙_ C ⟶ X ⊗ Y)
    (e : X ⟶ (Yᘁ : C)) (c : Fin 2) :
    IsUprightBox ((ballLoopDrawing hf a e).plaque c)
      (fun x => ((ballLoopBox c).left + (ballLoopBox c).width * x) / 40)
      (fun t => ((ballLoopBox c).bottom + (ballLoopBox c).height * t) / 40) := by
  have hd : ∀ p m x : ℝ, deriv (fun x => (p + m * x) / 40) x = m / 40 := fun p m x => by
    rw [((((hasDerivAt_id' x).const_mul m).const_add p).div_const 40).deriv]
    simp
  have hp := (ballLoopDrawing_isGridDrawing hf a e).box_pos c
  refine ⟨fun q => (ballLoopDrawing_isGridDrawing hf a e).plaque_eq c q,
    ⟨(contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _,
      (contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _⟩,
    fun x _ => ?_, fun x _ => ?_⟩ <;> rw [hd]
  exacts [div_pos hp.1 (by norm_num), div_pos hp.2 (by norm_num)]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (a : 𝟙_ C ⟶ X ⊗ Y) (e : X ⟶ (Yᘁ : C))

include hθ in
/-- The slanted turn and the straight one give one value. -/
theorem presentedVal_loopSlant {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    (ballLoopDrawing (loopSlant_isLoopTurn ht) a e).presentedVal hθ
        (RibbonDiagramB.isCentred_boundary _) (RibbonDiagramB.isCentred_boundary _) =
      (ballLoopDrawing ballLoopTurn_isLoopTurn a e).presentedVal hθ
        (RibbonDiagramB.isCentred_boundary _) (RibbonDiagramB.isCentred_boundary _) := by
  have hS := loopSlant_isLoopTurn ht
  have hG := ballLoopTurn_isLoopTurn
  set S := ballLoopDrawing hS a e with hSdef
  set G := ballLoopDrawing hG a e with hGdef
  have h40 : ∀ {x y : ℝ}, x / 40 = y / 40 → x = y := fun h => (div_left_inj' (by norm_num)).1 h
  have hlt : ∀ {x y : ℝ}, x < y → x / 40 < y / 40 := fun h =>
    (div_lt_div_iff_of_pos_right (by norm_num)).2 h
  have cross : ∀ {s s' : ℝ}, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
      ballLoopHeight 0 s = ballLoopHeight 1 s' →
        14 / 40 < loopSlant t s' / 40 ∧ 14 / 40 < ballLoopTurn s' / 40 := by
    intro s s' hs hs' hw
    obtain ⟨⟨-, a1⟩, -, -, -, b5⟩ := ballLoop_bounds hS hs'
    obtain ⟨-, -, -, -, b6⟩ := ballLoop_bounds hG hs'
    simp only [ballLoopAcross] at b5 b6
    have hle : ballLoopHeight 1 s' ≤ 14 := by
      rw [← hw]
      simp only [ballLoopHeight, quadHeight]
      linarith [hs.2]
    have h1 : s' ≠ 1 := by
      rintro rfl
      norm_num [ballLoopHeight, quadHeight] at hle
    exact ⟨hlt (by linarith [(b5 (by linarith)).resolve_right h1]),
      hlt (by linarith [(b6 (by linarith)).resolve_right h1])⟩
  have key : ∀ (r r' : Fin 2) {s s' : ℝ}, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
      (r, s) ≠ (r', s') → ballLoopHeight r s = ballLoopHeight r' s' →
      SameOrder (ballLoopAcross (loopSlant t) r s / 40) (ballLoopAcross (loopSlant t) r' s' / 40)
        (ballLoopAcross ballLoopTurn r s / 40) (ballLoopAcross ballLoopTurn r' s' / 40) := by
    intro r r' s s' hs hs' hne hw
    fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one] at hw hne ⊢
    · simp only [ballLoopHeight, quadHeight] at hw
      exact (hne (Prod.ext rfl (by linarith))).elim
    · exact Or.inl (cross hs hs' hw)
    · exact Or.inr (cross hs' hs hw.symm)
    · simp only [ballLoopHeight, quadHeight] at hw
      rcases lt_trichotomy s s' with hss | hss | hss
      · have : s + s' = 4 / 3 := by nlinarith
        exact Or.inr ⟨hlt (hS.straddle s s' (by linarith) (by linarith)),
          hlt (hG.straddle s s' (by linarith) (by linarith))⟩
      · exact (hne (Prod.ext rfl hss)).elim
      · have : s + s' = 4 / 3 := by nlinarith
        exact Or.inl ⟨hlt (hS.straddle s' s (by linarith) (by linarith)),
          hlt (hG.straddle s' s (by linarith) (by linarith))⟩
  have hshape : ∀ {f g : ℝ → ℝ} (hf : IsLoopTurn f) (hg : IsLoopTurn g),
      (ballLoopDrawing hg a e).shape = ⟨(ballLoopDrawing hf a e).graph,
        (ballLoopDrawing hf a e).colouring, (ballLoopDrawing hg a e).strand,
        fun _ _ => (1, 0, 0), (ballLoopDrawing hg a e).plaque⟩ := fun _ _ => rfl
  refine presentedVal_eq_of_stagewise hθ _ _ S G (fun _ => rfl) G.strand G.plaque (hshape hS hG)
    (fun _ _ => rfl) (fun b hb => (not_isFree_ballLoop b hb).elim) ?_ ?_ _ _ _ _
    (fun c => ⟨isUprightBox_ballLoopDrawing hS a e c, isUprightBox_ballLoopDrawing hG a e c⟩)
    ?_ ?_
  · show ∀ r r' : Fin 2, _
    intro r r' s hs s' hs' hne
    refine stageApart_of_orders (fun h => ?_) (fun h => ?_)
    · exact key r r' hs hs' hne (h40 h)
    · have hw : ballLoopHeight r s ≠ ballLoopHeight r' s' := fun hw => hne (by
        obtain ⟨rfl, rfl⟩ := ballLoop_injective hG r r' hs hs' (h40 h) hw
        rfl)
      rcases hw.lt_or_gt with hw | hw
      exacts [Or.inl ⟨hlt hw, hlt hw⟩, Or.inr ⟨hlt hw, hlt hw⟩]
  · show ∀ r : Fin 2, _
    intro r s hs
    rw [deriv_ballLoopDrawing hS, show deriv (G.strand r) s = _ from
      deriv_ballLoopDrawing hG a e r s]
    by_cases hd : deriv (ballLoopHeight r) s = 0
    · obtain ⟨rfl, rfl, -⟩ := ballLoop_critical hd
      have h := mul_pos_of_neg_of_neg
        (div_neg_of_neg_of_pos hS.turn (show (0 : ℝ) < 40 by norm_num))
        (div_neg_of_neg_of_pos hG.turn (show (0 : ℝ) < 40 by norm_num))
      exact ⟨Or.inr h, Or.inl (right_ne_zero_of_mul h.ne')⟩
    · have h : deriv (ballLoopHeight r) s / 40 ≠ 0 := div_ne_zero hd (by norm_num)
      exact ⟨Or.inl h, Or.inr (mul_self_pos.2 h)⟩
  · show ∀ c c' : Fin 2, _
    intro c c' hne q hq q' hq'
    have key : ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
        StageApart (S.plaque (0 : Fin 2) q) (G.plaque (0 : Fin 2) q) (S.plaque (1 : Fin 2) q')
          (G.plaque (1 : Fin 2) q') := by
      intro q hq q' hq'
      rw [(isUprightBox_ballLoopDrawing hS a e 0).eq, (isUprightBox_ballLoopDrawing hG a e 0).eq,
        (isUprightBox_ballLoopDrawing hS a e 1).eq, (isUprightBox_ballLoopDrawing hG a e 1).eq]
      have h := hlt (show (2 : ℝ) + 3 * q.2 < 14 + 4 * q'.2 by linarith [hq.2.2, hq'.2.1])
      exact stageApart_of_orders (fun h' => absurd h' h.ne) fun _ => Or.inl ⟨h, h⟩
    fin_cases c <;> fin_cases c'
    exacts [absurd rfl hne, key q hq q' hq', (key q' hq' q hq).symm, absurd rfl hne]
  · show ∀ r c : Fin 2, _
    intro r c s hs q hq
    rw [(isUprightBox_ballLoopDrawing hS a e c).eq, (isUprightBox_ballLoopDrawing hG a e c).eq]
    obtain ⟨⟨-, a1⟩, -, a3, a4, a5⟩ := ballLoop_bounds hS hs
    obtain ⟨-, -, -, -, a6⟩ := ballLoop_bounds hG hs
    simp only [ballLoopAcross, mem_Icc] at a3 a5 a6
    obtain ⟨⟨q1, q1'⟩, q2, q2'⟩ := hq
    have hbox : (c = 0 ∧ (ballLoopBox c).bottom + (ballLoopBox c).height * q.2 ≤ 5) ∨
        (c = 1 ∧ 14 ≤ (ballLoopBox c).bottom + (ballLoopBox c).height * q.2 ∧
          (ballLoopBox c).bottom + (ballLoopBox c).height * q.2 ≤ 18) := by
      revert c
      refine Fin.forall_fin_two.2 ⟨Or.inl ⟨rfl, ?_⟩, Or.inr ⟨rfl, ?_, ?_⟩⟩ <;>
        simp only [ballLoopBox] <;> linarith
    rcases eq_or_ne (ballLoopHeight r s)
        ((ballLoopBox c).bottom + (ballLoopBox c).height * q.2) with hw | hw
    · rcases hbox with ⟨rfl, hb⟩ | ⟨rfl, hb, hb'⟩
      · left
        fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one] at hw ⊢
        · simp only [ballLoopBox] at hw hb
          obtain rfl : s = 0 := by linarith [hs.1]
          exact ⟨false, true, (by decide : ((0 : Fin 2), false) ∈ ballLoopLegs 0 true), rfl,
            show q.2 = (1 : ℝ) by linarith⟩
        · simp only [ballLoopBox] at hw hb
          obtain rfl : s = 0 := a4 (by linarith)
          refine ⟨false, true, (by decide : ((1 : Fin 2), false) ∈ ballLoopLegs 0 true), rfl,
            show q.2 = (1 : ℝ) from ?_⟩
          have e5 : ballLoopHeight 1 0 = 5 := by norm_num [ballLoopHeight, quadHeight]
          linarith
      · fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one] at hw ⊢
        · simp only [ballLoopBox] at hw hb
          obtain rfl : s = 1 := by linarith [hs.2]
          exact Or.inl ⟨true, false, (by decide : ((0 : Fin 2), true) ∈ ballLoopLegs 1 false), rfl,
            show q.2 = (0 : ℝ) by linarith⟩
        · rcases eq_or_ne s 1 with rfl | h1
          · refine Or.inl ⟨true, true, (by decide : ((1 : Fin 2), true) ∈ ballLoopLegs 1 true), rfl,
              show q.2 = (1 : ℝ) from ?_⟩
            have e18 : ballLoopHeight 1 1 = 18 := by norm_num [ballLoopHeight, quadHeight]
            simp only [ballLoopBox] at hw
            linarith
          · have hu := (a5 (by linarith)).resolve_right h1
            have hu' := (a6 (by linarith)).resolve_right h1
            have hq1 : (ballLoopBox 1).left + (ballLoopBox 1).width * q.1 ≤ 17 := by
              simp only [ballLoopBox]
              linarith
            exact Or.inr (stageApart_of_orders
              (fun _ => Or.inr ⟨hlt (hq1.trans_lt hu), hlt (hq1.trans_lt hu')⟩)
              fun h => absurd (h40 h) (hq1.trans_lt hu').ne')
    · refine Or.inr (stageApart_of_orders (fun h => absurd (h40 h) hw) fun _ => ?_)
      rcases hw.lt_or_gt with hw | hw
      exacts [Or.inl ⟨hlt hw, hlt hw⟩, Or.inr ⟨hlt hw, hlt hw⟩]

variable (k : Type w) [Field k] [Linear k C]

include hθ in
/-- **A loop with the crossing-free order has the number of `a ≫ e ▷ Y ≫ ε` as its value.** -/
theorem presentedVal_of_isBallLoopOrdered
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C)))) (D : Diagram (ballLoopRow (C := C))
      ballLoopRow) {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ} {κ : Fin 2 → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : D.shape = ⟨ballLoopGraph, ballLoopColouring a e, γ, fun _ _ => (1, 0, 0), κ⟩)
    {Q Z : Fin 2 → ℝ → ℝ} (hκ : ∀ c, IsUprightBox (κ c) (Q c) (Z c))
    (h : IsBallLoopOrdered γ Q Z) :
    D.presentedVal hθ (RibbonDiagramB.isCentred_boundary _)
        (RibbonDiagramB.isCentred_boundary _) =
      TensorCat.endScalar k (a ≫ e ▷ Y ≫ ε_ Y (Yᘁ : C)) • 𝟙 (ballLoopRow (C := C)).evalObj := by
  obtain ⟨t₀, ht₀, harr⟩ := h.arriving
  set t := max t₀ (1 / 2) with htdef
  have ht : t ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_max_right _ _, max_lt ht₀ (by norm_num)⟩
  have hS := loopSlant_isLoopTurn ht
  rw [← presentedVal_ballLoopDrawing a e hθ k hC, ← presentedVal_loopSlant hθ a e ht,
    ← D.ofShape_eq _ hD]
  set D₁ := D.ofShape _ hD
  set S := ballLoopDrawing hS a e
  have hγ : ∀ r, Differentiable ℝ (γ r) := fun r => (D₁.strand_contDiff r).differentiable (by simp)
  have h40 : ∀ {x y : ℝ}, x / 40 = y / 40 → x = y := fun h => (div_left_inj' (by norm_num)).1 h
  have hlt : ∀ {x y : ℝ}, x < y → x / 40 < y / 40 := fun h =>
    (div_lt_div_iff_of_pos_right (by norm_num)).2 h
  have hanti := strictAnti_loopSlant ht.2
  have hS1 : loopSlant t 1 = 14 := hS.finish
  have mono0 : StrictMonoOn (fun s => (γ 0 s).2.2) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) (hγ 0).continuous.snd.snd.continuousOn
      fun s hs => by
        rw [← TangleB.Curve.deriv_snd_snd (hγ 0 s)]
        exact h.rising s (interior_subset hs)
  have hz0 : ∀ s ∈ Icc (0 : ℝ) 1, Z 0 1 ≤ (γ 0 s).2.2 ∧ (γ 0 s).2.2 ≤ Z 1 0 := fun s hs =>
    ⟨h.bottom.1 ▸ mono0.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
      h.top.1 ▸ mono0.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩
  have hmid : Z 0 1 < Z 1 0 := h.bottom.1 ▸ h.top.1 ▸
    mono0 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have mZ := fun c => (hκ c).strictMonoOn.2
  have mQ := fun c => (hκ c).strictMonoOn.1
  have hZe : Z 1 0 < Z 1 1 :=
    mZ 1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  -- beyond `t` the turning ribbon is above the upper rectangle in both
  have habove : ∀ s ∈ Ico (0 : ℝ) 1, loopSlant t s ≤ 17 →
      Z 1 1 < (γ 1 s).2.2 ∧ 18 < ballLoopHeight 1 s := fun s hs hu => by
    have hts : t < s := lt_of_not_ge fun hle => by
      rw [loopSlant_of_le ht.2 hle] at hu
      linarith [hs.2]
    refine ⟨harr s ⟨(le_max_left _ _).trans_lt hts, hs.2⟩, ?_⟩
    simp only [ballLoopHeight, quadHeight]
    nlinarith [ht.1, hs.2]
  refine presentedVal_eq_of_stagewise hθ _ _ D₁ S (fun _ => rfl) S.strand S.plaque rfl
    (fun _ _ => rfl) (fun b hb => (not_isFree_ballLoop b hb).elim) ?_ ?_ _ _ _ _
    (fun c => ⟨hκ c, isUprightBox_ballLoopDrawing hS a e c⟩) ?_ ?_
  · show ∀ r r' : Fin 2, _
    intro r r' s hs s' hs' hne
    have cross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        StageApart (γ 0 s) (S.strand (0 : Fin 2) s) (γ 1 s') (S.strand (1 : Fin 2) s') := by
      intro s hs s' hs'
      refine stageApart_of_orders (fun hz => Or.inl ⟨h.right s hs s' hs' hz, hlt ?_⟩) fun hu => ?_
      · show (14 : ℝ) < loopSlant t s'
        rcases hs'.2.eq_or_lt with rfl | h1
        · linarith [(hz0 s hs).2, h.top.2, (show (γ 0 s).2.2 = (γ 1 1).2.2 from hz)]
        · linarith [hanti h1]
      · obtain rfl : s' = 1 := hanti.injective ((h40 hu).symm.trans hS1.symm)
        refine Or.inl ⟨?_, hlt ?_⟩
        · linarith [(hz0 s hs).2, h.top.2]
        · norm_num [ballLoopHeight, quadHeight]
          linarith [hs.2]
    fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one] at hne ⊢
    · refine stageApart_of_orders (fun hz => absurd (mono0.injOn hs hs' hz) fun e' => hne (by
        rw [e'])) fun _ => ?_
      rcases lt_trichotomy s s' with hss | rfl | hss
      · refine Or.inl ⟨mono0 hs hs' hss, hlt ?_⟩
        simp only [ballLoopHeight, quadHeight]
        linarith
      · exact absurd rfl hne
      · refine Or.inr ⟨mono0 hs' hs hss, hlt ?_⟩
        simp only [ballLoopHeight, quadHeight]
        linarith
    · exact cross s hs s' hs'
    · exact (cross s' hs' s hs).symm
    · refine stageApart_of_orders (fun hz => ?_) fun hu => absurd (hanti.injective (h40 hu))
        fun e' => hne (by rw [e'])
      rcases lt_trichotomy s s' with hss | rfl | hss
      · exact Or.inr ⟨h.order s hs s' hs' hss hz, hlt (hanti hss)⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨h.order s' hs' s hs hss hz.symm, hlt (hanti hss)⟩
  · show ∀ r : Fin 2, _
    intro r s hs
    rw [show deriv (S.strand r) s = _ from deriv_ballLoopDrawing hS a e r s]
    show StageSteep (deriv (γ r) s) _
    fin_cases r
    · have h' := h.rising s hs
      refine ⟨Or.inl h'.ne', Or.inr (mul_pos h' (div_pos ?_ (by norm_num)))⟩
      show 0 < deriv (ballLoopHeight 0) s
      norm_num [ballLoopHeight, deriv_quadHeight]
    · have hu : deriv (loopSlant t) s / 40 < 0 :=
        div_neg_of_neg_of_pos (deriv_loopSlant_neg ht.2 s) (by norm_num)
      refine ⟨?_, Or.inl hu.ne⟩
      rcases eq_or_ne (deriv (γ 1) s).2.2 0 with hd | hd
      exacts [Or.inr (mul_pos_of_neg_of_neg (h.turn s hs hd) hu), Or.inl hd]
  · show ∀ c c' : Fin 2, _
    intro c c' hne q hq q' hq'
    have key : ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
        StageApart (κ 0 q) (S.plaque (0 : Fin 2) q) (κ 1 q') (S.plaque (1 : Fin 2) q') := by
      intro q hq q' hq'
      rw [(hκ 0).eq, (hκ 1).eq, (isUprightBox_ballLoopDrawing hS a e 0).eq,
        (isUprightBox_ballLoopDrawing hS a e 1).eq]
      have hh : Z 0 q.2 < Z 1 q'.2 :=
        ((mZ 0).monotoneOn hq.2 (right_mem_Icc.2 zero_le_one) hq.2.2).trans_lt
          (hmid.trans_le ((mZ 1).monotoneOn (left_mem_Icc.2 zero_le_one) hq'.2 hq'.2.1))
      exact stageApart_of_orders (fun h' => absurd h' hh.ne) fun _ =>
        Or.inl ⟨hh, hlt (show (2 : ℝ) + 3 * q.2 < 14 + 4 * q'.2 by linarith [hq.2.2, hq'.2.1])⟩
    fin_cases c <;> fin_cases c'
    exacts [absurd rfl hne, key q hq q' hq', (key q' hq' q hq).symm, absurd rfl hne]
  · show ∀ r c : Fin 2, _
    intro r c s hs q hq
    rw [(isUprightBox_ballLoopDrawing hS a e c).eq]
    show _ ∨ StageApart (γ r s) _ (κ c q) _
    rw [(hκ c).eq]
    obtain ⟨⟨-, a1⟩, -, a3, a4, -⟩ := ballLoop_bounds hS hs
    simp only [mem_Icc] at a3
    have hq1 := mQ c
    fin_cases c <;> simp only [Fin.mk_zero, Fin.mk_one] at hq1 ⊢
    · -- every ribbon is above the lower rectangle
      have hzq := (mZ 0).monotoneOn hq.2 (right_mem_Icc.2 zero_le_one) hq.2.2
      have hlow : Z 0 1 ≤ (γ r s).2.2 ∧ 5 ≤ ballLoopHeight r s ∧
          (s ≠ 0 → Z 0 1 < (γ r s).2.2 ∧ 5 < ballLoopHeight r s) := by
        fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one]
        · refine ⟨(hz0 s hs).1, by linarith [hs.1], fun h0 => ⟨?_, ?_⟩⟩
          · exact h.bottom.1 ▸ mono0 (left_mem_Icc.2 zero_le_one) hs (hs.1.lt_of_ne' h0)
          · linarith [hs.1.lt_of_ne' h0]
        · refine ⟨?_, a3.1, fun h0 => ⟨h.leaving s ⟨hs.1.lt_of_ne' h0, hs.2⟩,
            lt_of_le_of_ne a3.1 fun e5 => h0 (a4 e5.symm)⟩⟩
          rcases hs.1.eq_or_lt with rfl | h0
          exacts [h.bottom.2.ge, (h.leaving s ⟨h0, hs.2⟩).le]
      have apart : Z 0 q.2 < (γ r s).2.2 → 2 + 3 * q.2 < ballLoopHeight r s →
          StageApart (γ r s) (S.strand r s) (1 / 2, Q 0 q.1, Z 0 q.2)
            (1 / 2, (8 + 20 * q.1) / 40, (2 + 3 * q.2) / 40) := fun h1 h2 =>
        stageApart_of_orders (fun h' => absurd h' h1.ne') fun _ => Or.inr ⟨h1, hlt h2⟩
      obtain ⟨l1, l2, l3⟩ := hlow
      rcases eq_or_ne s 0 with rfl | h0
      · rcases hq.2.2.eq_or_lt with h2 | h2
        · exact Or.inl ⟨false, true,
            (by decide : ∀ r : Fin 2, (r, false) ∈ ballLoopLegs 0 true) r, rfl, h2⟩
        · exact Or.inr (apart ((mZ 0 hq.2 (right_mem_Icc.2 zero_le_one) h2).trans_le l1)
            (by linarith))
      · exact Or.inr (apart (hzq.trans_lt (l3 h0).1) (by linarith [(l3 h0).2, hq.2.2]))
    · have hzq := (mZ 1).monotoneOn (left_mem_Icc.2 zero_le_one) hq.2 hq.2.1
      have hzq' := (mZ 1).monotoneOn hq.2 (right_mem_Icc.2 zero_le_one) hq.2.2
      fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one]
      · -- the left ribbon is below the upper rectangle
        by_cases hleg : s = 1 ∧ q.2 = 0
        · exact Or.inl ⟨true, false, (by decide : ((0 : Fin 2), true) ∈ ballLoopLegs 1 false),
            hleg.1, hleg.2⟩
        have hh : (γ 0 s).2.2 < Z 1 q.2 ∧ ballLoopHeight 0 s < 14 + 4 * q.2 := by
          rcases hs.2.eq_or_lt with rfl | h1
          · have h2 : 0 < q.2 := hq.2.1.lt_of_ne' fun e' => hleg ⟨rfl, e'⟩
            exact ⟨h.top.1 ▸ mZ 1 (left_mem_Icc.2 zero_le_one) hq.2 h2, by linarith⟩
          · have hm : (γ 0 s).2.2 < (γ 0 1).2.2 := mono0 hs (right_mem_Icc.2 zero_le_one) h1
            exact ⟨(h.top.1 ▸ hm).trans_le hzq, by linarith [hq.2.1]⟩
        exact Or.inr (stageApart_of_orders (fun h' => absurd h' hh.1.ne) fun _ =>
          Or.inl ⟨hh.1, hlt hh.2⟩)
      · rcases hs.2.eq_or_lt with rfl | h1
        · rcases hq.2.2.eq_or_lt with h2 | h2
          · exact Or.inl ⟨true, true, (by decide : ((1 : Fin 2), true) ∈ ballLoopLegs 1 true),
              rfl, h2⟩
          have hh : Z 1 q.2 < (γ 1 1).2.2 :=
            h.top.2 ▸ mZ 1 hq.2 (right_mem_Icc.2 zero_le_one) h2
          refine Or.inr (stageApart_of_orders (fun h' => absurd h' hh.ne') fun _ =>
            Or.inr ⟨hh, hlt ?_⟩)
          show 14 + 4 * q.2 < ballLoopHeight 1 1
          norm_num [ballLoopHeight, quadHeight]
          linarith
        · have hs1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, h1⟩
          refine Or.inr (stageApart_of_orders (fun hz => ?_) fun hu => ?_)
          · have hin : (γ 1 s).2.2 ∈ Icc (Z 1 0) (Z 1 1) := hz ▸ ⟨hzq, hzq'⟩
            refine Or.inr ⟨((hq1.monotoneOn hq.1 (right_mem_Icc.2 zero_le_one) hq.1.2)).trans_lt
              (h.beside s hs1 hin), hlt ?_⟩
            show 11 + 6 * q.1 < loopSlant t s
            have : ¬ loopSlant t s ≤ 17 := fun hu => absurd (habove s hs1 hu).1 (not_lt.2 hin.2)
            linarith [hq.1.2]
          · have hu' : loopSlant t s = 11 + 6 * q.1 := h40 hu
            obtain ⟨h2, h3⟩ := habove s hs1 (by linarith [hq.1.2])
            exact Or.inr ⟨hzq'.trans_lt h2, hlt (show (14 : ℝ) + 4 * q.2 < _ by
              linarith [hq.2.2])⟩

end DefectTQFT.FRS

end
