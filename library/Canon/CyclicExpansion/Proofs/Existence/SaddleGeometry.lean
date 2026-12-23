import Canon.CyclicExpansion.Proofs.Existence.SaddleSmoothing
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Two strands against two turns

In the skein module of a surface times the circle two strands, two turns and the same with one
winding along each arc satisfy `A · S + A⁻¹ · T = A⁻¹ · S' + A · T'`: a crossing over the chart
with these smoothings is isotopic to the crossing with the other line on top, pushed once round
the circle, whose smoothings are the wound ones. A link with the crossing is found from one with
the strands by tilting them and taking their smoothing seen from the side.

## Main result

* `Canon.Saddle.exists_saddle_relation`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Saddle

open Skein (bend smoothingWidth modelBox)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {w : ℝ × ℝ → X}

theorem ne_add_intCast {x y : ℝ} (h0 : x ≠ y) (h1 : |x - y| < 1) (k : ℤ) : x ≠ y + k :=
  fun e => h0 (eq_of_eq_add_intCast e h1)

theorem avoids_graphArc (hw : Injective w) {R : ℝ} {f g θ θ' a a' c c' : ℝ → ℝ}
    (h : ∀ u, f u = g u → ∀ k : ℤ, θ u ≠ θ' u + k) :
    Avoids R (graphArc w f θ a c) (graphArc w g θ' a' c') :=
  avoids_chartBand hw fun s _ t _ e k => by
    obtain ⟨h1, rfl⟩ := Prod.mk.inj e
    exact h s h1 k

theorem ends_values {u : ℝ} (hu : 7 / 4 ≤ |u|) :
    middle u = 0 ∧ sideStep (3 / 10) (2 / 5) u = 1 ∧ scaleWeight u = 1 ∧ bump u = 0 ∧
      windowStep u = 0 ∧ (turnAbscissa u = signStep (3 / 10) (2 / 5) u / 2) ∧
      turnWidth u = 1 / 2 := by
  have hs : sideStep (3 / 10) (2 / 5) u = 1 :=
    sideStep_eq_one (by norm_num) (by norm_num) (by linarith)
  have hm : middle u = 0 := by rw [middle, hs, sub_self]
  refine ⟨hm, hs, by rw [scaleWeight, hm, hs]; norm_num, bump_eq_zero (by linarith),
    windowStep_eq_zero (by linarith), ?_, ?_⟩
  · rcases le_abs.1 hu with h | h
    · rw [turnAbscissa_of_ge (by linarith),
        (signStep_of_pos (by norm_num) (by norm_num) (by linarith : 0 < u)).1, hs]
    · have h' := turnAbscissa_of_ge (show 2 / 5 ≤ -u by linarith)
      have e := (signStep_of_pos (show (0 : ℝ) ≤ 3 / 10 by norm_num)
        (show (3 / 10 : ℝ) < 2 / 5 by norm_num) (by linarith : 0 < -u)).2
      rw [neg_neg] at e
      rw [turnAbscissa_neg] at h'
      rw [e, hs]
      linarith
  · rw [turnWidth_of_ge (by linarith)]
    rcases le_abs.1 hu with h | h
    · rw [turnAbscissa_of_ge (by linarith)]; norm_num
    · have h' := turnAbscissa_of_ge (show 2 / 5 ≤ -u by linarith)
      rw [turnAbscissa_neg] at h'
      rw [show turnAbscissa u = -(1 / 2) by linarith]; norm_num

theorem pairedAbscissa_neg_of_pos {u : ℝ} (hu : 0 < u) : pairedAbscissa 1 u < 0 := by
  rw [pairedAbscissa, one_mul, neg_lt_zero,
    (signStep_of_pos (by norm_num) (by norm_num) hu).1]
  obtain ⟨h0, h1⟩ := sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 2 / 5) u
  have hW := Skein.smoothingWidth_pos (8 * u)
  rw [middle]
  rcases eq_or_lt_of_le h0 with e | e
  · rw [← e]; simp only [sub_zero, one_mul, zero_div, add_zero]; positivity
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by linarith)

theorem pairedAbscissa_odd (σ u : ℝ) : pairedAbscissa σ (-u) = -pairedAbscissa σ u := by
  rw [pairedAbscissa, pairedAbscissa, middle, middle, sideStep_neg, signStep_neg,
    show smoothingWidth (8 * -u) = smoothingWidth (8 * u) by
      rw [smoothingWidth, smoothingWidth, mul_neg, neg_sq]]
  ring

theorem pairedAbscissa_mul_neg {u : ℝ} (hu : u ≠ 0) :
    pairedAbscissa 1 u * turnAbscissa u < 0 := by
  rcases lt_or_gt_of_ne hu with h | h
  · have h1 := pairedAbscissa_neg_of_pos (neg_pos.2 h)
    have h2 := turnAbscissa_pos (neg_pos.2 h)
    rw [pairedAbscissa_odd] at h1
    rw [turnAbscissa_neg] at h2
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · exact mul_neg_of_neg_of_pos (pairedAbscissa_neg_of_pos h) (turnAbscissa_pos h)

theorem pairedAbscissa_sign (σ u : ℝ) : pairedAbscissa σ u = σ * pairedAbscissa 1 u := by
  rw [pairedAbscissa, pairedAbscissa]; ring

theorem windStep_one_eq {u : ℝ} (hu : 0 ≤ u) : windStep 1 u = windowStep u := by
  rw [windStep, windowStep, one_mul, sideStep_of_nonneg (by norm_num) (by norm_num) hu]

theorem windStep_one_of_le {u : ℝ} (hu : u ≤ 21 / 50) : windStep 1 u = 1 := by
  rw [windStep, one_mul, ramp_eq_zero (by norm_num) hu, sub_zero]

theorem windStep_neg_one (u : ℝ) : windStep (-1) u = windStep 1 (-u) := by
  rw [windStep, windStep, neg_one_mul, one_mul]

theorem windowStep_neg (u : ℝ) : windowStep (-u) = windowStep u := by
  rw [windowStep, windowStep, sideStep_neg]

theorem le_modelHeight {u : ℝ} (hu : 1 / 16 ≤ |u|) : |u| ≤ modelHeight u := by
  rw [modelHeight_of_ge hu]
  linarith [(sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 9 / 10) u).1]

theorem bump_modelHeight {u : ℝ} (hu : 1 / 16 ≤ |u|) :
    bump (modelHeight u) = 0 ∧ bump (-modelHeight u) = 0 := by
  have h := hu.trans (le_modelHeight hu)
  refine ⟨bump_eq_zero (h.trans (le_abs_self _)), bump_eq_zero ?_⟩
  rw [abs_neg]; exact h.trans (le_abs_self _)

theorem windowStep_modelHeight {u : ℝ} (hu : 1 / 16 ≤ u) :
    windowStep (modelHeight u) = windowStep u := by
  rcases modelHeight_eq_or hu with e | ⟨h, h'⟩
  · rw [e]
  · rw [windowStep_eq_zero (by linarith [le_abs_self (modelHeight u)]),
      windowStep_eq_zero (by linarith [le_abs_self u])]

theorem abs_bump_zero_lt : bump 0 < smoothingWidth (8 * 0) / 16 ∧
    smoothingWidth (8 * (0 : ℝ)) ≤ 1 / 2 := by
  have hW := Skein.smoothingWidth_pos (8 * (0 : ℝ))
  have h2 := Skein.sq_smoothingWidth (8 * (0 : ℝ))
  have hb := Skein.bend_pos (show (8 * (0 : ℝ)) ^ 2 < 1 / 4 by norm_num)
  have hb' := Skein.bend_le ((8 * (0 : ℝ)) ^ 2)
  simp only [bump, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hW h2 hb hb' ⊢
  refine ⟨?_, by nlinarith⟩
  by_contra h
  nlinarith [mul_self_le_mul_self hW.le (show smoothingWidth 0 ≤ bend 0 by linarith)]

variable [IsManifold (𝓡 2) ∞ X]

/-- A family of first arcs that avoid the second gives a link with the last arc, isotopic to one
with the first. -/
theorem HoldsPair.exists_isIsotopic [T2Space X] {R : ℝ}
    {C : Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))}
    {Q : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    {F : ℝ × ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (h : HoldsPair w C R (fun σ => F (0, σ)) Q L)
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡 1)).tangent ∞ F)
    (harc : ∀ s, IsSlabArc w R fun σ => F (s, σ))
    (havoid : ∀ s, Avoids R (fun σ => F (s, σ)) Q)
    (hend : ∀ s σ, R - 1 / 4 ≤ |σ| → F (s, σ) = F (0, σ)) :
    ∃ L', HoldsPair w C R (fun σ => F (1, σ)) Q L' ∧ L.IsIsotopic L' := by
  obtain ⟨L', h'⟩ := h.exists_exchange (harc 0) (harc 1) (havoid 0) (havoid 1) (hend 1)
  exact ⟨L', h', h.isIsotopic_of_family h' hF harc havoid hend⟩

section

variable [T2Space X] (hwo : IsOpenEmbedding w) (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
  (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p))
  {C : Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))}
  {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} {θ η : ℝ → ℝ}
include hwo hws hwi

omit [T2Space X] in
theorem isSlabArc_lineArc (hθ : ContDiff ℝ ∞ θ) {ε : ℝ} (hε : |ε| = 1) :
    IsSlabArc w 2 (lineArc w θ ε) :=
  isSlabArc_graphArc hwo hws hwi (contDiff_const.mul contDiff_turnAbscissa) hθ contDiff_const
    contDiff_scaleWeight (fun u => .inr (scaleWeight_pos u).ne') fun u => by
      rw [abs_mul, hε, one_mul]; linarith [abs_turnAbscissa_le u]

/-- The angle along one line may be moved linearly while it stays off the other at the
crossing. -/
theorem exists_isIsotopic_lineArc {θ' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    {ε : ℝ} (hε : |ε| = 1) (hend : ∀ u, 7 / 4 ≤ |u| → θ' u = θ u)
    (hmid : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * θ 0 + t * θ' 0 ≠ η 0 ∧
      |(1 - t) * θ 0 + t * θ' 0 - η 0| < 1)
    (h : HoldsPair w C 2 (lineArc w θ ε) (lineArc w η (-ε)) L) :
    ∃ L', HoldsPair w C 2 (lineArc w θ' ε) (lineArc w η (-ε)) L' ∧ L.IsIsotopic L' := by
  have hε0 : ε ≠ 0 := fun e => by norm_num [e] at hε
  let F : ℝ × ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) := fun p =>
    chartPoint w (ε * turnAbscissa p.2, p.2)
      ((1 - smoothTransition p.1) * θ p.2 + smoothTransition p.1 * θ' p.2) (0, 0)
      (scaleWeight p.2)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hF : ∀ s, (fun u => F (s, u)) = lineArc w
      (fun u => (1 - smoothTransition s) * θ u + smoothTransition s * θ' u) ε := fun s => rfl
  have h0 : (fun u => F (0, u)) = lineArc w θ ε := by
    rw [hF]; simp [smoothTransition.zero]
  have h1 : (fun u => F (1, u)) = lineArc w θ' ε := by
    rw [hF]; simp [smoothTransition.one]
  rw [← h0] at h
  rw [← h1]
  refine h.exists_isIsotopic (contMDiff_chartPoint hws
    ((contDiff_const.mul (contDiff_turnAbscissa.comp contDiff_snd)).prodMk contDiff_snd)
    (((contDiff_const.sub hσ).mul (hθ.comp contDiff_snd)).add (hσ.mul (hθ'.comp contDiff_snd)))
    contDiff_const (contDiff_scaleWeight.comp contDiff_snd)) (fun s => ?_) (fun s => ?_)
    fun s u hu => ?_
  · rw [hF]
    exact isSlabArc_lineArc hwo hws hwi ((contDiff_const.mul hθ).add (contDiff_const.mul hθ')) hε
  · rw [hF]
    refine avoids_graphArc hwo.injective fun u e k => ?_
    obtain rfl : u = 0 := turnAbscissa_eq_zero_iff.1
      ((mul_eq_zero.1 (show ε * turnAbscissa u = 0 by linarith)).resolve_left hε0)
    obtain ⟨hne, hlt⟩ := hmid _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
    exact ne_add_intCast hne hlt k
  · change chartPoint w _ _ _ _ = chartPoint w _ _ _ _
    dsimp only
    rw [hend u (by linarith)]
    congr 1
    ring

/-- A graph of the smoothing may be straightened. -/
theorem exists_isIsotopic_strandArc {g c η' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {ε : ℝ}
    (hε : |ε| = 1) (hg : ∀ u, ε * g u < 0)
    (h : HoldsPair w C 2 (graphArc w (fun u => ε * turnWidth u) θ (fun _ => 0) scaleWeight)
      (graphArc w g η' (fun _ => 0) c) L) :
    ∃ L', HoldsPair w C 2 (strandArc w θ ε) (graphArc w g η' (fun _ => 0) c) L' ∧
      L.IsIsotopic L' := by
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self ε, hε, one_mul]
  let F : ℝ × ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) := fun p =>
    chartPoint w ((1 - smoothTransition p.1) * (ε * turnWidth p.2) + smoothTransition p.1 * (ε / 2),
      p.2) (θ p.2) (0, 0) ((1 - smoothTransition p.1) * scaleWeight p.2 + smoothTransition p.1)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hF : ∀ s, (fun u => F (s, u)) = graphArc w
      (fun u => (1 - smoothTransition s) * (ε * turnWidth u) + smoothTransition s * (ε / 2)) θ
      (fun _ => 0) (fun u => (1 - smoothTransition s) * scaleWeight u + smoothTransition s) :=
    fun s => rfl
  have h0 : (fun u => F (0, u)) =
      graphArc w (fun u => ε * turnWidth u) θ (fun _ => 0) scaleWeight := by
    rw [hF]; simp [smoothTransition.zero]
  have h1 : (fun u => F (1, u)) = strandArc w θ ε := by
    rw [hF]; simp [smoothTransition.one]
  rw [← h0] at h
  rw [← h1]
  refine h.exists_isIsotopic (contMDiff_chartPoint hws
    ((((contDiff_const.sub hσ).mul (contDiff_const.mul (contDiff_turnWidth.comp contDiff_snd))).add
      (hσ.mul contDiff_const)).prodMk contDiff_snd) (hθ.comp contDiff_snd) contDiff_const
    (((contDiff_const.sub hσ).mul (contDiff_scaleWeight.comp contDiff_snd)).add hσ))
    (fun s => ?_) (fun s => ?_) fun s u hu => ?_
  · rw [hF]
    refine isSlabArc_graphArc hwo hws hwi
      ((contDiff_const.mul (contDiff_const.mul contDiff_turnWidth)).add contDiff_const) hθ
      contDiff_const ((contDiff_const.mul contDiff_scaleWeight).add contDiff_const)
      (fun u => .inr ?_) fun u => ?_
    · rcases eq_or_lt_of_le (smoothTransition.nonneg s) with e | e
      · rw [← e, sub_zero, one_mul, add_zero]; exact (scaleWeight_pos u).ne'
      · nlinarith [scaleWeight_pos u, smoothTransition.le_one s]
    · have hW : turnWidth u < 4 / 5 := by
        rw [turnWidth, sqrt_lt' (by norm_num)]
        nlinarith [turnAbscissa_sq_le u, Skein.bend_le ((8 * u) ^ 2)]
      rw [show (1 - smoothTransition s) * (ε * turnWidth u) + smoothTransition s * (ε / 2) =
        ε * ((1 - smoothTransition s) * turnWidth u + smoothTransition s / 2) by ring, abs_mul, hε,
        one_mul, abs_lt]
      constructor <;> nlinarith [smoothTransition.nonneg s, smoothTransition.le_one s,
        turnWidth_pos u]
  · rw [hF]
    refine avoids_graphArc hwo.injective fun u e => absurd (hg u) (not_lt.2 ?_)
    rw [← e, show ε * ((1 - smoothTransition s) * (ε * turnWidth u) +
      smoothTransition s * (ε / 2)) = ε * ε * ((1 - smoothTransition s) * turnWidth u +
        smoothTransition s / 2) by ring, hεε, one_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 (smoothTransition.le_one s)) (turnWidth_pos u).le)
      (div_nonneg (smoothTransition.nonneg s) two_pos.le)
  · obtain ⟨-, -, hc, -, -, -, hW⟩ := ends_values (u := u) (by linarith)
    change chartPoint w _ _ _ _ = chartPoint w _ _ _ _
    dsimp only
    rw [hc, hW]
    congr 1
    · exact Prod.ext (by ring) rfl
    · ring

/-- A model turn may be moved to the turn. -/
theorem exists_isIsotopic_turnArc {Y c η' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hY : ∀ u, 0 < Y u)
    {ε : ℝ} (hε : |ε| = 1)
    (h : HoldsPair w C (31 / 20) (turnArc w modelHeight θ scaleWeight ε)
      (turnArc w Y η' c (-ε)) L) :
    ∃ L', HoldsPair w C (31 / 20) (turnArc w turnHeight θ (fun _ => 1) ε)
      (turnArc w Y η' c (-ε)) L' ∧ L.IsIsotopic L' := by
  have hε0 : ε ≠ 0 := fun e => by norm_num [e] at hε
  let F : ℝ × ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) := fun p =>
    chartPoint w (turnAbscissa p.2, ε * blendHeight p.1 p.2) (θ p.2) 0
      ((1 - smoothTransition p.1) * scaleWeight p.2 + smoothTransition p.1)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => blendHeight p.1 p.2 :=
    ((contDiff_const.sub hσ).mul (contDiff_modelHeight.comp contDiff_snd)).add
      (hσ.mul (contDiff_turnHeight.comp contDiff_snd))
  have hF : ∀ s, (fun u => F (s, u)) = turnArc w (blendHeight s) θ
      (fun u => (1 - smoothTransition s) * scaleWeight u + smoothTransition s) ε := fun s => rfl
  have h0 : (fun u => F (0, u)) = turnArc w modelHeight θ scaleWeight ε := by
    rw [hF, blendHeight_zero]; simp [smoothTransition.zero]
  have h1 : (fun u => F (1, u)) = turnArc w turnHeight θ (fun _ => 1) ε := by
    rw [hF, blendHeight_one]; simp [smoothTransition.one]
  rw [← h0] at h
  rw [← h1]
  refine h.exists_isIsotopic (contMDiff_chartPoint hws
    ((contDiff_turnAbscissa.comp contDiff_snd).prodMk (contDiff_const.mul hb))
    (hθ.comp contDiff_snd) contDiff_const
    (((contDiff_const.sub hσ).mul (contDiff_scaleWeight.comp contDiff_snd)).add hσ))
    (fun s => ?_) (fun s => ?_) fun s u hu => ?_
  · rw [hF]
    refine isSlabArc_turnArc hwo hws hwi s hθ
      ((contDiff_const.mul contDiff_scaleWeight).add contDiff_const) (fun u => ?_) hε
    rcases eq_or_lt_of_le (smoothTransition.nonneg s) with e | e
    · rw [← e, sub_zero, one_mul, add_zero]; exact (scaleWeight_pos u).ne'
    · nlinarith [scaleWeight_pos u, smoothTransition.le_one s]
  · rw [hF]
    refine avoids_chartBand hwo.injective fun p _ q _ e k => ?_
    have h2 := congrArg Prod.snd e
    simp only at h2
    have : ε * (blendHeight s p + Y q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hε0
    · linarith [blendHeight_pos s p, hY q]
  · have hu' : 9 / 10 ≤ |u| := by linarith
    have hc : scaleWeight u = 1 := by
      rw [scaleWeight, middle, sideStep_eq_one (by norm_num) (by norm_num) (by linarith)]
      norm_num
    change chartPoint w _ _ _ _ = chartPoint w _ _ _ _
    dsimp only
    rw [blendHeight_of_ge hu', blendHeight_of_ge hu', hc]
    congr 1
    ring

omit [T2Space X] in
theorem isSlabArc_strandArc (hθ : ContDiff ℝ ∞ θ) {ε : ℝ} (hε : |ε| = 1) :
    IsSlabArc w 2 (strandArc w θ ε) :=
  isSlabArc_graphArc hwo hws hwi contDiff_const hθ contDiff_const contDiff_const
    (fun _ => .inr one_ne_zero) fun u => by rw [abs_div, hε]; norm_num

/-- Both graphs are straightened. -/
theorem exists_isIsotopic_strands (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η)
    (h : HoldsPair w C 2 (graphArc w turnWidth θ (fun _ => 0) scaleWeight)
      (graphArc w (fun u => -turnWidth u) η (fun _ => 0) scaleWeight) L) :
    ∃ L', HoldsPair w C 2 (strandArc w θ 1) (strandArc w η (-1)) L' ∧ L.IsIsotopic L' := by
  obtain ⟨L₁, h₁, i₁⟩ := exists_isIsotopic_strandArc hwo hws hwi (θ := θ) hθ (ε := 1) (by simp)
    (g := fun u => -turnWidth u) (fun u => by linarith [turnWidth_pos u]) (L := L)
    (by simpa using h)
  obtain ⟨L₂, h₂, i₂⟩ := exists_isIsotopic_strandArc hwo hws hwi (θ := η) hη (ε := -1) (by simp)
    (g := fun _ => 1 / 2) (c := fun _ => 1) (η' := θ) (C := C) (fun u => by norm_num) (L := L₁)
    (by simpa only [neg_one_mul] using h₁.comm)
  exact ⟨L₂, h₂.comm, i₁.trans _ _ _ i₂⟩

/-- Both model turns are moved to the turns. -/
theorem exists_isIsotopic_turns (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η)
    (h : HoldsPair w C (31 / 20) (turnArc w modelHeight θ scaleWeight 1)
      (turnArc w modelHeight η scaleWeight (-1)) L) :
    ∃ L', HoldsPair w C (31 / 20) (turnArc w turnHeight θ (fun _ => 1) 1)
      (turnArc w turnHeight η (fun _ => 1) (-1)) L' ∧ L.IsIsotopic L' := by
  obtain ⟨L₁, h₁, i₁⟩ := exists_isIsotopic_turnArc hwo hws hwi (θ := θ) hθ modelHeight_pos
    (ε := 1) (by simp) (L := L) h
  obtain ⟨L₂, h₂, i₂⟩ := exists_isIsotopic_turnArc hwo hws hwi (θ := η) hη turnHeight_pos
    (Y := turnHeight) (c := fun _ => 1) (η' := θ) (ε := -1) (by simp) (L := L₁)
    (by simpa using h₁.comm)
  exact ⟨L₂, by simpa using h₂.comm, i₁.trans _ _ _ i₂⟩

/-- A link with the strands gives one with the two lines of the crossing. -/
theorem exists_holdsPair_crossing
    (h : HoldsPair w C 2 (strandArc w (fun _ => 0) 1) (strandArc w (fun _ => 0) (-1)) L) :
    ∃ L', HoldsPair w C 2 (lineArc w bump 1) (lineArc w (fun _ => 0) (-1)) L' := by
  obtain ⟨hl, hr, hp⟩ := contDiff_tilt
  have harcL : IsSlabArc w 2 (tiltedLeft w) := isSlabArc_graphArc hwo hws hwi hl (hp 1).2.1
    contDiff_tiltVector (contDiff_sideStep _ _) (fun _ => tiltVector_ne) fun u => (abs_tilt_lt u).1
  have harcR : IsSlabArc w 2 (tiltedRight w) := isSlabArc_graphArc hwo hws hwi hr (hp (-1)).2.1
    contDiff_tiltVector (contDiff_sideStep _ _) (fun _ => tiltVector_ne)
      fun u => (abs_tilt_lt u).2.1
  have harcP : ∀ σ : ℝ, |σ| = 1 → IsSlabArc w 2 (pairedArc w σ) := fun σ hσ =>
    isSlabArc_graphArc hwo hws hwi (hp σ).1 (hp σ).2.2 contDiff_tiltVector (contDiff_sideStep _ _)
      (fun _ => tiltVector_ne) fun u => (abs_tilt_lt u).2.2 σ hσ
  -- the strands are tilted
  obtain ⟨L₁, h₁⟩ := h.exists_exchange (P' := tiltedRight w)
    (isSlabArc_strandArc hwo hws hwi contDiff_const (by simp)) harcR
    (avoids_graphArc hwo.injective fun u e => absurd e (by norm_num))
    (avoids_graphArc hwo.injective fun u e => absurd e (by
      have := tiltRight_nonneg u; intro e; linarith)) fun u hu => by
    obtain ⟨hm, hs, -⟩ := ends_values (u := u) (by linarith)
    exact chartBand_congr hws (by simp [tiltRight, hm, hs]) ⟨0, by simp [tiltAngle, hm]⟩
      (by simp [hm]) (by simp [hs])
  obtain ⟨L₂, h₂⟩ := h₁.comm.exists_exchange (P' := tiltedLeft w)
    (isSlabArc_strandArc hwo hws hwi contDiff_const (by simp)) harcL
    (avoids_graphArc hwo.injective fun u e => absurd e (by
      have := tiltRight_nonneg u; intro e; linarith))
    (avoids_graphArc hwo.injective fun u e => absurd e (by
      have := tiltRight_nonneg u; have := tiltLeft_neg_of u; intro e; linarith)) fun u hu => by
    obtain ⟨hm, hs, -⟩ := ends_values (u := u) (by linarith)
    exact chartBand_congr hws (by simp [tiltLeft, hm, hs]; ring) ⟨0, by simp [tiltAngle, hm]⟩
      (by simp [hm]) (by simp [hs])
  -- their smoothing
  obtain ⟨L₃, h₃⟩ := exists_holdsPair_paired hws hwo hwi h₂
  obtain ⟨hbW, hW⟩ := abs_bump_zero_lt
  have hb0 := bump_zero
  have hm0 : middle 0 = 1 := middle_eq_one (by norm_num)
  have hpp : Avoids 2 (pairedArc w (-1)) (pairedArc w 1) := by
    refine avoids_graphArc hwo.injective fun u e k => ?_
    obtain rfl : u = 0 := by
      by_contra hu
      rw [pairedAbscissa_sign (-1)] at e
      have h0 := pairedAbscissa_mul_neg hu
      rw [show pairedAbscissa 1 u = 0 by linarith, zero_mul] at h0
      exact lt_irrefl 0 h0
    simp only [pairedAngle, hm0]
    exact ne_add_intCast (by intro e; linarith) (by rw [abs_lt]; constructor <;> linarith) k
  have hPp : Avoids 2 (lineArc w bump 1) (pairedArc w 1) := by
    refine avoids_graphArc hwo.injective fun u e k => ?_
    obtain rfl : u = 0 := by
      by_contra hu
      have := pairedAbscissa_mul_neg hu
      rw [← e, one_mul] at this
      nlinarith
    simp only [pairedAngle, hm0, one_mul]
    exact ne_add_intCast (by intro e; linarith) (by rw [abs_lt]; constructor <;> linarith) k
  obtain ⟨L₄, h₄⟩ := h₃.comm.exists_exchange (P' := lineArc w bump 1) (harcP (-1) (by simp))
    (isSlabArc_lineArc hwo hws hwi contDiff_bump (by simp)) hpp hPp fun u hu => by
    obtain ⟨hm, hs, hc, hb, -, hX, -⟩ := ends_values (u := u) (by linarith)
    exact chartBand_congr hws (by simp [pairedAbscissa, hm, hX])
      ⟨0, by simp [pairedAngle, hm, hb]⟩ (by simp [hm]) (by simp [hs, hc])
  obtain ⟨L₅, h₅⟩ := h₄.comm.exists_exchange (P' := lineArc w (fun _ => 0) (-1))
    (harcP 1 (by simp)) (isSlabArc_lineArc hwo hws hwi contDiff_const (by simp)) hPp.symm
    (avoids_graphArc hwo.injective fun u e k => by
      obtain rfl : u = 0 := turnAbscissa_eq_zero_iff.1 (by linarith)
      exact ne_add_intCast (x := 0) hb0.ne (by
        rw [abs_lt]; constructor <;> linarith [(bump_mem 0).2]) k) fun u hu => by
    obtain ⟨hm, hs, hc, -, -, hX, -⟩ := ends_values (u := u) (by linarith)
    exact chartBand_congr hws (by simp [pairedAbscissa, hm, hX]) ⟨0, by simp [pairedAngle, hm]⟩
      (by simp [hm]) (by simp [hs, hc])
  exact ⟨L₅, h₅.comm⟩

/-- The line on top is pushed once round the circle, below the other line. -/
theorem exists_isIsotopic_wound
    (h : HoldsPair w C 2 (lineArc w bump 1) (lineArc w (fun _ => 0) (-1)) L) :
    ∃ L', HoldsPair w C 2 (lineArc w windowStep 1) (lineArc w bump (-1)) L' ∧
      L.IsIsotopic L' := by
  have hb0 := bump_zero
  have hb1 := (bump_mem 0).2
  have hw0 : windowStep 0 = 1 := windowStep_eq_one (by norm_num)
  obtain ⟨L₁, h₁, i₁⟩ := exists_isIsotopic_lineArc hwo hws hwi
    (θ' := fun u => windowStep u - bump u) contDiff_bump (contDiff_windowStep.sub contDiff_bump)
    (ε := 1) (by simp)
    (fun u hu => by
      obtain ⟨-, -, -, hb, hw, -⟩ := ends_values hu
      simp [hb, hw])
    (fun t ht => by
      obtain ⟨ht0, ht1⟩ := ht
      simp only [hw0]
      refine ⟨ne_of_gt (by nlinarith), ?_⟩
      rw [abs_lt]; constructor <;> nlinarith) h
  obtain ⟨L₂, h₂, i₂⟩ := exists_isIsotopic_lineArc hwo hws hwi (θ := fun _ => 0) (θ' := bump)
    (η := fun u => windowStep u - bump u) contDiff_const contDiff_bump (ε := -1) (by simp)
    (fun u hu => (ends_values hu).2.2.2.1)
    (fun t ht => by
      obtain ⟨ht0, ht1⟩ := ht
      simp only [hw0]
      refine ⟨ne_of_lt (by nlinarith), ?_⟩
      rw [abs_lt]; constructor <;> nlinarith) (L := L₁) (by simpa using h₁.comm)
  obtain ⟨L₃, h₃, i₃⟩ := exists_isIsotopic_lineArc hwo hws hwi
    (θ := fun u => windowStep u - bump u) (θ' := windowStep) (η := bump)
    (contDiff_windowStep.sub contDiff_bump) contDiff_windowStep (ε := 1) (by simp)
    (fun u hu => by simp [(ends_values hu).2.2.2.1])
    (fun t ht => by
      obtain ⟨ht0, ht1⟩ := ht
      simp only [hw0]
      refine ⟨ne_of_gt (by nlinarith), ?_⟩
      rw [abs_lt]; constructor <;> nlinarith) (L := L₂) (by simpa using h₂.comm)
  exact ⟨L₃, h₃, (i₁.trans _ _ _ i₂).trans _ _ _ i₃⟩

end

/-- The turned window holds what the window holds with the turned model. -/
theorem agreesWith_of_comp_quarterTurn {φ : EuclideanSpace ℝ (Fin 3) → X × Circle}
    (hφ : ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ φ)
    {K : Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (h : Skein.AgreesWith (φ ∘ Skein.quarterTurn) K S L) :
    Skein.AgreesWith φ K (Skein.quarterTurn '' S) L := by
  have hbox : Skein.quarterTurn ⁻¹' modelBox = modelBox :=
    Set.ext fun p => Skein.quarterTurn_mem_modelBox
  refine ⟨?_, h.2.trans ?_⟩
  · have e : (φ ∘ Skein.quarterTurn) '' modelBox = φ '' modelBox := by
      conv_lhs => rw [image_comp, ← hbox, image_preimage_eq _ Skein.quarterTurn.surjective]
    exact e ▸ h.1
  · rw [Skein.localPiece_comp hφ Skein.quarterTurn Skein.quarterTurn_vertical hbox]

variable [T2Space X] {o : ManifoldOrientation (𝓡 2) X}
  {C : Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))}

/-- Two flat strands, the two turns and their wound forms in the skein module of the product with
the circle. -/
theorem exists_saddle_relation (A : ℂˣ) (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o w)
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (h : HoldsPair w C 2 (strandArc w (fun _ => 0) 1) (strandArc w (fun _ => 0) (-1)) L) :
    ∃ LT LS' LT' : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle),
      HoldsPair w C (31 / 20) (turnArc w turnHeight (fun _ => 0) (fun _ => 1) 1)
        (turnArc w turnHeight (fun _ => 0) (fun _ => 1) (-1)) LT ∧
      HoldsPair w C 2 (strandArc w (windStep 1) 1) (strandArc w (windStep (-1)) (-1)) LS' ∧
      HoldsPair w C (31 / 20) (turnArc w turnHeight (windStep 1) (fun _ => 1) 1)
        (turnArc w turnHeight (windStep (-1)) (fun _ => 1) (-1)) LT' ∧
      (A : ℂ) • SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A L +
          ((A⁻¹ : ℂˣ) : ℂ) • SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A LT =
        ((A⁻¹ : ℂˣ) : ℂ) • SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A LS' +
          (A : ℂ) • SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A LT' := by
  have hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p) := fun p => hwp.injective_mfderiv p
  have hpos := isPositiveEmbedding_crossWindow hwo.injective hws hwp
  have hsub := crossWindow_subset_slab (w := w) hwo.injective
  -- the crossing and its smoothings
  obtain ⟨L₀, h₀⟩ := exists_holdsPair_crossing hwo hws hwi h
  have hbend : ∀ x : ℝ, |bend (x ^ 2)| ≤ 1 / 16 := fun x => by
    rw [abs_of_nonneg (Skein.bend_nonneg _)]; exact Skein.bend_le _
  have hzero : ∀ x : ℝ, |(0 : ℝ → ℝ) x| ≤ 1 / 16 := fun x => by simp
  have hM : IsModelPair (crossWindow w) Skein.crossingModel 2 (lineArc w bump 1)
      (lineArc w (fun _ => 0) (-1)) :=
    isModelPair_lines hwo.injective hws hbend hzero (fun u _ => ⟨0, by simp [bump]⟩)
      fun u _ => ⟨0, by simp⟩
  have hagree := hM.agreesWith h₀ hsub
  obtain ⟨LA, LB, hA, hB⟩ := Skein.exists_kauffmanTriple hpos hagree
  have hrel := SkeinModule.mk_kauffmanTriple (R := ℂ) (A := A) ⟨_, _, hpos, hagree, hA, hB⟩
  have hint : ∀ (u : ℝ), |u| ≤ 3 / 10 → ∃ m : ℤ, (0 : ℝ) = m := fun u _ => ⟨0, by simp⟩
  have hnb : NearInt bump := fun u _ => ⟨0, by
    obtain ⟨a, b⟩ := bump_mem u
    rw [Int.cast_zero, sub_zero, abs_of_nonneg a]; linarith⟩
  have hA' := holdsPair_graphs hws hwo.injective (η := fun _ => 0) (η' := fun _ => 0) hnb
    (fun u _ => ⟨0, by norm_num⟩) hint hint
    (fun u hu => ⟨⟨0, by simp [bump_eq_zero (hu.trans (le_abs_self u))]⟩, 0, by simp⟩)
    (fun u hu => ⟨⟨0, by simp⟩,
      0, by simp [bump_eq_zero (show 1 / 16 ≤ |u| by linarith [neg_le_abs u])]⟩) h₀ hA
  have hB' := holdsPair_turns hws hwo.injective (η := fun _ => 0) (η' := fun _ => 0) hnb
    (fun u _ => ⟨0, by norm_num⟩) hint hint
    (fun u hu => ⟨⟨0, by simp [(bump_modelHeight (hu.trans (le_abs_self u))).1]⟩, 0, by simp⟩)
    (fun u hu => ⟨⟨0, by simp⟩,
      0, by simp [(bump_modelHeight (show 1 / 16 ≤ |u| by linarith [neg_le_abs u])).2]⟩) h₀ hB
  obtain ⟨LS, hS, iS⟩ := exists_isIsotopic_strands hwo hws hwi contDiff_const contDiff_const hA'
  obtain ⟨LT, hT, iT⟩ := exists_isIsotopic_turns hwo hws hwi contDiff_const contDiff_const hB'
  -- the crossing with the other line on top
  obtain ⟨L₁, h₁, i₁⟩ := exists_isIsotopic_wound hwo hws hwi h₀
  have hwin : ∀ u : ℝ, |u| ≤ 3 / 10 → windowStep u = 1 := fun u hu =>
    windowStep_eq_one (hu.trans (by norm_num))
  have hM' : IsModelPair (crossWindow w) (axesModel 0 fun x => bend (x ^ 2)) 2
      (lineArc w windowStep 1) (lineArc w bump (-1)) :=
    isModelPair_lines hwo.injective hws hzero hbend (fun u hu => ⟨1, by simp [hwin u hu]⟩)
      fun u _ => ⟨0, by simp [bump]⟩
  have hagree' := hM'.agreesWith h₁ hsub
  rw [← quarterTurn_crossingModel] at hagree'
  have hturned := hagree'.comp_quarterTurn hpos.2.1
  obtain ⟨LA', LB', hA₁, hB₁⟩ := Skein.exists_kauffmanTriple hpos.comp_quarterTurn hturned
  have hrel' := SkeinModule.mk_kauffmanTriple (R := ℂ) (A := A)
    ⟨_, _, hpos.comp_quarterTurn, hturned, hA₁, hB₁⟩
  have hA₂ := agreesWith_of_comp_quarterTurn hpos.2.1 hA₁
  have hB₂ := agreesWith_of_comp_quarterTurn hpos.2.1 hB₁
  rw [Skein.quarterTurn_image_smoothingModelA] at hA₂
  rw [Skein.quarterTurn_image_smoothingModelB] at hB₂
  have hwind : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ u : ℝ, |u| ≤ 3 / 10 → ∃ m : ℤ, windStep ε u = m :=
    fun ε hε u hu => ⟨1, by
      obtain ⟨a, b⟩ := abs_le.1 hu
      rcases hε with rfl | rfl
      · simpa using windStep_one_of_le (by linarith)
      · simpa [windStep_neg_one] using windStep_one_of_le (show -u ≤ 21 / 50 by linarith)⟩
  have hnw : NearInt windowStep := fun u hu => ⟨1, by
    rw [hwin u (by linarith), Int.cast_one, sub_self, abs_zero]; norm_num⟩
  have hB₃ := holdsPair_graphs hws hwo.injective hnw hnb (hwind 1 (.inl rfl))
    (hwind (-1) (.inr rfl))
    (fun u hu => ⟨⟨0, by simp [windStep_one_eq (show 0 ≤ u by linarith)]⟩,
      1, by simp [bump_eq_zero (hu.trans (le_abs_self u)), windStep_neg_one,
        windStep_one_of_le (show -u ≤ 21 / 50 by linarith)]⟩)
    (fun u hu => ⟨⟨1, by simp [bump_eq_zero (show 1 / 16 ≤ |u| by linarith [neg_le_abs u]),
        windStep_one_of_le (show u ≤ 21 / 50 by linarith)]⟩,
      0, by simp [windStep_neg_one, windStep_one_eq (show 0 ≤ -u by linarith), windowStep_neg]⟩)
    h₁ hB₂
  have hA₃ := holdsPair_turns hws hwo.injective hnw hnb (hwind 1 (.inl rfl)) (hwind (-1) (.inr rfl))
    (fun u hu => ⟨⟨0, by
        simp [windStep_one_eq (show 0 ≤ u by linarith), windowStep_modelHeight hu]⟩,
      1, by simp [(bump_modelHeight (hu.trans (le_abs_self u))).2, windStep_neg_one,
        windStep_one_of_le (show -u ≤ 21 / 50 by linarith)]⟩)
    (fun u hu => ⟨⟨1, by
        simp [(bump_modelHeight (show 1 / 16 ≤ |u| by linarith [neg_le_abs u])).1,
          windStep_one_of_le (show u ≤ 21 / 50 by linarith)]⟩,
      0, by
        have e := windowStep_modelHeight (u := -u) (by linarith)
        rw [modelHeight_neg] at e
        simp [windStep_neg_one, windStep_one_eq (show 0 ≤ -u by linarith), windowStep_neg, e]⟩)
    h₁ hA₂
  obtain ⟨LS', hS', iS'⟩ := exists_isIsotopic_strands hwo hws hwi (contDiff_windStep 1)
    (contDiff_windStep (-1)) hB₃
  obtain ⟨LT', hT', iT'⟩ := exists_isIsotopic_turns hwo hws hwi (contDiff_windStep 1)
    (contDiff_windStep (-1)) hA₃
  refine ⟨LT, LS', LT', hT, hS', hT', ?_⟩
  have key := (SkeinModule.mk_eq_mk_of_isIsotopic (o := o.prod TQFT.circleOrientation) (R := ℂ)
    (A := A) i₁)
  rw [hrel, hrel', SkeinModule.mk_eq_mk_of_isIsotopic iS, SkeinModule.mk_eq_mk_of_isIsotopic iT,
    SkeinModule.mk_eq_mk_of_isIsotopic iS', SkeinModule.mk_eq_mk_of_isIsotopic iT',
    SkeinModule.mk_eq_mk_of_isIsotopic (hS.isIsotopic h)] at key
  rw [key, add_comm]

end Canon.Saddle

end
