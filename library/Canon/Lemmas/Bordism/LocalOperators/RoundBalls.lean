/-
Balls without one or two round balls, as morphisms of the bordism category.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveSemisimple

/-!
# Balls without round balls

A round ball without a round ball in its interior is the identity of the bordism category, and
without two disjoint ones it is the standard pair of pants, wherever the balls lie and however close
they are.

## Main results

In the namespace `BordismB.HandleCalculus.RoundAlgebra`:

* `exists_isMove_two_of_lt`: disjoint round balls can be moved to any others.
* `RoundModel.exists_realises_id`: a ball without a ball.
* `RoundModel.realises_pants`: a ball without two balls.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.HandleCalculus.RoundAlgebra

/-- Space embeds positively in the open ball of any radius above one by the identity on the unit
ball. -/
theorem exists_ballShrink_of_lt {n : ℕ} {R : ℝ} (hR : 1 < R) :
    ∃ σ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      IsEmb (Manifold.Orientation.euclidean (n + 1)) σ ∧ (∀ v, ‖σ v‖ < R) ∧
        ∀ v, ‖v‖ ≤ 1 → σ v = v := by
  let q : ℝ → ℝ := fun t => R - (R - 1) / 2 * (1 + t)⁻¹
  have hqd : ∀ t : ℝ, 0 < t → HasDerivAt q ((R - 1) / 2 * ((1 + t) ^ 2)⁻¹) t := fun t ht => by
    have := ((((hasDerivAt_id t).const_add 1).inv (by simp; linarith)).const_mul
      ((R - 1) / 2)).const_sub R
    refine this.congr_deriv ?_
    simp [neg_div]
  obtain ⟨s, hs, hsd, hs0, hs1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1) (b := (1 + R) / 2) (f₀ := id) (f₁ := q) (U₀ := univ) (U₁ := Ioi 0) (by linarith)
    isOpen_univ isOpen_Ioi (subset_univ _) (fun t ht => lt_of_lt_of_le one_pos (mem_Ici.1 ht))
    contDiff_id.contDiffOn (ContDiffOn.sub contDiffOn_const (ContDiffOn.mul contDiffOn_const
      (ContDiffOn.inv (by fun_prop) fun t (ht : 0 < t) => by linarith)))
    (fun t _ => by simp) (fun t ht => by
      rw [(hqd t ht).deriv]
      exact mul_pos (by linarith) (inv_pos.2 (pow_pos (by linarith [show (0 : ℝ) < t from ht]) 2)))
    (fun t ht => by
      show t ≤ R - (R - 1) / 2 * (1 + t)⁻¹
      have h1 : (1 + t)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos (by linarith [ht.1])
      nlinarith [ht.2])
  have hsm : StrictMono s := strictMono_of_deriv_pos hsd
  have hspos : ∀ t, 0 < t → 0 < s t := fun t ht => by
    have h0 : s 0 = 0 := hs0 0 zero_le_one
    exact h0 ▸ hsm ht
  have hsR : ∀ t, s t < R := fun t => by
    refine (hsm.monotone (le_max_left t R)).trans_lt ?_
    rw [hs1 _ (le_trans (by linarith) (le_max_right t R))]
    have : 0 < (R - 1) / 2 * (1 + max t R)⁻¹ :=
      mul_pos (by linarith) (inv_pos.2 (by linarith [le_max_right t R]))
    show R - (R - 1) / 2 * (1 + max t R)⁻¹ < R
    linarith
  let σ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Manifold.radialProfile s
  have hid : ∀ v, ‖v‖ ≤ 1 → σ v = v := fun v hv => by
    rcases eq_or_ne v 0 with rfl | h0
    · simp [σ, Manifold.radialProfile]
    · simp [σ, Manifold.radialProfile, hs0 _ hv, div_self (norm_ne_zero_iff.2 h0)]
  have hev : σ =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin (n + 1))) one_pos] with v hv
    exact hid v (mem_closedBall_zero_iff.1 hv)
  have hd : ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ σ v := fun v => by
    rcases eq_or_ne v 0 with rfl | h0
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) _ ∞).isLocalDiffeomorph 0)
        hev.symm
    · exact Manifold.isLocalDiffeomorphAt_radialProfile isOpen_univ hs.contDiffOn h0 (mem_univ _)
        (hsd _) (hspos _ (norm_pos_iff.2 h0))
  have h00 : σ 0 = 0 := hid 0 (by simp)
  have hn : ∀ v, v ≠ 0 → ‖σ v‖ = s ‖v‖ := fun v hv =>
    Manifold.norm_radialProfile hv (hspos _ (norm_pos_iff.2 hv)).le
  have hne : ∀ v, v ≠ 0 → σ v ≠ 0 := fun v hv h => by
    have h1 := hn v hv
    rw [h, norm_zero] at h1
    exact absurd h1 (hspos _ (norm_pos_iff.2 hv)).ne
  refine ⟨σ, ⟨hd, fun a b h => ?_, fun v => Manifold.preservesAt_euclidean_of_eventuallyEq_id
    isPreconnected_univ (fun v _ => hd v) (mem_univ 0) hev (mem_univ v)⟩, fun v => ?_, hid⟩
  · rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · exact absurd (h.symm.trans h00) (hne b hb)
    · exact absurd (h.trans h00) (hne a ha)
    · exact Manifold.injOn_radialProfile (hsm.strictMonoOn _) hspos ha hb h
  · rcases eq_or_ne v 0 with rfl | hv
    · rw [h00, norm_zero]
      linarith
    · rw [hn v hv]
      exact hsR _

variable {n : ℕ}

/-- An embedded ball agreeing with a round one on the unit ball, with image in any larger one. -/
theorem exists_ball_round_of_lt (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {s R : ℝ} (hs : 0 < s)
    (hR : 1 < R) : ∃ b, IsEmb (Manifold.Orientation.euclidean n) b ∧
      range b ⊆ Metric.ball c (R * s) ∧ ∀ v, ‖v‖ ≤ 1 → b v = hom c s v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨σ, he, hσ, hσ1⟩ := exists_ballShrink_of_lt (n := k) hR
  refine ⟨hom c s ∘ σ, (isEmb_hom c hs).comp_pos he, range_subset_iff.2 fun v => ?_,
    fun v hv => congrArg (hom c s) (hσ1 v hv)⟩
  rw [mem_ball, comp_apply, (isRound_hom c hs).2.1, mul_comm R s]
  exact mul_lt_mul_of_pos_left (hσ v) hs

variable [NeZero n]

/-- Two disjoint round balls inside the unit ball go to the standard pair. -/
theorem exists_isMove_std_of_lt (hn : 2 ≤ n) {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc₁ : ‖c₁‖ + s₁ < 1) (hc₂ : ‖c₂‖ + s₂ < 1)
    (hd : s₁ + s₂ < dist c₁ c₂) :
    ∃ h, IsMove h ∧ (∀ v, ‖v‖ ≤ 1 → h (hom c₁ s₁ v) = hom 0 (1 / 16) v) ∧
      ∀ v, ‖v‖ ≤ 1 → h (hom c₂ s₂ v) = hom (pt (1 / 4)) (1 / 16) v := by
  obtain ⟨R, ⟨⟨h₁, h₂⟩, h₃⟩, hR⟩ : ∃ R : ℝ, ((‖c₁‖ + R * s₁ < 1 ∧ ‖c₂‖ + R * s₂ < 1) ∧
      R * s₁ + R * s₂ < dist c₁ c₂) ∧ 1 < R := by
    have e₁ : ∀ᶠ R : ℝ in 𝓝 1, ‖c₁‖ + R * s₁ < 1 :=
      (by fun_prop : Continuous fun R : ℝ => ‖c₁‖ + R * s₁).continuousAt.eventually_lt_const
        (by simpa using hc₁)
    have e₂ : ∀ᶠ R : ℝ in 𝓝 1, ‖c₂‖ + R * s₂ < 1 :=
      (by fun_prop : Continuous fun R : ℝ => ‖c₂‖ + R * s₂).continuousAt.eventually_lt_const
        (by simpa using hc₂)
    have e₃ : ∀ᶠ R : ℝ in 𝓝 1, R * s₁ + R * s₂ < dist c₁ c₂ :=
      (by fun_prop : Continuous fun R : ℝ => R * s₁ + R * s₂).continuousAt.eventually_lt_const
        (by simpa using hd)
    exact ((((e₁.and e₂).and e₃).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have hsub : ∀ {c : EuclideanSpace ℝ (Fin n)} {s : ℝ}, ‖c‖ + R * s < 1 →
      Metric.ball c (R * s) ⊆ Metric.ball 0 1 := fun h =>
    Metric.ball_subset_ball' (by rw [dist_zero_right]; linarith)
  obtain ⟨b₁, hb₁, hr₁, he₁⟩ := exists_ball_round_of_lt hn c₁ hs₁ hR
  obtain ⟨b₂, hb₂, hr₂, he₂⟩ := exists_ball_round_of_lt hn c₂ hs₂ hR
  obtain ⟨a₁, ha₁, hq₁, hf₁⟩ :=
    exists_ball_round hn (0 : EuclideanSpace ℝ (Fin n)) (s := 1 / 16) (by norm_num)
  obtain ⟨a₂, ha₂, hq₂, hf₂⟩ :=
    exists_ball_round hn (pt (1 / 4) : EuclideanSpace ℝ (Fin n)) (s := 1 / 16) (by norm_num)
  obtain ⟨h, hh, e₁, e₂⟩ := exists_isMove_pair hn (r := 1 / 16) (by norm_num) hb₁ hb₂
    ((Metric.ball_disjoint_ball h₃.le).mono hr₁ hr₂) (hr₁.trans (hsub h₁)) (hr₂.trans (hsub h₂))
    ha₁ ha₂ ((Metric.ball_disjoint_ball (by rw [← pt_zero, dist_pt]; norm_num)).mono hq₁ hq₂)
    (hq₁.trans (ball_subset_unit (by rw [norm_zero]; norm_num)))
    (hq₂.trans (ball_subset_unit (by rw [norm_pt]; norm_num)))
    (by
      rw [image_congr fun v hv => hf₁ v (mem_closedBall_zero_iff.1 hv),
        (isRound_hom (0 : EuclideanSpace ℝ (Fin n))
          (by norm_num : (0 : ℝ) < 1 / 16)).image_closedBall])
  exact ⟨h, hh, fun v hv => by rw [← he₁ v hv, e₁ v hv, hf₁ v hv],
    fun v hv => by rw [← he₂ v hv, e₂ v hv, hf₂ v hv]⟩

/-- **Two disjoint round balls inside the unit ball go to any two others.** -/
theorem exists_isMove_two_of_lt (hn : 2 ≤ n) {c₁ c₂ d₁ d₂ : EuclideanSpace ℝ (Fin n)}
    {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc₁ : ‖c₁‖ + s₁ < 1) (hc₂ : ‖c₂‖ + s₂ < 1)
    (hd : s₁ + s₂ < dist c₁ c₂) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hd₁ : ‖d₁‖ + t₁ < 1)
    (hd₂ : ‖d₂‖ + t₂ < 1) (hd' : t₁ + t₂ < dist d₁ d₂) :
    ∃ h, IsMove h ∧ (∀ v, ‖v‖ ≤ 1 → h (hom c₁ s₁ v) = hom d₁ t₁ v) ∧
      ∀ v, ‖v‖ ≤ 1 → h (hom c₂ s₂ v) = hom d₂ t₂ v := by
  obtain ⟨g, hg, g₁, g₂⟩ := exists_isMove_std_of_lt hn hs₁ hs₂ hc₁ hc₂ hd
  obtain ⟨k, hk, k₁, k₂⟩ := exists_isMove_std_of_lt hn ht₁ ht₂ hd₁ hd₂ hd'
  exact ⟨g.trans k.symm, hg.trans hk.symm,
    fun v hv => (congrArg k.symm ((g₁ v hv).trans (k₁ v hv).symm)).trans (k.symm_apply_apply _),
    fun v hv => (congrArg k.symm ((g₂ v hv).trans (k₂ v hv).symm)).trans (k.symm_apply_apply _)⟩

/-- Beside a round ball in the interior of the unit ball there is room for another. -/
theorem exists_ball_beside {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s) (hc : ‖c‖ + s < 1) :
    ∃ (d : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t ∧ ‖d‖ + t < 1 ∧ s + t < dist c d := by
  obtain ⟨u, hu, hcu⟩ : ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ c = ‖c‖ • u := by
    rcases eq_or_ne c 0 with rfl | h0
    · exact ⟨pt 1, by rw [norm_pt, abs_one], by simp⟩
    · exact ⟨‖c‖⁻¹ • c, by simp [norm_smul, h0], by simp [smul_smul, h0]⟩
  set g := 1 - ‖c‖ - s with hg
  have hg0 : 0 < g := by linarith
  have hg1 : g ≤ 1 := by linarith [norm_nonneg c]
  refine ⟨-((1 - g / 4) • u), g / 8, by positivity, ?_, ?_⟩
  · rw [norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  · have e : dist c (-((1 - g / 4) • u)) = ‖c‖ + (1 - g / 4) := by
      rw [dist_eq_norm, sub_neg_eq_add]
      nth_rewrite 1 [hcu]
      rw [← add_smul, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by linarith [norm_nonneg c])]
    rw [e]
    linarith [norm_nonneg c]

namespace RoundModel

variable {m : ℕ} {Y : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
  (M : RoundModel n Y o) {c c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r r₁ r₂ : ℝ}

omit [NeZero n] in
/-- A round ball inside another, read in the unit ball. -/
theorem exists_hom_comp_eq (hr : 0 < r) (hr₁ : 0 < r₁) (h₁ : dist c₁ c + r₁ < r) :
    ∃ (d : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t ∧ ‖d‖ + t < 1 ∧ hom c r ∘ hom d t = hom c₁ r₁ ∧
      d = r⁻¹ • (c₁ - c) ∧ t = r⁻¹ * r₁ := by
  refine ⟨_, _, by positivity, ?_, ?_, rfl, rfl⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, ← mul_add,
      inv_mul_lt_iff₀ hr, mul_one]
    exact h₁
  · rw [hom_comp_hom, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel,
      mul_inv_cancel_left₀ hr.ne']

/-- **A round ball without two disjoint round balls is the pair of pants.** -/
theorem realises_pants (hn : 2 ≤ n) {P : BordismB (Y.sum Y) Y}
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id))
    (hr : 0 < r) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : dist c₁ c + r₁ < r) (h₂ : dist c₂ c + r₂ < r)
    (hd : r₁ + r₂ < dist c₁ c₂) :
    M.Realises P (Metric.closedBall c r \ (Metric.ball c₁ r₁ ∪ Metric.ball c₂ r₂))
      (Sum.elim (M.boundary (hom c₁ r₁)) (M.boundary (hom c₂ r₂))) (M.boundary (hom c r)) := by
  obtain ⟨d₁, t₁, ht₁, hd₁, e₁, hd₁', ht₁'⟩ := exists_hom_comp_eq hr hr₁ h₁
  obtain ⟨d₂, t₂, ht₂, hd₂, e₂, hd₂', ht₂'⟩ := exists_hom_comp_eq hr hr₂ h₂
  have hdist : t₁ + t₂ < dist d₁ d₂ := by
    rw [hd₁', hd₂', ht₁', ht₂', dist_smul₀, dist_sub_right, Real.norm_of_nonneg (by positivity),
      ← mul_add]
    exact mul_lt_mul_of_pos_left hd (by positivity)
  obtain ⟨h, hh, k₁, k₂⟩ := exists_isMove_two_of_lt hn (s₁ := 1 / 4) (s₂ := 1 / 4)
    (c₁ := pt (-(1 / 2))) (c₂ := pt (1 / 2)) (by norm_num) (by norm_num)
    (by rw [norm_pt]; norm_num) (by rw [norm_pt]; norm_num) (by rw [dist_pt]; norm_num) ht₁ ht₂
    hd₁ hd₂ hdist
  have hc := isEmb_hom c hr
  have hb : ∀ {d : EuclideanSpace ℝ (Fin n)} {t : ℝ} {c' r'}, 0 < t → 0 < r' →
      hom c r ∘ hom d t = hom c' r' → hom c r '' Metric.ball d t = Metric.ball c' r' :=
    fun ht hr' e => by
      rw [← (isRound_hom _ ht).image_ball, ← image_comp, e, (isRound_hom _ hr').image_ball]
  have f₁ := M.lift_comp_boundary (f := hom c r) (γ := hom d₁ t₁) (γ' := hom c₁ r₁) fun v _ =>
    congrFun e₁ v
  have f₂ := M.lift_comp_boundary (f := hom c r) (γ := hom d₂ t₂) (γ' := hom c₂ r₂) fun v _ =>
    congrFun e₂ v
  refine ((hP.map_emb hh.isEmb).map_emb hc).congr ?_ ?_ ?_
  · rw [pants, hh.image_diff, image_union, image_ball_of_eqOn (by norm_num) k₁,
      image_ball_of_eqOn (by norm_num) k₂, (isRound_hom _ ht₁).image_ball,
      (isRound_hom _ ht₂).image_ball, image_sdiff hc.2.1, image_union, hb ht₁ hr₁ e₁,
      hb ht₂ hr₂ e₂, (isRound_hom c hr).image_closedBall]
  · funext x
    rcases x with x | x
    · exact (congrArg (M.lift _) (congrFun (M.lift_comp_boundary fun v hv => k₁ v hv.le) x)).trans
        (congrFun f₁ x)
    · exact (congrArg (M.lift _) (congrFun (M.lift_comp_boundary fun v hv => k₂ v hv.le) x)).trans
        (congrFun f₂ x)
  · rw [boundary_comp_isMove M hh]
    exact M.lift_comp_boundary fun v _ => rfl

variable [T2Space X] [BoundarylessManifold I X]

/-- **A round ball without a round ball is the identity.** -/
theorem exists_realises_id (hn : 2 ≤ n) (hr : 0 < r) (hr₁ : 0 < r₁) (h₁ : dist c₁ c + r₁ < r) :
    ∃ V : BordismB Y Y, Hom.mk V = Hom.id Y ∧
      M.Realises V (Metric.closedBall c r \ Metric.ball c₁ r₁) (M.boundary (hom c₁ r₁))
        (M.boundary (hom c r)) := by
  obtain ⟨d, t, ht, hd, e, -, -⟩ := exists_hom_comp_eq hr hr₁ h₁
  obtain ⟨d', t', ht', hd', hdd⟩ := exists_ball_beside ht hd
  obtain ⟨h, hh, k, -⟩ := exists_isMove_two_of_lt hn (c₁ := 0) (c₂ := pt (4 / 5)) (s₁ := 8 / 27)
    (s₂ := 1 / 20) (by norm_num) (by norm_num) (by rw [norm_zero]; norm_num)
    (by rw [norm_pt]; norm_num) (by rw [dist_zero_left, norm_pt]; norm_num) ht ht' hd hd' hdd
  obtain ⟨V, hV, hVr⟩ := M.exists_realises_shell
  have hc := isEmb_hom c hr
  have hs : annulus (0 : EuclideanSpace ℝ (Fin n)) (8 / 27) 1 =
      Metric.closedBall 0 1 \ Metric.ball 0 (8 / 27) := by
    ext x
    simp [annulus, and_comm]
  refine ⟨V, hV, ((hVr.map_emb hh.isEmb).map_emb hc).congr ?_ ?_ ?_⟩
  · rw [hs, hh.image_diff, image_ball_of_eqOn (by norm_num) k, (isRound_hom _ ht).image_ball,
      image_sdiff hc.2.1, (isRound_hom c hr).image_closedBall, ← (isRound_hom d ht).image_ball,
      ← image_comp, e, (isRound_hom _ hr₁).image_ball]
  · rw [M.lift_comp_boundary fun v hv => k v hv.le]
    exact M.lift_comp_boundary (f := hom c r) (γ := hom d t) fun v _ => congrFun e v
  · rw [M.boundary_congr (γ := hom 0 1) (γ' := id) fun v _ => by simp [hom],
      boundary_comp_isMove M hh]
    exact M.lift_comp_boundary fun v _ => rfl

end RoundModel

end BordismB.HandleCalculus.RoundAlgebra
