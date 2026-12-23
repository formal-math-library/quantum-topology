/-
Rows for self plumbed discs.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Loop
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.PointMoves

/-!
# Rows for self pairs

In every disc the rows of the pairs are short intervals of the real line, one after another; a
diffeomorphism with compact support in the open disc translates their ends onto the preimages of
the double points.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_cornerPlan`: rows with boxes in a given open set round the
  double points.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} {C : PlumbedDiscs J M ι}

/-- **Rows exist.** Their boxes lie in a given open set holding the double points. -/
theorem exists_cornerPlan (hself : ∀ pq ∈ C.pairs, pq.1.1 = pq.2.1) {W : Set M} (hW : IsOpen W)
    (hmem : ∀ pq ∈ C.pairs, C.toFun pq.1.1 (pq.1.2, 0) ∈ W) :
    ∃ P : C.CornerPlan, ∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ < 8 * P.scale → ‖b‖ < 8 * P.scale →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W := by
  classical
  set n := C.pairs.card
  set height : (ι × ℂ) × (ι × ℂ) → ℕ :=
    fun pq => if h : pq ∈ C.pairs then (C.pairs.equivFin ⟨pq, h⟩ : ℕ) else 0 with hheight
  have hlt : ∀ pq ∈ C.pairs, height pq < n := fun pq h => by simp [hheight, h]; exact Fin.is_lt _
  have hinj : ∀ pq ∈ C.pairs, ∀ pq' ∈ C.pairs, height pq = height pq' → pq = pq' :=
    fun pq h pq' h' he => by
      simp only [hheight, dif_pos h, dif_pos h'] at he
      exact congrArg Subtype.val (C.pairs.equivFin.injective (Fin.ext he))
  set g : ℝ := 1 / (2 * (n + 1)) with hg
  have hg0 : 0 < g := by positivity
  have hg2 : g ≤ 1 / 2 := by
    rw [hg]; gcongr; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  -- the ends of the rows are the multiples of `g / 2`
  have hends : ∀ p q : ℕ, (p : ℝ) * g = q * g + g / 2 → False := fun p q he => by
    have h1 : ((2 * p : ℕ) : ℝ) = ((2 * q + 1 : ℕ) : ℝ) := by
      push_cast
      exact mul_left_cancel₀ hg0.ne' (by linarith)
    have h2 : 2 * p = 2 * q + 1 := by exact_mod_cast h1
    omega
  set start : (ι × ℂ) × (ι × ℂ) → ℂ := fun pq => ⟨-(1 / 4) + g * height pq, 0⟩ with hstart
  have hnorm : ∀ pq ∈ C.pairs, ∀ σ ∈ Icc (0 : ℝ) (g / 2), ‖start pq + σ‖ < 7 / 8 :=
    fun pq h σ hσ => by
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : g * height pq ≤ 1 / 2 := by
      have : (height pq : ℝ) ≤ n + 1 := by
        exact_mod_cast (hlt pq h).le.trans (Nat.le_succ n)
      calc g * height pq ≤ g * (n + 1) := mul_le_mul_of_nonneg_left this hg0.le
        _ = 1 / 2 := by rw [hg]; field_simp
    have h2 : (0 : ℝ) ≤ g * height pq := by positivity
    simp [hstart]
    cases abs_cases (-4⁻¹ + g * height pq + σ) <;> linarith [hσ.1, hσ.2]
  set r : ℝ := max (7 / 8) (1 - C.radius) with hr
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith [C.radius_pos])
  have hmv : ∀ i, ∃ φ ψ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (φ x) = x) ∧
      (∀ x, φ (ψ x) = x) ∧ (∀ x, r ≤ ‖x‖ → φ x = x) ∧
      ∀ s : {pq // pq ∈ C.pairs ∧ pq.1.1 = i} × Bool, ∀ᶠ z in 𝓝 (0 : ℂ),
        φ ((if s.2 then start s.1.1 + ((g / 2 : ℝ) : ℂ) else start s.1.1) + z) =
          (if s.2 then s.1.1.2.2 else s.1.1.1.2) + z := by
    intro i
    have : Finite {pq // pq ∈ C.pairs ∧ pq.1.1 = i} :=
      (C.pairs.finite_toSet.subset fun pq h => h.1).to_subtype
    refine exists_translating_moves (fun s t he => ?_) (fun s t he => ?_)
      ((show (0 : ℝ) < 7 / 8 by norm_num).trans_le (le_max_left _ _)) (fun s => ?_) fun s => ?_
    · obtain ⟨⟨pq, h, hi⟩, b⟩ := s
      obtain ⟨⟨pq', h', hi'⟩, b'⟩ := t
      have hre := congrArg Complex.re he
      obtain rfl : b = b' := by
        cases b <;> cases b'
        · rfl
        · exact (hends (height pq) (height pq') (by simp [hstart] at hre; linarith)).elim
        · exact (hends (height pq') (height pq) (by simp [hstart] at hre; linarith)).elim
        · rfl
      obtain rfl : pq = pq' := hinj pq h pq' h' (by
        cases b <;> simp [hstart, hg0.ne'] at hre <;> exact hre)
      rfl
    · obtain ⟨⟨pq, h, hi⟩, b⟩ := s
      obtain ⟨⟨pq', h', hi'⟩, b'⟩ := t
      have hii : pq.1.1 = pq'.1.1 := hi.trans hi'.symm
      have hne : ∀ {x y : ℂ}, 2 * C.radius < ‖x - y‖ → x ≠ y := fun hxy e => by
        rw [e, sub_self, norm_zero] at hxy; linarith [C.radius_pos]
      cases b <;> cases b' <;> simp at he
      · obtain rfl : pq = pq' := by_contra fun hn => hne ((C.separated pq h pq' h').1 hii hn) he
        rfl
      · exact absurd he (hne ((C.separated pq h pq' h').2.2 (hii.trans (hself pq' h'))))
      · exact absurd he.symm (hne ((C.separated pq' h' pq h).2.2 (hii.symm.trans (hself pq h))))
      · obtain rfl : pq = pq' := by_contra fun hn => hne ((C.separated pq h pq' h').2.1
          ((hself pq h).symm.trans (hii.trans (hself pq' h'))) hn) he
        rfl
    · obtain ⟨⟨pq, h, -⟩, b⟩ := s
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      cases b
      · simpa using hnorm pq h 0 ⟨le_rfl, by linarith⟩
      · simpa using hnorm pq h (g / 2) ⟨by linarith, le_rfl⟩
    · obtain ⟨⟨pq, h, -⟩, b⟩ := s
      obtain ⟨h1, h2⟩ := C.norm_pairs pq h
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      cases b <;> simp <;> linarith
  choose φ ψ hφ hψ hψφ hφψ hfix hmove using hmv
  have hev : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), ∀ pq ∈ C.pairs,
      φ pq.1.1 (start pq + q.1) = pq.1.2 + q.1 ∧
        φ pq.1.1 (start pq + ((g / 2 : ℝ) : ℂ) + q.1) = pq.2.2 + q.1 ∧
        C.toFun pq.1.1 ((pq.1.2, 0) + q) ∈ W := by
    refine (eventually_all_finset _).2 fun pq h => ?_
    have e1 : ∀ᶠ z in 𝓝 (0 : ℂ), φ pq.1.1 (start pq + z) = pq.1.2 + z := by
      simpa using hmove pq.1.1 (⟨pq, h, rfl⟩, false)
    have e2 : ∀ᶠ z in 𝓝 (0 : ℂ),
        φ pq.1.1 (start pq + ((g / 2 : ℝ) : ℂ) + z) = pq.2.2 + z := by
      simpa using hmove pq.1.1 (⟨pq, h, rfl⟩, true)
    have hcont : ContinuousAt (fun q : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + q)) 0 := by
      refine ContinuousAt.comp (g := C.toFun pq.1.1) ?_
        (continuous_const.add continuous_id).continuousAt
      rw [add_zero]
      exact (C.contMDiffOn pq.1.1).continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.2 (by linarith [(C.norm_pairs pq h).1, C.radius_pos]),
          mem_ball_self C.radius_pos⟩)
    exact ((continuous_fst.tendsto' _ _ rfl).eventually e1).and
      (((continuous_fst.tendsto' _ _ rfl).eventually e2).and
        (hcont.preimage_mem_nhds (hW.mem_nhds (by simpa using hmem pq h))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set t : ℝ := min (min ε C.radius / 16) (g / 40) with ht
  have ht0 : 0 < t := lt_min (div_pos (lt_min hε C.radius_pos) (by norm_num))
    (div_pos hg0 (by norm_num))
  have htε : 8 * t < ε := by
    linarith [min_le_left ε C.radius, min_le_left (min ε C.radius / 16) (g / 40)]
  have hq : ∀ z : ℂ, ‖z‖ < 8 * t → ((z, (0 : ℂ)) : ℂ × ℂ) ∈ ball 0 ε := fun z hz => by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero]
    exact max_lt (hz.trans htε) hε
  refine ⟨{
    move := φ
    start := start
    len := g / 2
    real := fun _ _ => rfl
    surjective := fun i x => ⟨ψ i x, hφψ i x⟩
    fixed := fun i x hx => hfix i x (hr1.le.trans hx)
    scale := t
    scale_pos := ⟨ht0, ?_, ?_⟩
    self := hself
    contDiff := hφ
    bijective_fderiv := fun i x => ?_
    injective := fun i => LeftInverse.injective (hψφ i)
    norm_lt := fun pq h σ hσ => ?_
    move_fst := fun pq h z hz => (hball _ (hq z hz) pq h).1
    move_snd := fun pq h z hz => (hball _ (hq z hz) pq h).2.1
    rows := fun pq h pq' h' _ hne => ?_ }, fun pq h a b ha hb =>
    (hball (a, b) (mem_ball_zero_iff.2 (max_lt (ha.trans htε) (hb.trans htε))) pq h).2.2⟩
  · linarith [min_le_right ε C.radius, min_le_left (min ε C.radius / 16) (g / 40)]
  · linarith [min_le_right (min ε C.radius / 16) (g / 40)]
  · have h1 := ((hψ i).differentiable (by simp) (φ i x)).hasFDerivAt.comp x
      ((hφ i).differentiable (by simp) x).hasFDerivAt
    have h2 := (h1.congr_of_eventuallyEq (f₁ := id) (.of_forall fun y => (hψφ i y).symm)).unique
      (hasFDerivAt_id x)
    have hinj' : Injective (fderiv ℝ (φ i) x) := fun v w hvw => by
      have hv := congrArg (fun L => (L : ℂ →L[ℝ] ℂ) v) h2
      have hw := congrArg (fun L => (L : ℂ →L[ℝ] ℂ) w) h2
      simp [hvw] at hv hw
      exact hv.symm.trans hw
    exact ⟨hinj', (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ)
      (f := (fderiv ℝ (φ i) x : ℂ →ₗ[ℝ] ℂ))).1 hinj'⟩
  · have hx : ‖start pq + σ‖ < r := (hnorm pq h σ hσ).trans_le (le_max_left _ _)
    by_contra hle
    have h1 := hfix pq.1.1 (φ pq.1.1 (start pq + σ)) (by linarith [not_lt.1 hle])
    rw [(LeftInverse.injective (hψφ pq.1.1)) h1] at hle
    exact hle (hx.trans hr1)
  · have hd : (1 : ℝ) ≤ |(height pq : ℝ) - height pq'| := by
      have hne' : (height pq : ℤ) ≠ height pq' := fun e => hne (hinj pq h pq' h' (by omega))
      have := Int.one_le_abs (sub_ne_zero.2 hne')
      exact_mod_cast this
    rw [show (start pq - start pq').re = g * ((height pq : ℝ) - height pq') by
      simp [hstart]; ring, abs_mul, abs_of_pos hg0]
    nlinarith [min_le_right (min ε C.radius / 16) (g / 40)]

end DiscEmbedding.PlumbedDiscs
