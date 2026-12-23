/-
A standard handlebody of higher genus squeezed into one of lower genus.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Radial
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Manifold.Orientation.Euclidean
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push

/-!
# A squeeze of the standard handlebody of genus `g + n` into that of genus `g`

For a compact part `K` of the open standard handlebody of genus `g` there is an orientation
preserving diffeomorphism `ψ` of space, the product of a plane map and an affine change of the
height, which carries the closed standard handlebody of genus `g + n` into the open one of genus
`g` with `K` inside the image of the open one.  The plane map is radial about the origin outside
the radius `3 g + 3 / 2`, where it squeezes the `n` further holes into a thin ring, it widens the
first `g` holes by radial maps about their centres and is the identity elsewhere.

## Main results

* `GilmerMasbaum.exists_radialDiffeomorph`: the radial diffeomorphism of a profile.
* `GilmerMasbaum.exists_squeeze`: the squeeze, with its shape.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion planeCoord planeCoord_apply mem_standardHandlebodyUnion)

/-- An increasing profile which is the identity near `0` gives a radial diffeomorphism of the
plane about a point. -/
theorem exists_radialDiffeomorph {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hd : ∀ t, 0 < deriv ρ t)
    (hsurj : Surjective ρ) {a : ℝ} (ha : 0 < a) (hid : ∀ t ≤ a, ρ t = t) (c : ℂ) :
    ∃ h : ℂ ≃ₘ[ℝ] ℂ, ∀ z,
      h z = c + (ρ ‖z - c‖ / ‖z - c‖) • (z - c) ∧ ‖h z - c‖ = ρ ‖z - c‖ := by
  have hm : StrictMono ρ := strictMono_of_deriv_pos hd
  set σ := invFun ρ
  have hσ : ∀ t, σ (ρ t) = t := leftInverse_invFun hm.injective
  have hσ' : ∀ t, ρ (σ t) = t := rightInverse_invFun hsurj
  have hσid : ∀ t ≤ a, σ t = t := fun t ht => by
    conv_lhs => rw [← hid t ht]
    exact hσ t
  have hσd : ContDiff ℝ ∞ σ := by
    have h := MonotoneInterpolation.contDiffOn_invFun hρ hd
    rw [hsurj.range_eq, contDiffOn_univ] at h
    exact h
  have h0 : ∀ t, 0 ≤ t → 0 ≤ ρ t := fun t ht => by
    simpa [hid 0 ha.le] using hm.monotone ht
  have h0' : ∀ t, 0 ≤ t → 0 ≤ σ t := fun t ht => by
    by_contra hn
    have := hm (not_le.1 hn)
    rw [hσ', hid 0 ha.le] at this
    exact absurd ht (not_le.2 this)
  let F : (ℝ → ℝ) → ℝ → ℝ := fun f t => if t ≤ 0 then 1 else f (√t) / √t
  have hF : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ t ≤ a, f t = t) →
      ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ (F f) t := by
    intro f hf hfid t ht
    rcases ht.lt_or_eq with ht | rfl
    · have h := ((hf.contDiffAt.comp t (Real.contDiffAt_sqrt ht.ne')).div
        (Real.contDiffAt_sqrt ht.ne') (Real.sqrt_pos.2 ht).ne')
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp [F, not_le.2 hs]
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds (show (0 : ℝ) < a ^ 2 by positivity)] with s hs
      by_cases h : s ≤ 0
      · simp [F, h]
      · have hs' : √s ≤ a := by rw [Real.sqrt_le_left ha.le]; exact hs.le
        have hs0 : 0 < √s := Real.sqrt_pos.2 (not_le.1 h)
        simp [F, h, hfid _ hs', hs0.ne']
  have hinv : ∀ f k : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ f t) → (∀ t, k (f t) = t) → f 0 = 0 →
      Injective f → ∀ t, 0 ≤ t → F k (F f t ^ 2 * t) * F f t = 1 := by
    intro f k hf hk hf0 hfi t ht
    rcases ht.lt_or_eq with ht | rfl
    · have hs := Real.sqrt_pos.2 ht
      have hfs : 0 < f (√t) := lt_of_le_of_ne (hf _ hs.le)
        fun e => hs.ne' (hfi (e.symm.trans hf0.symm))
      have e : F f t ^ 2 * t = f (√t) ^ 2 := by
        simp only [F, not_le.2 ht, if_false]
        rw [div_pow, Real.sq_sqrt ht.le, div_mul_cancel₀ _ ht.ne']
      rw [e]
      simp only [F, not_le.2 ht, not_le.2 (pow_pos hfs 2), if_false, Real.sqrt_sq hfs.le, hk]
      field_simp
    · simp [F]
  let R : ℂ ≃ₘ[ℝ] ℂ := Manifold.radialDiffeomorph (F ρ) (F σ) (hF ρ hρ hid) (hF σ hσd hσid)
    (hinv ρ σ h0 hσ (hid 0 ha.le) hm.injective)
    (hinv σ ρ h0' hσ' (hσid 0 ha.le) (LeftInverse.injective hσ'))
  let T : ℂ ≃ₘ[ℝ] ℂ := Diffeomorph.mk (Equiv.subRight c)
    (contDiff_id.sub contDiff_const).contMDiff (contDiff_id.add contDiff_const).contMDiff
  refine ⟨(T.trans R).trans T.symm, fun z => ?_⟩
  have e : (T.trans R).trans T.symm z = c + (ρ ‖z - c‖ / ‖z - c‖) • (z - c) := by
    show F ρ (‖z - c‖ ^ 2) • (z - c) + c = _
    rcases eq_or_ne z c with rfl | hne
    · simp
    · have hp : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      simp only [F, not_le.2 (pow_pos hp 2), if_false, Real.sqrt_sq hp.le]
      ring
  refine ⟨e, ?_⟩
  rw [e, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne z c with rfl | hne
  · simp [hid 0 ha.le]
  · have hp : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [abs_of_nonneg (div_nonneg (h0 _ hp.le) hp.le), div_mul_cancel₀ _ hp.ne']

/-- A smooth increasing function which is affine with positive slopes outside an interval is
onto. -/
theorem surjective_of_eqOn_affine {f : ℝ → ℝ} (hf : Continuous f) {a b p q : ℝ} (hp : 0 < p)
    (h₀ : ∀ t ≤ a, f t = t) (h₁ : ∀ t, b ≤ t → f t = p * t + q) : Surjective f := by
  refine hf.surjective ?_ ?_
  · refine Tendsto.congr' ?_
      ((tendsto_id.const_mul_atTop hp).atTop_add (tendsto_const_nhds (x := q)))
    filter_upwards [eventually_ge_atTop b] with t ht using (h₁ t ht).symm
  · refine Tendsto.congr' ?_ tendsto_id
    filter_upwards [eventually_le_atBot a] with t ht using (h₀ t ht).symm

/-- The centre of the hole number `i`. -/
private theorem norm_centre_sub {i j : ℕ} (h : i ≠ j) :
    3 ≤ ‖(3 * ((i : ℂ) + 1)) - 3 * ((j : ℂ) + 1)‖ := by
  have hc : (3 * ((i : ℂ) + 1)) - 3 * ((j : ℂ) + 1) = ((3 * ((i : ℝ) - j) : ℝ) : ℂ) := by
    push_cast; ring
  have hne : (i : ℤ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
  have h1 : (1 : ℝ) ≤ |(((i : ℤ) - j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  push_cast at h1
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- The radial diffeomorphisms about the first holes, together. -/
theorem exists_holesDiffeomorph {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hd : ∀ t, 0 < deriv η t)
    (hsurj : Surjective η) (hlo : ∀ t ≤ 1 / 2, η t = t) (hhi : ∀ t, 7 / 5 ≤ t → η t = t) (g : ℕ) :
    ∃ H : ℂ ≃ₘ[ℝ] ℂ,
      (∀ i : Fin g, ∀ z, ‖z - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2 →
        ‖H z - 3 * ((i : ℂ) + 1)‖ = η ‖z - 3 * ((i : ℂ) + 1)‖ ∧
        H z = 3 * ((i : ℂ) + 1) +
          (η ‖z - 3 * ((i : ℂ) + 1)‖ / ‖z - 3 * ((i : ℂ) + 1)‖) • (z - 3 * ((i : ℂ) + 1))) ∧
      ∀ z, (∀ i : Fin g, 7 / 5 ≤ ‖z - 3 * ((i : ℂ) + 1)‖) → H z = z := by
  have hm : StrictMono η := strictMono_of_deriv_pos hd
  suffices h : ∀ k ≤ g, ∃ H : ℂ ≃ₘ[ℝ] ℂ,
      (∀ i : Fin g, (i : ℕ) < k → ∀ z, ‖z - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2 →
        ‖H z - 3 * ((i : ℂ) + 1)‖ = η ‖z - 3 * ((i : ℂ) + 1)‖ ∧
        H z = 3 * ((i : ℂ) + 1) +
          (η ‖z - 3 * ((i : ℂ) + 1)‖ / ‖z - 3 * ((i : ℂ) + 1)‖) • (z - 3 * ((i : ℂ) + 1))) ∧
      ∀ z, (∀ i : Fin g, (i : ℕ) < k → 7 / 5 ≤ ‖z - 3 * ((i : ℂ) + 1)‖) → H z = z by
    obtain ⟨H, h1, h2⟩ := h g le_rfl
    exact ⟨H, fun i => h1 i i.2, fun z hz => h2 z fun i _ => hz i⟩
  intro k hk
  induction k with
  | zero => exact ⟨Diffeomorph.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun z _ => rfl⟩
  | succ k ih =>
    obtain ⟨H, h1, h2⟩ := ih (by omega)
    obtain ⟨r, hr⟩ := exists_radialDiffeomorph hη hd hsurj one_half_pos hlo (3 * ((k : ℂ) + 1))
    have hr' : ∀ z, 7 / 5 ≤ ‖z - 3 * ((k : ℂ) + 1)‖ → r z = z := fun z hz => by
      rw [(hr z).1, hhi _ hz, div_self (by linarith : ‖z - 3 * ((k : ℂ) + 1)‖ ≠ 0), one_smul,
        add_sub_cancel]
    have hball : ∀ i : Fin g, (i : ℕ) ≠ k → ∀ v : ℂ, ‖v - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2 →
        7 / 5 ≤ ‖v - 3 * ((k : ℂ) + 1)‖ := fun i hi v hv => by
      have h3 := norm_centre_sub hi
      have := norm_sub_le_norm_sub_add_norm_sub (3 * (((i : ℕ) : ℂ) + 1)) v (3 * ((k : ℂ) + 1))
      rw [norm_sub_rev (3 * (((i : ℕ) : ℂ) + 1)) v] at this
      linarith
    refine ⟨H.trans r, fun i hi z hz => ?_, fun z hz => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · obtain ⟨e1, e2⟩ := h1 i hi z hz
        have hb : ‖H z - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2 := by
          rw [e1]
          exact (hm.monotone hz).trans (hhi _ (by norm_num)).le
        have e : (H.trans r) z = H z := hr' _ (hball i hi.ne _ hb)
        rw [e]
        exact ⟨e1, e2⟩
      · have hH : H z = z := h2 z fun j hj => by
          have h3 := norm_centre_sub (show (i : ℕ) ≠ j by omega)
          have := norm_sub_le_norm_sub_add_norm_sub (3 * (((i : ℕ) : ℂ) + 1)) z
            (3 * (((j : ℕ) : ℂ) + 1))
          rw [norm_sub_rev (3 * (((i : ℕ) : ℂ) + 1)) z] at this
          linarith
        have e : (H.trans r) z = r z := congrArg r hH
        obtain ⟨e1, e2⟩ := hr z
        subst hi
        rw [e]
        exact ⟨e2, e1⟩
    · have hH : H z = z := h2 z fun j hj => hz j (by omega)
      show r (H z) = z
      rw [hH]
      exact hr' z (by simpa using hz ⟨k, by omega⟩ (Nat.lt_succ_self k))

/-- **The squeeze.**  For a compact part `K` of the open standard handlebody of genus `g` an
orientation preserving diffeomorphism of space, the product of a plane map with an affine map of
heights, carries the region of the standard handlebody of genus `g + n` into the open one of genus
`g`, whatever the positions of the `n` further holes.  The plane map is the radial map of the
profile `ρ` beyond the radius `3 g + 3 / 2`, and `K` comes from within the radius
`3 g + 19 / 10`. -/
theorem exists_squeeze (g n : ℕ) (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hKg : K ⊆ (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (Φ : ℂ ≃ₘ[ℝ] ℂ)
      (ρ : ℝ → ℝ) (ε : ℝ),
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ ∧
      (∀ v, planeCoord (ψ v) = Φ (planeCoord v) ∧ ψ v 2 = ε + (1 - 2 * ε) * v 2) ∧
      0 < ε ∧ ε < 1 / 30 ∧ StrictMono ρ ∧ Surjective ρ ∧
      (∀ t ≤ 3 * (g : ℝ) + 3 / 2, ρ t = t) ∧
      ρ (3 * ((g : ℝ) + n) + 3) < 3 * g + 2 ∧
      (∀ z, 3 * (g : ℝ) + 3 / 2 ≤ ‖z‖ → Φ z = (ρ ‖z‖ / ‖z‖) • z) ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), ‖planeCoord v‖ ≤ 3 * ((g : ℝ) + n) + 2 →
        (∀ i : Fin g, 1 ≤ ‖planeCoord v - 3 * ((i : ℂ) + 1)‖) → v 2 ∈ Icc (0 : ℝ) 1 →
        ψ v ∈ standardHandlebodyUnion [g]) ∧
      ∀ v, ψ v ∈ K → v ∈ standardHandlebodyUnion [g + n] ∧
        ‖planeCoord v‖ < 3 * (g : ℝ) + 19 / 10 := by
  -- the handlebody, read in coordinates
  have hmem : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)), v ∈ standardHandlebodyUnion [k] ↔
      ‖planeCoord v‖ < 3 * (k : ℝ) + 2 ∧
        (∀ i : Fin k, 1 < ‖planeCoord v - 3 * ((i : ℂ) + 1)‖) ∧ v 2 ∈ Ioo (0 : ℝ) 1 := by
    intro k v
    rw [mem_standardHandlebodyUnion]
    constructor
    · rintro ⟨j, a, b, c⟩
      obtain rfl : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
      exact ⟨by simpa using a, fun i => by simpa using b (Fin.cast (by simp) i), by simpa using c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨⟨0, by simp⟩, by simpa using a,
        fun i => by simpa using b (Fin.cast (by simp) i), by simpa using c⟩
  have hplane : Continuous (planeCoord : EuclideanSpace ℝ (Fin 3) → ℂ) := planeCoord.continuous
  -- small enough numbers
  let B : ContDiffBump (1 : ℝ) := ⟨1 / 10, 2 / 5, by norm_num, by norm_num⟩
  have hBd : Continuous (deriv (B : ℝ → ℝ)) :=
    (B.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hBd.bounded_above_of_compact_support B.hasCompactSupport.deriv
  obtain ⟨m₀, hm₀, hK0⟩ := hK.exists_forall_le' (a := (0 : ℝ))
    (f := fun v => 3 * (g : ℝ) + 2 - ‖planeCoord v‖) (by fun_prop)
    fun v hv => sub_pos.2 ((hmem g v).1 (hKg hv)).1
  have hKi : ∀ i : Fin g, ∃ m : ℝ, 0 < m ∧
      ∀ v ∈ K, m ≤ ‖planeCoord v - 3 * ((i : ℂ) + 1)‖ - 1 := fun i =>
    hK.exists_forall_le' (a := (0 : ℝ)) (by fun_prop)
      fun v hv => sub_pos.2 (((hmem g v).1 (hKg hv)).2.1 i)
  choose m hm hKm using hKi
  obtain ⟨m₁, hm₁, hK1⟩ := hK.exists_forall_le' (a := (0 : ℝ))
    (f := fun v => v 2) (by fun_prop) fun v hv => ((hmem g v).1 (hKg hv)).2.2.1
  obtain ⟨m₂, hm₂, hK2⟩ := hK.exists_forall_le' (a := (0 : ℝ))
    (f := fun v => 1 - v 2) (by fun_prop)
    fun v hv => sub_pos.2 ((hmem g v).1 (hKg hv)).2.2.2
  obtain ⟨ε, hε, he1, heC, he0, hei, hez, hez'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 30 ∧ ε * C < 1 ∧
      3 * ε < m₀ ∧ (∀ i, ε < m i) ∧ ε < m₁ ∧ ε < m₂ := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 30 ∧ ε * C < 1 ∧ 3 * ε < m₀ ∧ (∀ i, ε < m i) ∧
        ε < m₁ ∧ ε < m₂ :=
      eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds (by norm_num)).and
        (((tendsto_id.mul_const C).eventually (eventually_lt_nhds (by simp))).and
        (((tendsto_id.const_mul 3).eventually (eventually_lt_nhds (by simpa using hm₀))).and
        ((eventually_all.2 fun i => eventually_lt_nhds (hm i)).and
        ((eventually_lt_nhds hm₁).and (eventually_lt_nhds hm₂))))))
    obtain ⟨ε, hε, hε'⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨ε, hε, hε'⟩
  -- the profile of the holes
  set η : ℝ → ℝ := fun t => t + ε * B t with hηdef
  have hη : ContDiff ℝ ∞ η := contDiff_id.add (contDiff_const.mul B.contDiff)
  have hηd : ∀ t, 0 < deriv η t := fun t => by
    have h : HasDerivAt η (1 + ε * deriv (B : ℝ → ℝ) t) t :=
      (hasDerivAt_id t).add
        (((B.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) t).hasDerivAt.const_mul ε)
    rw [h.deriv]
    have h1 := hC t
    rw [Real.norm_eq_abs, abs_le] at h1
    nlinarith
  have hηfar : ∀ t : ℝ, 2 / 5 ≤ |t - 1| → η t = t := fun t ht => by
    have : B t = 0 := B.zero_of_le_dist (by rwa [Real.dist_eq])
    simp [hηdef, this]
  have hηlo : ∀ t ≤ (1 / 2 : ℝ), η t = t := fun t ht =>
    hηfar t (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hηhi : ∀ t : ℝ, 7 / 5 ≤ t → η t = t := fun t ht =>
    hηfar t (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hη1 : η 1 = 1 + ε := by
    have : B 1 = 1 := B.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp [hηdef, this]
  have hηm : StrictMono η := strictMono_of_deriv_pos hηd
  obtain ⟨H, hH, hH'⟩ := exists_holesDiffeomorph hη hηd (surjective_of_eqOn_affine hη.continuous
    (a := 1 / 2) (b := 7 / 5) (q := 0) one_pos hηlo fun t ht => by simp [hηhi t ht]) hηlo hηhi g
  -- the profile of the ring
  set R : ℝ := 3 * (g : ℝ) + 2
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := 3 * (g : ℝ) + 3 / 2 with hadef
  set b : ℝ := 3 * (g : ℝ) + 19 / 10 with hbdef
  set D : ℝ := 3 * ((g : ℝ) + n) + 2 - b + 1 with hDdef
  have hD : 1 ≤ D := by simp only [hDdef, hbdef]; linarith
  have hsl : 0 < ε / D := by positivity
  set f₁ : ℝ → ℝ := fun t => R - 2 * ε + ε * (t - b) / D with hf₁
  have hf₁d : ∀ t, HasDerivAt f₁ (ε / D) t := fun t => by
    exact (((((hasDerivAt_id t).sub_const b).const_mul ε).div_const D).const_add
      (R - 2 * ε)).congr_deriv (by ring)
  have hf₁m : StrictMono f₁ := strictMono_of_hasDerivAt_pos hf₁d fun _ => hsl
  obtain ⟨ρ, hρ, hρd, hρlo, hρhi⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := a) (b := b) (f₀ := id) (f₁ := f₁) (by simp only [hadef, hbdef]; linarith) isOpen_univ
    isOpen_univ (subset_univ _) (subset_univ _) contDiffOn_id
    (by fun_prop) (fun t _ => by simp) (fun t _ => by rw [(hf₁d t).deriv]; exact hsl)
    fun t ht => by
      have h1 : -ε ≤ ε * (t - b) / D := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [ht.1]
      simp only [id, hf₁, R]
      linarith [ht.2]
  have hρlo' : ∀ t ≤ a, ρ t = t := hρlo
  have hρm : StrictMono ρ := strictMono_of_deriv_pos hρd
  have ha0 : 0 < a := by simp only [hadef]; linarith
  have hρs : Surjective ρ := surjective_of_eqOn_affine hρ.continuous
    (a := a) (b := b) (p := ε / D) (q := R - 2 * ε - ε * b / D) hsl hρlo' fun t ht => by
      rw [hρhi t ht]; simp only [hf₁]; ring
  obtain ⟨R₀, hR₀⟩ := exists_radialDiffeomorph hρ hρd hρs ha0 hρlo' 0
  simp only [sub_zero, zero_add] at hR₀
  have hR₀id : ∀ z, ‖z‖ ≤ a → R₀ z = z := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hne
    · simpa using (hR₀ 0).1
    · rw [(hR₀ z).1, hρlo' _ hz, div_self (norm_ne_zero_iff.2 hne), one_smul]
  have hρb : ρ b = R - 2 * ε := by rw [hρhi b le_rfl]; simp [hf₁]
  have hρR : ρ (3 * ((g : ℝ) + n) + 3) = R - ε := by
    rw [hρhi _ (by simp only [hbdef]; linarith)]
    simp only [hf₁]
    rw [show ε * (3 * ((g : ℝ) + n) + 3 - b) / D = ε from by
      rw [div_eq_iff (by linarith)]; simp only [hDdef]; ring]
    ring
  -- the balls of the holes
  have hball : ∀ (i : Fin g) (z : ℂ), ‖z - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2 → ‖z‖ ≤ a := fun i z hz => by
    have hc : ‖(3 * ((i : ℂ) + 1) : ℂ)‖ = 3 * ((i : ℕ) + 1 : ℝ) := by
      rw [show (3 * ((i : ℂ) + 1) : ℂ) = ((3 * ((i : ℕ) + 1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have := norm_le_norm_sub_add z (3 * ((i : ℂ) + 1))
    simp only [hadef]
    linarith
  have hHid : ∀ z, (∀ i : Fin g, 3 / 2 ≤ ‖z - 3 * ((i : ℂ) + 1)‖) → H z = z := fun z hz =>
    hH' z fun i => by linarith [hz i]
  have hfar : ∀ z : ℂ, a ≤ ‖z‖ → ∀ i : Fin g, 3 / 2 ≤ ‖z - 3 * ((i : ℂ) + 1)‖ := fun z hz i => by
    by_contra h
    rw [not_le] at h
    have hc : ‖(3 * ((i : ℂ) + 1) : ℂ)‖ = 3 * ((i : ℕ) + 1 : ℝ) := by
      rw [show (3 * ((i : ℂ) + 1) : ℂ) = ((3 * ((i : ℕ) + 1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have := norm_le_norm_sub_add z (3 * ((i : ℂ) + 1))
    simp only [hadef] at hz
    linarith
  let Φ : ℂ ≃ₘ[ℝ] ℂ := R₀.trans H
  -- the map of space
  let F : (ℂ → ℂ) → (ℝ → ℝ) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun f h v => !₂[(f (planeCoord v)).re, (f (planeCoord v)).im, h (v 2)]
  have hFp : ∀ f h v, planeCoord (F f h v) = f (planeCoord v) ∧ F f h v 2 = h (v 2) := fun f h v =>
    ⟨by rw [planeCoord_apply]; apply Complex.ext <;> simp [F], by simp [F]⟩
  have hext : ∀ v w : EuclideanSpace ℝ (Fin 3), planeCoord v = planeCoord w → v 2 = w 2 → v = w :=
    fun v w h h2 => by
    rw [planeCoord_apply, planeCoord_apply] at h
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
    · exact h2
  have hFc : ∀ (f : ℂ → ℂ) (h : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ (F f h) := fun f h hf hh => by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.comp (hf.comp planeCoord.contDiff)
    · exact Complex.imCLM.contDiff.comp (hf.comp planeCoord.contDiff)
    · exact hh.comp (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  let ζ : ℝ → ℝ := fun t => ε + (1 - 2 * ε) * t
  let ζ' : ℝ → ℝ := fun t => (t - ε) / (1 - 2 * ε)
  have hε2 : (1 - 2 * ε) ≠ 0 := by linarith
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := F Φ ζ
      invFun := F Φ.symm ζ'
      left_inv := fun v => hext _ _ (by simp [hFp]) (by
        rw [(hFp _ _ _).2, (hFp _ _ _).2]
        simp only [ζ, ζ', add_sub_cancel_left, mul_div_cancel_left₀ _ hε2])
      right_inv := fun v => hext _ _ (by simp [hFp]) (by
        rw [(hFp _ _ _).2, (hFp _ _ _).2]
        simp only [ζ, ζ', mul_div_cancel₀ _ hε2, add_sub_cancel])
      contMDiff_toFun := (hFc _ _ Φ.contMDiff.contDiff (by fun_prop)).contMDiff
      contMDiff_invFun := (hFc _ _ Φ.symm.contMDiff.contDiff (by fun_prop)).contMDiff }
  have hψ : ∀ v, planeCoord (ψ v) = Φ (planeCoord v) ∧ ψ v 2 = ε + (1 - 2 * ε) * v 2 := fun v =>
    hFp Φ ζ v
  have hid : ∀ z, ‖z‖ ≤ a → (∀ i : Fin g, 3 / 2 ≤ ‖z - 3 * ((i : ℂ) + 1)‖) → Φ z = z :=
    fun z hz hz' => by
      show H (R₀ z) = z
      rw [hR₀id z hz, hHid z hz']
  refine ⟨ψ, Φ, ρ, ε, ?_, hψ, hε, he1, hρm, hρs, hρlo', hρR.trans_lt (by linarith),
    fun z hz => ?_, fun v hv hv' hv2 => ?_, fun y₀ hy₀ => ?_⟩
  · -- orientation
    intro v
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ (fun y _ => ψ.isLocalDiffeomorph y)
      (x₀ := 0) (mem_univ _) ?_ (mem_univ v)
    have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ψ y = F id ζ y := by
      have h0 : planeCoord (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero _
      have h1 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ‖planeCoord y‖ ≤ 1 :=
        (hplane.norm.tendsto' 0 0 (by simp)).eventually (eventually_le_nhds zero_lt_one)
      filter_upwards [h1] with y hy
      refine hext _ _ ?_ ((hψ y).2.trans (hFp id ζ y).2.symm)
      rw [(hψ y).1, (hFp id ζ y).1, id,
        hid _ (hy.trans (by simp only [hadef]; linarith)) fun i => ?_]
      have hc : ‖(3 * ((i : ℂ) + 1) : ℂ)‖ = 3 * ((i : ℕ) + 1 : ℝ) := by
        rw [show (3 * ((i : ℂ) + 1) : ℂ) = ((3 * ((i : ℕ) + 1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have := norm_sub_norm_le (3 * ((i : ℂ) + 1)) (planeCoord y)
      rw [norm_sub_rev] at this
      linarith
    refine (?_ : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (F id ζ) 0).congr_of_eventuallyEq (hev.mono fun y hy => hy.symm)
    let D₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 1, 1 - 2 * ε]))
    have hD₀ : F id ζ = fun y => D₀ y + !₂[0, 0, ε] := by
      funext y
      ext i
      fin_cases i
      all_goals simp [F, D₀, ζ, planeCoord_apply, Matrix.mulVec_diagonal, Matrix.toLpLin_apply]
      ring
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (D := D₀) ?_ ?_
    · rw [mfderiv_eq_fderiv, hD₀]
      exact (D₀.hasFDerivAt.add_const _).fderiv
    · have : LinearMap.det (D₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
          1 - 2 * ε := by
        simp [D₀, Fin.prod_univ_three]
      rw [this]
      linarith
  · have hu : a ≤ ‖R₀ z‖ := by
      rw [(hR₀ z).2, ← hρlo' a le_rfl]
      exact hρm.monotone hz
    show H (R₀ z) = _
    rw [hHid _ (hfar _ hu), (hR₀ z).1]
  · -- forwards
    rw [hmem, (hψ v).1, (hψ v).2]
    refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
    rotate_left
    rotate_left
    · nlinarith [hv2.1]
    · nlinarith [hv2.2]
    all_goals
      by_cases hin : ∃ i : Fin g, ‖R₀ (planeCoord v) - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2
    · obtain ⟨i, hi⟩ := hin
      have hb : ‖H (R₀ (planeCoord v)) - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2 := by
        rw [(hH i _ hi).1]
        exact (hηm.monotone hi).trans (hηhi _ (by norm_num)).le
      exact (hball i _ hb).trans_lt (by simp only [hadef]; linarith)
    · push Not at hin
      show ‖H (R₀ (planeCoord v))‖ < _
      rw [hHid _ fun i => (hin i).le, (hR₀ _).2]
      calc ρ ‖planeCoord v‖ < ρ (3 * ((g : ℝ) + n) + 3) := hρm (by linarith)
        _ = R - ε := hρR
        _ < _ := by simp only [R]; linarith
    · intro j
      show 1 < ‖H (R₀ (planeCoord v)) - _‖
      obtain ⟨i, hi⟩ := hin
      have hu : ‖planeCoord v‖ ≤ a := by
        refine hρm.le_iff_le.1 ?_
        rw [← (hR₀ _).2, hρlo' a le_rfl]
        exact hball i _ hi
      rw [hR₀id _ hu] at hi ⊢
      rcases eq_or_ne i j with rfl | hij
      · rw [(hH i _ hi).1]
        calc (1 : ℝ) < 1 + ε := by linarith
          _ = η 1 := hη1.symm
          _ ≤ η ‖planeCoord v - 3 * ((i : ℂ) + 1)‖ :=
            hηm.monotone (hv' i)
      · have hb : ‖H (planeCoord v) - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2 := by
          rw [(hH i _ hi).1]
          exact (hηm.monotone hi).trans (hηhi _ (by norm_num)).le
        have h3 := norm_centre_sub (Fin.val_ne_of_ne hij)
        have := norm_sub_le_norm_sub_add_norm_sub (3 * (((i : ℕ) : ℂ) + 1)) (H (planeCoord v))
          (3 * (((j : ℕ) : ℂ) + 1))
        rw [norm_sub_rev (3 * (((i : ℕ) : ℂ) + 1)) (H (planeCoord v))] at this
        linarith
    · intro j
      push Not at hin
      show 1 < ‖H (R₀ (planeCoord v)) - _‖
      rw [hHid _ fun i => (hin i).le]
      linarith [hin j]
  · -- backwards
    obtain ⟨v, hv, hy₀v⟩ : ∃ v, v ∈ K ∧ ψ.symm v = y₀ := ⟨_, hy₀, ψ.symm_apply_apply y₀⟩
    have hv0 := hK0 v hv
    have hv1 : ε < v 2 := hez.trans_le (hK1 v hv)
    have hv2 : v 2 < 1 - ε := by have := hK2 v hv; linarith
    rw [← hy₀v]
    set y := planeCoord (ψ.symm v) with hy
    have hyv : H (R₀ y) = planeCoord v := by
      have := (hψ (ψ.symm v)).1
      rw [ψ.apply_symm_apply] at this
      exact this.symm
    have hz : ψ.symm v 2 ∈ Ioo (0 : ℝ) 1 := by
      have h := (hψ (ψ.symm v)).2
      rw [ψ.apply_symm_apply] at h
      constructor <;> nlinarith
    rw [hmem]
    -- the point before the holes are widened
    have hu : ‖R₀ y‖ < ρ b ∧ ∀ i : Fin g, 1 < ‖R₀ y - 3 * ((i : ℂ) + 1)‖ := by
      by_cases hin : ∃ i : Fin g, ‖R₀ y - 3 * ((i : ℂ) + 1)‖ ≤ 3 / 2
      · obtain ⟨i, hi⟩ := hin
        refine ⟨(hball i _ hi).trans_lt ?_, fun j => ?_⟩
        · rw [← hρlo' a le_rfl]
          exact hρm (by simp only [hadef, hbdef]; linarith)
        · rcases eq_or_ne i j with rfl | hij
          · refine hηm.lt_iff_lt.1 ?_
            rw [hη1, ← (hH i _ hi).1, hyv]
            linarith [hei i, hKm i v hv]
          · have h3 := norm_centre_sub (Fin.val_ne_of_ne hij)
            have := norm_sub_le_norm_sub_add_norm_sub (3 * (((i : ℕ) : ℂ) + 1)) (R₀ y)
              (3 * (((j : ℕ) : ℂ) + 1))
            rw [norm_sub_rev (3 * (((i : ℕ) : ℂ) + 1)) (R₀ y)] at this
            linarith
      · push Not at hin
        refine ⟨?_, fun i => by linarith [hin i]⟩
        rw [← hHid _ fun i => (hin i).le, hyv, hρb]
        linarith
    have hyb : ‖y‖ < b := hρm.lt_iff_lt.1 ((hR₀ y).2 ▸ hu.1)
    refine ⟨⟨hyb.trans_le (by push_cast; simp only [hbdef]; linarith), fun i => ?_, hz⟩,
      by simpa only [hbdef] using hyb⟩
    obtain ⟨i, hi⟩ := i
    rcases lt_or_ge i g with hig | hig
    · by_cases hya : ‖y‖ ≤ a
      · have := hu.2 ⟨i, hig⟩
        rwa [hR₀id y hya] at this
      · have := hfar y (le_of_not_ge hya) ⟨i, hig⟩
        simp only at this ⊢
        linarith
    · have hc : ‖(3 * ((i : ℂ) + 1) : ℂ)‖ = 3 * ((i : ℝ) + 1) := by
        rw [show (3 * ((i : ℂ) + 1) : ℂ) = ((3 * ((i : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hi' : (g : ℝ) ≤ i := by exact_mod_cast hig
      have := norm_sub_norm_le (3 * ((i : ℂ) + 1)) y
      rw [norm_sub_rev] at this
      show 1 < ‖y - 3 * ((i : ℂ) + 1)‖
      simp only [hbdef] at hyb
      linarith

end GilmerMasbaum

end
