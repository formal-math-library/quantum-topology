/-
The coordinate of the pairs of points in terms of their sum and the square of half their
difference.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PairCoordinate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The pairs as a plane times a plane, locally

An unordered pair `η`, `s - η` of points of the plane, `η = s / 2 + t`, is the point `(s, t ^ 2)`.
Near a pair that avoids the poles the normalised coordinate is an analytic function `Φ` of this
point, also at a double pair, with non-zero derivative in the second variable.  So the coordinate
and the sum are analytic coordinates on the unordered pairs.

## Main results

* `FloerAnalysis.PairFunction.exists_pair_descent`: the analytic function.
* `FloerAnalysis.PairFunction.exists_pair_inverse`: with the sum it has an analytic local inverse.
-/

open Filter Topology PeriodPair

noncomputable section

namespace FloerAnalysis.PairFunction

variable {L : PeriodPair}

/-- The constant of the normalisation is analytic in the half of the sum. -/
theorem analyticAt_normalisation {s : ℂ} (hs : s ∉ L.lattice) :
    AnalyticAt ℂ
      (fun z => deriv L.derivWeierstrassP (z / 2) / (2 * L.derivWeierstrassP (z / 2))) s := by
  have ha : s / 2 + s / 2 ∉ L.lattice := by rwa [add_halves]
  have hd := L.analyticOnNhd_derivWeierstrassP _ (notMem_of_add_self ha)
  have hhalf : AnalyticAt ℂ (fun z : ℂ => z / 2) s := analyticAt_id.div_const
  exact (AnalyticAt.comp (g := deriv L.derivWeierstrassP) (f := fun z : ℂ => z / 2) (x := s)
      hd.deriv hhalf).div
    (analyticAt_const.mul
      (AnalyticAt.comp (g := L.derivWeierstrassP) (f := fun z : ℂ => z / 2) (x := s) hd hhalf))
    (mul_ne_zero two_ne_zero (derivWeierstrassP_ne_zero ha))

/-- Near a non-zero number there is an analytic square root with that value. -/
theorem exists_sqrt {t : ℂ} (ht : t ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r (t ^ 2) ∧ HasDerivAt r (t + t)⁻¹ (t ^ 2) ∧ r (t ^ 2) = t ∧
      ∀ᶠ z in 𝓝 t, r (z ^ 2) = z := by
  have h2 : t + t ≠ 0 := by simpa [← two_mul] using ht
  have hf : AnalyticAt ℂ (fun z : ℂ => z ^ 2) t := analyticAt_id.fun_pow 2
  have hd : deriv (fun z : ℂ => z ^ 2) t = t + t := by simp [two_mul]
  have hne : deriv (fun z : ℂ => z ^ 2) t ≠ 0 := hd ▸ h2
  have hs := hf.hasStrictDerivAt
  exact ⟨_, hf.analyticAt_localInverse hne, hd ▸ (hs.to_localInverse hne).hasDerivAt,
    HasStrictFDerivAt.localInverse_apply_image .., HasStrictFDerivAt.eventually_left_inverse ..⟩

/-- **The coordinate descends to the unordered pairs.**  At a pair off the poles, double or of two
points that differ by no period, it is an analytic function of the sum and the square of half the
difference, with non-zero derivative in the square. -/
theorem exists_pair_descent {s t : ℂ} (hs : s ∉ L.lattice) (h₁ : s / 2 + t ∉ L.lattice)
    (h₂ : t - s / 2 ∉ L.lattice) (ht : t = 0 ∨ t + t ∉ L.lattice) :
    ∃ Φ : ℂ × ℂ → ℂ, AnalyticAt ℂ Φ (s, t ^ 2) ∧
      (∀ᶠ p in 𝓝 (s, t), coordinate L p.1 (p.1 / 2 + p.2) = Φ (p.1, p.2 ^ 2)) ∧
      deriv (fun u => Φ (s, u)) (t ^ 2) ≠ 0 := by
  have ha : s / 2 + s / 2 ∉ L.lattice := by rwa [add_halves]
  set k : ℂ → ℂ := fun z => deriv L.derivWeierstrassP (z / 2) / (2 * L.derivWeierstrassP (z / 2))
    with hk
  have hcoord : ∀ p : ℂ × ℂ, coordinate L p.1 (p.1 / 2 + p.2) = value L (p.1 / 2) p.2 - k p.1 :=
    fun p => by simp [coordinate, hk]
  -- `Φ` is `Ψ` at the half of the sum, less the constant
  suffices h : ∃ Ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ Ψ (s / 2, t ^ 2) ∧
      (∀ᶠ p in 𝓝 (s / 2, t), value L p.1 p.2 = Ψ (p.1, p.2 ^ 2)) ∧
      deriv (fun u => Ψ (s / 2, u)) (t ^ 2) ≠ 0 by
    obtain ⟨Ψ, hΨ, hev, hd⟩ := h
    have hK : AnalyticAt ℂ (fun p : ℂ × ℂ => k p.1) (s, t ^ 2) :=
      AnalyticAt.comp (g := k) (f := fun p : ℂ × ℂ => p.1) (analyticAt_normalisation hs)
        analyticAt_fst
    refine ⟨fun p => Ψ (p.1 / 2, p.2) - k p.1,
      (AnalyticAt.comp (g := Ψ) (f := fun p : ℂ × ℂ => (p.1 / 2, p.2)) hΨ
        (analyticAt_fst.div_const.prod analyticAt_snd)).sub hK, ?_, ?_⟩
    · have ht' : Tendsto (fun p : ℂ × ℂ => (p.1 / 2, p.2)) (𝓝 (s, t)) (𝓝 (s / 2, t)) :=
        ((continuous_fst.div_const 2).prodMk continuous_snd).tendsto' _ _ rfl
      filter_upwards [ht'.eventually hev] with p hp
      rw [hcoord, hp]
    · simpa [deriv_sub_const] using hd
  rcases ht with rfl | ht
  · obtain ⟨Ψ, hΨ, hev, hd⟩ := exists_descent (L := L) (w₀ := 0) ha (by simp)
    exact ⟨Ψ, by simpa using hΨ, by simpa using hev, by simpa using hd⟩
  · have ht0 : t ≠ 0 := fun h => ht (by simp [h, zero_mem])
    obtain ⟨r, hr, hr', hrt, hinv⟩ := exists_sqrt ht0
    have h₂' : t + s / 2 ∉ L.lattice := by rwa [add_comm]
    have hv : AnalyticAt ℂ (fun p : ℂ × ℂ => value L p.1 p.2) (s / 2, r (t ^ 2)) := by
      rw [hrt]; exact analyticAt ha h₂ h₂'
    refine ⟨fun p => value L p.1 (r p.2),
      AnalyticAt.comp (g := fun p : ℂ × ℂ => value L p.1 p.2)
        (f := fun p : ℂ × ℂ => (p.1, r p.2)) hv
        (analyticAt_fst.prod (AnalyticAt.comp (g := r) (f := fun p : ℂ × ℂ => p.2) hr
          analyticAt_snd)), ?_, ?_⟩
    · filter_upwards [continuousAt_snd.tendsto.eventually hinv] with p hp
      show value L p.1 p.2 = value L p.1 (r (p.2 ^ 2))
      rw [hp]
    · have hd' : HasDerivAt (fun v => value L (s / 2) v)
          (deriv (fun v => value L (s / 2) v) t) (r (t ^ 2)) := by
        rw [hrt]
        exact (hasDerivAt ha (notMem_of_add_self ht) h₂ h₂').differentiableAt.hasDerivAt
      show deriv ((fun v => value L (s / 2) v) ∘ r) (t ^ 2) ≠ 0
      rw [(hd'.comp (t ^ 2) hr').deriv]
      exact mul_ne_zero (deriv_ne_zero ha ht h₂ h₂')
        (inv_ne_zero fun h => ht0 (by linear_combination h / 2))

/-- **The coordinate and the sum are coordinates on the unordered pairs**: with `Φ` the function of
`exists_pair_descent`, the map `(s, u) ↦ (Φ (s, u), s)` has an analytic local inverse. -/
theorem exists_pair_inverse {Φ : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hΦ : AnalyticAt ℂ Φ q)
    (hd : deriv (fun u => Φ (q.1, u)) q.2 ≠ 0) :
    ∃ K : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ K (Φ q, q.1) ∧
      (∀ᶠ p in 𝓝 q, K (Φ p, p.1) = p) ∧
      ∀ᶠ r in 𝓝 (Φ q, q.1), (Φ (K r), (K r).1) = r := by
  set F : ℂ × ℂ → ℂ × ℂ := fun p => (Φ p, p.1) with hF
  set A : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    (fderiv ℂ Φ q).prod (ContinuousLinearMap.fst ℂ ℂ ℂ) with hA
  have hFd : HasStrictFDerivAt F A q :=
    hΦ.hasStrictFDerivAt.prodMk (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt
  have hsnd : fderiv ℂ Φ q (0, 1) ≠ 0 := by
    have h := (hΦ.differentiableAt.hasFDerivAt).comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    rw [Function.comp_def, show (fun x => Φ (q.1, id x)) = fun u => Φ (q.1, u) from rfl] at h
    rw [← h.deriv]
    exact hd
  have hinj : LinearMap.ker A.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    obtain ⟨h1, h2⟩ : fderiv ℂ Φ q v = 0 ∧ v.1 = 0 := by
      simpa [hA] using hv
    have hv' : v = v.2 • ((0, 1) : ℂ × ℂ) := Prod.ext (by simpa using h2) (by simp)
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at h1
    rw [hv', h1.resolve_right hsnd, zero_smul]
  let e : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap (LinearMap.ker_eq_bot.1 hinj)).toContinuousLinearEquiv
  have he : HasStrictFDerivAt F (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) q :=
    hFd.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  refine ⟨he.localInverse F e q, ?_, he.eventually_left_inverse, he.eventually_right_inverse⟩
  obtain ⟨P, hP⟩ := hΦ.prod analyticAt_fst
  refine ((he.toOpenPartialHomeomorph F).hasFPowerSeriesAt_symm
    he.mem_toOpenPartialHomeomorph_source hP (i := e) ?_).analyticAt
  have h1 := hP.hasStrictFDerivAt.hasFDerivAt.unique he.hasFDerivAt
  rw [← h1, LinearIsometryEquiv.symm_apply_apply]

end FloerAnalysis.PairFunction
