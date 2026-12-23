/-
Coordinates for almost complex structures in real dimension four in which a family of planes is
complex.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.DiscFamily
import Canon.Lemmas.EmbeddedContact.ManyValued.HolomorphicDiscs
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Fibred boxes

A closed set of dimension two in a real four-dimensional space with an almost complex structure has
small coordinates `(x, z)` near each point in which the planes `{x} × ℂ` are complex lines and meet
the set in a disc only.

## Main results

* `EmbeddedContact.exists_fibredBox`: this statement.
-/

open Complex Metric Set
open ContinuousLinearMap (inl fst snd)
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- **Fibred boxes**: coordinates near a point of a set of dimension two in which the planes
`{x} × ℂ` are complex lines and meet the set in a disc only. -/
theorem exists_fibredBox (hJ : ContDiffOn ℝ ∞ J (ball 0 1))
    (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ u, J p (J p u) = -u) (h0 : ∀ u, J 0 u = I • u)
    {Z : Set (ℂ × ℂ)} (hZ : IsClosed Z) {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ s, 0 < s → s < 1 → ∃ S : Finset (ℂ × ℂ), S.card ≤ C / s ^ 2 ∧
      Z ∩ ball 0 1 ⊆ ⋃ p ∈ S, ball p s) :
    ∃ (R : ℝ) (Ψ : ℂ × ℂ → ℂ × ℂ) (J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), 1 < R ∧ Ψ 0 = 0 ∧
      ContDiffOn ℝ ∞ Ψ (ball 0 3 ×ˢ ball 0 R) ∧ InjOn Ψ (ball 0 3 ×ˢ ball 0 R) ∧
      ContDiffOn ℝ ∞ J' (ball 0 3 ×ˢ ball 0 R) ∧ IsNearlyStandard J' 1 (ball 0 3 ×ˢ ball 0 R) ∧
      ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) R, ‖Ψ p‖ < δ ∧ (fderiv ℝ Ψ p).IsInvertible ∧
        (∀ z, J' p (0, z) = (0, I * z)) ∧ (∀ u, ‖J' p u - I • u‖ ≤ ‖u‖ / 9) ∧
        (∀ u, fderiv ℝ Ψ p (J' p u) = J (Ψ p) (fderiv ℝ Ψ p u)) ∧ (1 ≤ ‖p.2‖ → Ψ p ∉ Z) := by
  obtain ⟨r, hr, G, hG, hGm, hG'⟩ := exists_holomorphicDiscs hJ h0
  have h : IsDiscFamily J r G := ⟨hr, hG, hGm, fun x ζ hx hζ => (hG' x ζ hx hζ).1,
    fun x ζ hx hζ => (hG' x ζ hx hζ).2.1, fun x ζ z hx hζ hz => (hG' x ζ hx hζ).2.2 z hz⟩
  obtain ⟨s, hs, hsr, K, hK, hloc, hlip, hinj⟩ := h.exists_radius hJ h2 h0 hδ
  obtain ⟨ζ, ρ, hζ, hρ, hρε, hcirc⟩ := h.exists_circle h2 h0
    (mod_cast HausdorffDimension.dimH_le_of_forall_exists_finset hC)
    (lt_min (by positivity : 0 < s / 3) (inv_pos.2 hK))
  have hζs := hζ.trans_le (min_le_left _ _)
  have hρs := hρε.trans_le (min_le_left _ _)
  have hρK := hρε.trans_le (min_le_right _ _)
  -- the discs near the chosen one leave the set near the chosen circle
  obtain ⟨η, hη, hfar⟩ : ∃ η > 0, ∀ (x : ℂ) (a : ℝ), ‖x‖ < η → |a - 1| < η → ∀ z : ℂ, ‖z‖ = 1 →
      G (x, ζ, (a * ρ) • z) ∉ Z := by
    have h3 : ∀ᶠ y : ℂ × ℝ in 𝓝 (0, 1), ∀ z ∈ sphere (0 : ℂ) 1, G (y.1, ζ, (y.2 * ρ) • z) ∉ Z := by
      refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
      have hz' : ‖((1 : ℝ) * ρ) • z‖ = ρ := by
        rw [one_mul, norm_smul, mem_sphere_zero_iff_norm.1 hz, mul_one, Real.norm_of_nonneg hρ.le]
      have h4 : ContinuousAt G (0, ζ, ((1 : ℝ) * ρ) • z) := (h.contDiffAt (max_lt
        (by rw [norm_zero]; exact hr) (max_lt (by linarith) (by rw [hz']; linarith)))).continuousAt
      have h5 : Continuous fun y : (ℂ × ℝ) × ℂ => (y.1.1, ζ, (y.1.2 * ρ) • y.2) := by fun_prop
      exact (ContinuousAt.comp (f := fun y : (ℂ × ℝ) × ℂ => (y.1.1, ζ, (y.1.2 * ρ) • y.2))
        (x := ((0, 1), z)) h4 h5.continuousAt).eventually (hZ.isOpen_compl.mem_nhds (hcirc _ hz'))
    obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    refine ⟨η, hη, fun x a hx ha z hz => h4 (x, a) ?_ z (mem_sphere_zero_iff_norm.2 hz)⟩
    rw [mem_ball, Prod.dist_eq, dist_zero_right]
    exact max_lt hx ha
  -- the coordinates
  set l := min ρ (η / 4) with hl
  have hl0 : 0 < l := lt_min hρ (by positivity)
  have hlρ : l ≤ ρ := min_le_left _ _
  have hlη : l ≤ η / 4 := min_le_right _ _
  have hR : 0 < min 1 (η / 2) := lt_min one_pos (half_pos hη)
  let c : ℂ × ℂ → ℂ × ℂ × ℂ := fun p => (l • p.1, ζ, ρ • p.2)
  have hcs : ContDiff ℝ ∞ c := by fun_prop
  have hc : MapsTo c (ball 0 3 ×ˢ ball 0 (1 + min 1 (η / 2))) (ball 0 s) := fun p hp => by
    have h1 := mem_ball_zero_iff.1 hp.1
    have h2 := mem_ball_zero_iff.1 hp.2
    have h3 := min_le_left 1 (η / 2)
    rw [mem_ball_zero_iff]
    refine max_lt ?_ (max_lt (by linarith) ?_)
    · rw [norm_smul, Real.norm_of_nonneg hl0.le]
      nlinarith
    · rw [norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith
  have hcr : ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) (1 + min 1 (η / 2)), ‖c p‖ < r := fun p hp =>
    (mem_ball_zero_iff.1 (hc hp)).trans_le hsr
  let S : ℂ × ℂ →L[ℝ] ℂ × ℂ := (l • fst ℝ ℂ ℂ).prod (ρ • snd ℝ ℂ ℂ)
  have hS : S.IsInvertible :=
    .of_inverse (g := (l⁻¹ • fst ℝ ℂ ℂ).prod (ρ⁻¹ • snd ℝ ℂ ℂ))
      (ContinuousLinearMap.ext fun x => Prod.ext (smul_inv_smul₀ hl0.ne' _)
        (smul_inv_smul₀ hρ.ne' _))
      (ContinuousLinearMap.ext fun x => Prod.ext (inv_smul_smul₀ hl0.ne' _)
        (inv_smul_smul₀ hρ.ne' _))
  let B : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun p => discStructure J G (c p)
  let m : ℂ × ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.lsmul ℝ ℂ I
  let J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun p =>
    m + ((fst ℝ ℂ ℂ).prod ((l / ρ) • snd ℝ ℂ ℂ)) ∘L (B p - m) ∘L (inl ℝ ℂ ℂ ∘L fst ℝ ℂ ℂ)
  have hJ' : ∀ p u, J' p u = ((B p (u.1, 0)).1, I * u.2 + (l / ρ) • (B p (u.1, 0)).2) :=
    fun p u => by
    refine Prod.ext ?_ ?_
    · show I * u.1 + ((B p (u.1, 0)).1 - I * u.1) = _
      ring
    · show I * u.2 + (l / ρ) • ((B p (u.1, 0)).2 - I * 0) = _
      rw [mul_zero, sub_zero]
  have hcd : ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) (1 + min 1 (η / 2)),
      fderiv ℝ (fun p => G (c p)) p = discDeriv G (c p) ∘L S := fun p hp => by
    have h3 : HasFDerivAt c ((l • fst ℝ ℂ ℂ).prod ((0 : ℂ × ℂ →L[ℝ] ℂ).prod (ρ • snd ℝ ℂ ℂ))) p :=
      (hasFDerivAt_fst.const_smul l).prodMk ((hasFDerivAt_const _ _).prodMk
        (hasFDerivAt_snd.const_smul ρ))
    exact ((h.hasFDerivAt (hcr p hp)).comp p h3).fderiv
  have hSJ : ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) (1 + min 1 (η / 2)), ∀ u,
      S (J' p u) = B p (S u) := fun p hp u => by
    have h3 := h.discStructure_apply_right h2 (hcr p hp) (hloc _ (hc hp)).2.1 (ρ • u.2)
    have h4 : S u = l • (u.1, 0) + (0, ρ • u.2) := Prod.ext (by simp [S]) (by simp [S])
    rw [h4, map_add, map_smul, h3, hJ']
    refine Prod.ext ?_ ?_
    · simp [S]
    · show ρ • (I * u.2 + (l / ρ) • (B p (u.1, 0)).2) = l • (B p (u.1, 0)).2 + I * ρ • u.2
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hρ.ne', add_comm, mul_smul_comm]
  have hint : ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) (1 + min 1 (η / 2)), ∀ u,
      fderiv ℝ (fun p => G (c p)) p (J' p u) =
        J (G (c p)) (fderiv ℝ (fun p => G (c p)) p u) := fun p hp u => by
    rw [hcd p hp, ContinuousLinearMap.comp_apply, hSJ p hp, ContinuousLinearMap.comp_apply]
    exact (hloc _ (hc hp)).2.1.self_apply_inverse _
  have hinv : ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) (1 + min 1 (η / 2)),
      (fderiv ℝ (fun p => G (c p)) p).IsInvertible := fun p hp => by
    rw [hcd p hp]
    exact (hloc _ (hc hp)).2.1.comp hS
  have hle : ∀ x : ℂ, ‖(l / ρ) • x‖ ≤ ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg x) ((div_le_one hρ).2 hlρ)
  have hnear : ∀ p ∈ ball (0 : ℂ) 3 ×ˢ ball (0 : ℂ) (1 + min 1 (η / 2)), ∀ u,
      ‖J' p u - I • u‖ ≤ ‖u‖ / 9 := fun p hp u => by
    have h3 := ((hloc _ (hc hp)).2.2 (u.1, 0)).trans (div_le_div_of_nonneg_right
      (show ‖(u.1, (0 : ℂ))‖ ≤ ‖u‖ by simpa using norm_fst_le u) (by norm_num))
    have h4 : ‖(B p (u.1, 0)).1 - I * u.1‖ ≤ ‖u‖ / 9 := (norm_fst_le _).trans h3
    have h5 : ‖(B p (u.1, 0)).2 - I * 0‖ ≤ ‖u‖ / 9 := (norm_snd_le _).trans h3
    rw [mul_zero, sub_zero] at h5
    rw [hJ', Prod.norm_def]
    refine max_le h4 ?_
    rw [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, add_sub_cancel_left]
    exact (hle _).trans h5
  refine ⟨1 + min 1 (η / 2), fun p => G (c p), J', by linarith, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩,
    fun p hp => ⟨?_, hinv p hp, ?_, hnear p hp, hint p hp, ?_⟩⟩
  · have h3 : c 0 = (0, ζ, 0) := Prod.ext (smul_zero _) (Prod.ext rfl (smul_zero _))
    exact (congrArg G h3).trans (h.apply_zero 0 ζ (by rwa [norm_zero]) (by linarith))
  · exact hG.comp hcs.contDiffOn fun p hp => mem_ball_zero_iff.2 (hcr p hp)
  · intro p hp q hq hpq
    have h3 := hinj _ (hc hp) _ (hc hq) rfl hpq
    exact Prod.ext (smul_right_injective ℂ hl0.ne' (congrArg Prod.fst h3))
      (smul_right_injective ℂ hρ.ne' (congrArg (fun x => x.2.2) h3))
  · intro p hp
    have h3 : ContDiffAt ℝ ∞ B p := (h.contDiffAt_discStructure hJ (hcr p hp)
      (hloc _ (hc hp)).2.1).comp p hcs.contDiffAt
    exact (contDiffAt_const.add (contDiffAt_const.clm_comp ((h3.sub contDiffAt_const).clm_comp
      contDiffAt_const))).contDiffWithinAt
  · intro p hp u
    refine (hinv p hp).injective ?_
    rw [hint p hp, hint p hp, h2 _ (hGm (mem_ball_zero_iff.2 (hcr p hp))), map_neg]
  · exact fun p hp u => (hnear p hp u).trans
      (div_le_div_of_nonneg_left (norm_nonneg u) (by norm_num) (by norm_num))
  · intro p q hp hq
    have h3 : K * ‖c p - c q‖ ≤ ‖p - q‖ := by
      have h4 : ‖c p - c q‖ ≤ ρ * ‖p - q‖ := by
        refine max_le ?_ (max_le ?_ ?_)
        · show ‖l • p.1 - l • q.1‖ ≤ _
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl0.le]
          exact mul_le_mul hlρ (norm_fst_le (p - q)) (norm_nonneg _) hρ.le
        · show ‖ζ - ζ‖ ≤ _
          rw [sub_self, norm_zero]
          positivity
        · show ‖ρ • p.2 - ρ • q.2‖ ≤ _
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le]
          exact mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) hρ.le
      refine (mul_le_mul_of_nonneg_left h4 hK.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) ((le_inv_mul_iff₀ hK).1 (by simpa using hρK.le))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h4 := ((B p - B q).le_of_opNorm_le ((hlip _ (hc hp) _ (hc hq)).trans h3)
      (u.1, 0)).trans (mul_le_mul_of_nonneg_left (show ‖(u.1, (0 : ℂ))‖ ≤ ‖u‖ by
        simpa using norm_fst_le u) (norm_nonneg _))
    rw [one_mul, sub_apply, hJ', hJ', Prod.mk_sub_mk, add_sub_add_left_eq_sub, ← smul_sub]
    exact max_le ((norm_fst_le ((B p - B q) (u.1, 0))).trans h4)
      ((hle _).trans ((norm_snd_le ((B p - B q) (u.1, 0))).trans h4))
  · exact (hloc _ (hc hp)).1
  · intro z
    rw [hJ', show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, map_zero]
    simp
  · intro hp1
    have h3 : 0 < ‖p.2‖ := by linarith
    have h4 := hfar (l • p.1) ‖p.2‖ (by
      rw [norm_smul, Real.norm_of_nonneg hl0.le]
      nlinarith [mem_ball_zero_iff.1 hp.1]) (by
      rw [abs_of_nonneg (by linarith)]
      linarith [mem_ball_zero_iff.1 hp.2, min_le_right 1 (η / 2)]) (‖p.2‖⁻¹ • p.2) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne'])
    rwa [smul_smul, mul_comm ‖p.2‖, mul_assoc, mul_inv_cancel₀ h3.ne', mul_one] at h4

end EmbeddedContact
