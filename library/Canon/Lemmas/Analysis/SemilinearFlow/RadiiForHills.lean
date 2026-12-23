/-
Radii replace a hill in the equation of a flow.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GrowingTerm
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyMaps
import Canon.Lemmas.Analysis.SemilinearFlow.RadialFlow

/-!
# Radii replace a hill

The solutions of an equation with a hill whose radii stay on the hill solve the equation without
the hill, up to a small term: a map of paths, given by the radii of the paths with the same rates.

## Main results

* `SemilinearFlow.IsRadialFlow.isRadiusOn`: the radii of the solutions.
* `SemilinearFlow.IsRadialFlow.exists_replacesTerm_of_radii`: the map of paths.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

private theorem eq_zero_of_hasDerivAt_neg {u : ℝ → ℝ} {B : ℝ} (h : ∀ t, HasDerivAt u (-u t) t)
    (hB : ∀ t, |u t| ≤ B) (t : ℝ) : u t = 0 := by
  have key {u : ℝ → ℝ} (h : ∀ t, HasDerivAt u (-u t) t) (hB : ∀ t, |u t| ≤ B) : u t ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε => by
      rw [zero_add]
      exact le_of_forall_le_neg hε h (fun t => (le_abs_self _).trans (hB t))
        (fun t ht => neg_le_neg ht.le) t
  exact le_antisymm (key h hB) (neg_nonpos.1 (key (u := fun t => -u t) (fun t => (h t).neg)
    fun t => by rw [abs_neg]; exact hB t))

/-- Solutions of a linear scalar equation keep their sign. -/
private theorem pos_of_hasDerivAt_mul {a u : ℝ → ℝ} (ha : Continuous a)
    (hu : ∀ t, HasDerivAt u (a t * u t) t) {t₀ : ℝ} (h0 : 0 < u t₀) (t : ℝ) : 0 < u t := by
  have hA (t : ℝ) : HasDerivAt (fun t => ∫ s in t₀..t, a s) (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have h1 (t : ℝ) : HasDerivAt (fun t => u t * Real.exp (-∫ s in t₀..t, a s)) 0 t :=
    ((hu t).mul (hA t).neg.exp).congr_deriv (by ring)
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t t₀
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h2
  exact pos_of_mul_pos_left (h2 ▸ h0) (Real.exp_pos _).le

variable {ι H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H}
  {U : Set H} {N : P → H → H} {Λ : P → H → ℝ} {ρ : H → ℝ} {E : H → H}
  (h : IsRadialFlow b lam J U N Λ ρ E) {k : ℝ → ℝ}
include h

/-- **The radii of the solutions** of an equation with a hill. -/
theorem IsRadialFlow.isRadiusOn (hk : Continuous k) {p : P × ℝ} {z : ℝ → H} (hz : Continuous z)
    (hzU : ∀ t, z t ∈ U) {g : ℝ → ℝ} (hg : Continuous g)
    (hs : IsSolution b lam (fun t => -(hillTerm N ρ E k p (z t) + g t • J (z t))) z) {t₀ : ℝ}
    (h0 : 0 < ρ (z t₀)) :
    IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ fun t => ρ (z t) := by
  have hc := h.contDiffOn.continuousOn.comp_continuous (f := fun t => (p.1, z t)) (by fun_prop)
    fun t => ⟨mem_univ _, hzU t⟩
  have hc1 : Continuous fun t => Λ p.1 (z t) := hc.snd.fst
  have hc2 : Continuous fun t => ρ (z t) := hc.snd.snd.fst
  have hc3 : Continuous fun t => k (ρ (z t) ^ 2 / p.2 ^ 2) := hk.comp ((hc2.pow 2).div_const _)
  have h1 (t : ℝ) : HasDerivAt (fun t => ρ (z t))
      (-(Λ p.1 (z t) + k (ρ (z t) ^ 2 / p.2 ^ 2)) * ρ (z t)) t :=
    (h.hasDerivAt p.1 (hc3.mul hc2) hg hz hzU hs t).congr_deriv (by simp only [Pi.mul_apply]; ring)
  exact ⟨fun t _ => pos_of_hasDerivAt_mul (hc1.add hc3).neg h1 h0 t,
    fun t _ => (h1 t).hasDerivWithinAt⟩

/-- **Radii replace a hill.**  If all paths near `y` in a compact set have just one radius with the
property `G`, and if it is small and depends on the path in a Lipschitz way, then a map of paths
replaces the hill for the solutions whose radii have this property. -/
theorem IsRadialFlow.exists_replacesTerm_of_radii (hk : ContDiff ℝ ∞ k) (h1 : ∀ x, 1 ≤ x → k x = 0)
    {y : ℝ →ᵇ H} {K : Set H} (hK : IsCompact K) (hKU : K ⊆ U) (hy : ∀ t, y t ∈ K)
    {G : ℝ → (ℝ → ℝ) → Prop} {s C : ℝ} (hs : 0 < s)
    (hG : ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall y s,
      (∃ r, IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ r ∧ G p.2 r) ∧
      ∀ z' ∈ closedBall y s, ∀ r r', IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ r → G p.2 r →
        IsRadiusOn k p.2 (fun t => Λ p.1 (z' t)) univ r' → G p.2 r' → ∀ t, r t ≤ C * p.2 ∧
          |r t - r' t| ≤ C * p.2 * ‖z - z'‖ ∧
          |(Λ p.1 (z t) + k (r t ^ 2 / p.2 ^ 2)) * r t -
            (Λ p.1 (z' t) + k (r' t ^ 2 / p.2 ^ 2)) * r' t| ≤ C * p.2 * ‖z - z'‖) :
    ∃ r > 0, r ≤ s ∧ ∃ M, ReplacesTerm b lam J (innerTerm N Λ ρ E 0) y (𝓝 0 ×ˢ 𝓝[>] 0)
      (hillTerm N ρ E k) (fun p z => (∀ t, 0 < ρ (z t)) ∧ G p.2 fun t => ρ (z t)) r M := by
  -- the radii
  obtain ⟨R, hR⟩ : ∃ R : P × ℝ → (ℝ →ᵇ H) → ℝ → ℝ, ∀ p z,
      (∃ r, IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ r ∧ G p.2 r) →
      IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ (R p z) ∧ G p.2 (R p z) :=
    ⟨fun p z => Classical.epsilon fun r => IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ r ∧ G p.2 r,
      fun _ _ => Classical.epsilon_spec⟩
  set β : P × ℝ → (ℝ →ᵇ H) → ℝ → ℝ := fun p z t =>
    (Λ p.1 (z t) + k (R p z t ^ 2 / p.2 ^ 2)) * R p z t - R p z t with hβ
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, 0 ≤ x → |k x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hk.continuous.continuousOn
    refine ⟨max B 0, fun x hx => ?_⟩
    rcases le_total x 1 with h2 | h2
    · exact (hB x ⟨hx, h2⟩).trans (le_max_left _ _)
    · rw [h1 x h2, abs_zero]
      exact le_max_right _ _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  obtain ⟨r₀, hr₀, C₀, hC₀, hrU, hF⟩ := exists_forall_norm_sub_le h.isOpen h.contDiffOn hK hKU hy
  have hball {r : ℝ} (hr : r ≤ min r₀ s) {z : ℝ →ᵇ H} (hz : z ∈ closedBall y r) :
      z ∈ closedBall y s ∧ ∀ t, z t ∈ closedBall (y t) r₀ :=
    ⟨closedBall_subset_closedBall (hr.trans (min_le_right _ _)) hz, fun t =>
      (z.dist_coe_le_dist t).trans ((mem_closedBall.1 hz).trans (hr.trans (min_le_left _ _)))⟩
  have hfst : Tendsto Prod.fst (𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_fst
  have hsmall := eventually_norm_le_and_pos (P := P) hr₀
  -- what is continuous along a path
  have hcont {p : P × ℝ} {z : ℝ →ᵇ H} (hz : ∀ t, z t ∈ closedBall (y t) r₀)
      (h2 : IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ (R p z)) :
      Continuous (fun t => ρ (z t)) ∧ Continuous (fun t => Λ p.1 (z t)) ∧ Continuous (β p z) := by
    have h3 := h.contDiffOn.continuousOn.comp_continuous (f := fun t => (p.1, z t)) (by fun_prop)
      fun t => ⟨mem_univ _, hrU t (hz t)⟩
    have h4 : Continuous (R p z) := continuous_iff_continuousAt.2 fun t =>
      ((h2.hasDerivWithinAt t (mem_univ t)).hasDerivAt univ_mem).continuousAt
    exact ⟨h3.snd.snd.fst, h3.snd.fst, ((h3.snd.fst.add (hk.continuous.comp
      ((h4.pow 2).div_const _))).mul h4).sub h4⟩
  -- the coefficient is small
  have hβle (η : ℝ) (hη : 0 < η) : ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ),
      ∀ z ∈ closedBall y (min r₀ s), Continuous (β p z) ∧ ∀ z' ∈ closedBall y (min r₀ s), ∀ t,
        |β p z t| ≤ η ∧ |β p z t - β p z' t| ≤ η * ‖z - z'‖ := by
    have hlim : ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), (C₀ + B + 2) * (C * p.2) ≤ η := by
      have h2 : Continuous fun δ => (C₀ + B + 2) * (C * δ) := by fun_prop
      exact tendsto_snd.eventually (nhdsWithin_le_nhds
        ((h2.tendsto' 0 0 (by simp)).eventually_le_const hη))
    filter_upwards [hsmall, hG, hlim] with p hp hG hlim z hz
    obtain ⟨h2, h3⟩ := hR p z (hG z (hball le_rfl hz).1).1
    refine ⟨(hcont (hball le_rfl hz).2 h2).2.2, fun z' hz' t => ?_⟩
    obtain ⟨h2', h3'⟩ := hR p z' (hG z' (hball le_rfl hz').1).1
    obtain ⟨h4, h5, h6⟩ := (hG z (hball le_rfl hz).1).2 z' (hball le_rfl hz').1 _ _ h2 h3 h2' h3' t
    have h7 := h2.pos t (mem_univ t)
    have h8 : |Λ p.1 (z t)| ≤ C₀ := (norm_fst_le _).trans ((norm_snd_le _).trans
      (hF p.1 hp.1 t (z t) ((hball le_rfl hz).2 t) (z t) ((hball le_rfl hz).2 t)).1)
    have h9 := hB (R p z t ^ 2 / p.2 ^ 2) (by positivity)
    have hC : 0 ≤ C * p.2 := h7.le.trans h4
    constructor
    · have h10 : |Λ p.1 (z t) + k (R p z t ^ 2 / p.2 ^ 2)| * R p z t ≤ (C₀ + B) * (C * p.2) :=
        mul_le_mul ((abs_add_le _ _).trans (add_le_add h8 h9)) h4 h7.le (by positivity)
      refine (abs_sub _ _).trans (le_trans ?_ hlim)
      rw [abs_mul, abs_of_pos h7]
      linarith
    · have h10 : β p z t - β p z' t = (Λ p.1 (z t) + k (R p z t ^ 2 / p.2 ^ 2)) * R p z t -
          (Λ p.1 (z' t) + k (R p z' t ^ 2 / p.2 ^ 2)) * R p z' t - (R p z t - R p z' t) := by
        simp only [hβ]
        ring
      have h11 : 0 ≤ (C₀ + B) * (C * p.2 * ‖z - z'‖) := by positivity
      rw [h10]
      exact (abs_sub _ _).trans (le_trans (by linarith)
        (mul_le_mul_of_nonneg_right hlim (norm_nonneg (z - z'))))
  obtain ⟨r, hr, hrs, hrU', M, hval, hM⟩ := exists_map_add_smul h.isOpen (I := innerTerm N Λ ρ E)
    (E := E) (ContDiff.comp_contDiffOn (g := fun q : H × ℝ × ℝ × H =>
      (q.1 + ((1 - q.2.1) * q.2.2.1) • q.2.2.2, q.2.2.2)) (by fun_prop) h.contDiffOn) hK hKU hy hfst
    (lt_min hr₀ hs) hβle
  refine ⟨r, hr, hrs.trans (min_le_right _ _), M, hr, hM, ?_⟩
  filter_upwards [hsmall, hG, hval] with p hp hG hval z hz g hg
  obtain ⟨hzs, hzr⟩ := hball hrs hz
  obtain ⟨h2, h3⟩ := hR p z (hG z hzs).1
  have hzU := hrU' z hz
  obtain ⟨hc1, hc2, hc3⟩ := hcont hzr h2
  constructor
  · intro hs
    have h4 (t : ℝ) : M p z t = N p.1 (z t) +
        ((1 - Λ p.1 (z t)) * ρ (z t) + β p z t) • E (z t) := by
      rw [hval z hz, innerTerm, add_smul, add_assoc]
    simp only [h4] at hs
    have h5 := h.hasDerivAt p.1 (f := fun t => (1 - Λ p.1 (z t)) * ρ (z t) + β p z t)
      (((continuous_const.sub hc2).mul hc1).add hc3) hg z.continuous hzU hs
    have h6 (t : ℝ) : ρ (z t) = R p z t := by
      refine sub_eq_zero.1 (eq_zero_of_hasDerivAt_neg (u := fun t => ρ (z t) - R p z t)
        (B := C₀ + C * p.2) (fun t => ((h5 t).sub ((h2.hasDerivWithinAt t
          (mem_univ t)).hasDerivAt univ_mem)).congr_deriv ?_) (fun t => ?_) t)
      · simp only [hβ]
        ring
      · have h7 := (hF p.1 hp.1 t (z t) (hzr t) (z t) (hzr t)).1
        have h8 := ((hG z hzs).2 z hzs _ _ h2 h3 h2 h3 t).1
        refine (abs_sub _ _).trans (add_le_add ((norm_fst_le _).trans ((norm_snd_le _).trans
          ((norm_snd_le _).trans h7))) ?_)
        rwa [abs_of_pos (h2.pos t (mem_univ t))]
    have h7 : (fun t => ρ (z t)) = R p z := funext h6
    refine ⟨?_, fun t => h6 t ▸ h2.pos t (mem_univ t), h7 ▸ h3⟩
    convert hs using 6 with t
    rw [hillTerm, h6]
    simp only [hβ]
    congr 2
    ring
  · rintro ⟨hs, hpos, hG'⟩
    have h5 := h.isRadiusOn hk.continuous z.continuous hzU hg hs (hpos 0)
    have h6 (t : ℝ) : ρ (z t) = R p z t := by
      have h7 := ((hG z hzs).2 z hzs _ _ h5 hG' h2 h3 t).2.1
      rw [sub_self, norm_zero, mul_zero] at h7
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h7)
    convert hs using 5 with t
    rw [hval z hz, hillTerm, innerTerm, h6]
    simp only [hβ]
    module

end SemilinearFlow
