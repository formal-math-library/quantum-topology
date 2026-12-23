/-
The sign of a plane of kernel vectors along glued pairs of trajectories.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.PointFraming
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PairSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryModuli
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# The sign of a glued pair of trajectories

Two trajectories of index one, glued far apart, carry the product of their signs with the
equation of the second before that of the first, so the determinant of these two equations
orients the planes of kernel vectors.  Where the kernel vectors are near
multiples of the two velocities, the equations may be replaced by phases on the two windows, as
both pairs of values pair positively.

* `FarTopology.InstantonClosed.det_pos_iff_of_pairing_pos`: values that pair positively.
* `FarTopology.InstantonClosed.eventually_isPositivePlane_iff_of_gluedPair`: glued pairs.
* `FarTopology.InstantonClosed.isPositivePlane_of_isPositiveTangent`,
  `FarTopology.InstantonClosed.eventually_pos_of_isPositiveTangent_gluedPair`: positive tangents.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

section Algebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- Linear functions on dependent vectors have vanishing determinant. -/
theorem det_eq_zero_of_dependent {v k : U} {φ ψ : U → ℝ}
    (hφ : ∀ r s : ℝ, φ (r • v + s • k) = r * φ v + s * φ k)
    (hψ : ∀ r s : ℝ, ψ (r • v + s • k) = r * ψ v + s * ψ k) {r s : ℝ} (hrs : r ≠ 0 ∨ s ≠ 0)
    (h0 : r • v + s • k = 0) : φ v * ψ k - ψ v * φ k = 0 := by
  have z : ∀ η : U → ℝ, (∀ r s : ℝ, η (r • v + s • k) = r * η v + s * η k) →
      r * η v + s * η k = 0 := fun η hη => by
    have h1 := hη 0 0
    simp only [zero_smul, add_zero, zero_mul] at h1
    rw [← hη, h0, h1]
  have hφ0 := z φ hφ
  have hψ0 := z ψ hψ
  rcases hrs with hr | hs
  · exact mul_left_cancel₀ hr (by linear_combination ψ k * hφ0 - φ k * hψ0)
  · exact mul_left_cancel₀ hs (by linear_combination φ v * hψ0 - ψ v * hφ0)

/-- Two pairs of functions, linear on a plane, which pair positively off zero, orient it
alike. -/
theorem det_pos_iff_of_pairing_pos {v k : U} {a₁ a₂ b₁ b₂ : U → ℝ} (c : ℝ)
    (hl : ∀ φ ∈ ({a₁, a₂, b₁, b₂} : Set (U → ℝ)), ∀ r s : ℝ,
      φ (r • v + s • k) = r * φ v + s * φ k)
    (h : ∀ r s : ℝ, r • v + s • k ≠ 0 →
      0 < a₁ (r • v + s • k) * b₁ (r • v + s • k) + a₂ (r • v + s • k) * b₂ (r • v + s • k)) :
    0 < c * (a₁ v * a₂ k - a₂ v * a₁ k) ↔ 0 < c * (b₁ v * b₂ k - b₂ v * b₁ k) := by
  have l₁ := hl a₁ (by simp)
  have l₂ := hl a₂ (by simp)
  have l₃ := hl b₁ (by simp)
  have l₄ := hl b₂ (by simp)
  by_cases hdep : ∃ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧ r • v + s • k = 0
  · obtain ⟨r, s, hrs, h0⟩ := hdep
    rw [det_eq_zero_of_dependent l₁ l₂ hrs h0, det_eq_zero_of_dependent l₃ l₄ hrs h0]
  push Not at hdep
  have hq : ∀ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) →
      0 < (r * a₁ v + s * a₁ k) * (r * b₁ v + s * b₁ k) +
        (r * a₂ v + s * a₂ k) * (r * b₂ v + s * b₂ k) := fun r s hrs => by
    have h' := h r s (hdep r s hrs)
    rwa [l₁, l₂, l₃, l₄] at h'
  set Z := a₁ k * b₁ k + a₂ k * b₂ k
  set Y := (a₁ v * b₁ k + a₁ k * b₁ v + a₂ v * b₂ k + a₂ k * b₂ v) / 2 with hY
  set X := a₁ v * b₁ v + a₂ v * b₂ v
  have hZ : 0 < Z := by simpa [Z] using hq 0 1 (.inr one_ne_zero)
  have hd := hq Z (-Y) (.inl hZ.ne')
  have e : (Z * a₁ v + -Y * a₁ k) * (Z * b₁ v + -Y * b₁ k) +
      (Z * a₂ v + -Y * a₂ k) * (Z * b₂ v + -Y * b₂ k) = Z * (X * Z - Y ^ 2) := by
    simp only [hY, X, Z]
    ring
  rw [e] at hd
  have hXZ : 0 < X * Z - Y ^ 2 := (mul_pos_iff_of_pos_left hZ).1 hd
  have hprod : 0 < (a₁ v * a₂ k - a₂ v * a₁ k) * (b₁ v * b₂ k - b₂ v * b₁ k) := by
    have e' : (a₁ v * a₂ k - a₂ v * a₁ k) * (b₁ v * b₂ k - b₂ v * b₁ k) =
        X * Z - Y ^ 2 + ((a₁ v * b₁ k + a₂ v * b₂ k - (a₁ k * b₁ v + a₂ k * b₂ v)) / 2) ^ 2 := by
      simp only [hY, X, Z]
      ring
    rw [e']
    nlinarith [sq_nonneg ((a₁ v * b₁ k + a₂ v * b₂ k - (a₁ k * b₁ v + a₂ k * b₂ v)) / 2)]
  rcases mul_pos_iff.1 hprod with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (mul_pos_iff_of_pos_right ha).trans (mul_pos_iff_of_pos_right hb).symm
  · simp only [mul_pos_iff, ha.not_gt, hb.not_gt, ha, hb, and_false, false_or, and_true]

/-- Near multiples pair positively: values near `l j * c j` and values near `l j * m j`, all
constants positive, with errors small against the greatest multiple. -/
theorem exists_pos_pairing_near {c₁ c₂ m₁ m₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) : ∃ ε > 0, ∀ l₁ l₂ a₁ a₂ b₁ b₂ : ℝ, 0 < |l₁| + |l₂| →
      |a₁ - l₁ * c₁| ≤ ε * (|l₁| + |l₂|) → |a₂ - l₂ * c₂| ≤ ε * (|l₁| + |l₂|) →
      |b₁ - l₁ * m₁| ≤ ε * (|l₁| + |l₂|) → |b₂ - l₂ * m₂| ≤ ε * (|l₁| + |l₂|) →
      0 < a₁ * b₁ + a₂ * b₂ := by
  set γ := min (c₁ * m₁) (c₂ * m₂)
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  set K := c₁ + m₁ + c₂ + m₂ + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (γ / (8 * K)), lt_min one_pos (by positivity),
    fun l₁ l₂ a₁ a₂ b₁ b₂ hL h₁ h₂ h₃ h₄ => ?_⟩
  set ε := min 1 (γ / (8 * K))
  set L := |l₁| + |l₂|
  have hε : 0 ≤ ε := le_min zero_le_one (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεγ : ε * (8 * K) ≤ γ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have key : ∀ l c m a b : ℝ, 0 < c → 0 < m → c + m + 1 ≤ K → |l| ≤ L → |a - l * c| ≤ ε * L →
      |b - l * m| ≤ ε * L → l ^ 2 * (c * m) - ε * K * L ^ 2 ≤ a * b := by
    intro l c m a b hc hm hcK hl ha hb
    have e : a * b - l ^ 2 * (c * m) =
        (a - l * c) * (l * m) + (l * c) * (b - l * m) + (a - l * c) * (b - l * m) := by ring
    have g₁ : |(a - l * c) * (l * m)| ≤ ε * L * (L * m) := by
      rw [abs_mul, abs_mul, abs_of_pos hm]
      exact mul_le_mul ha (mul_le_mul_of_nonneg_right hl hm.le) (by positivity) (by positivity)
    have g₂ : |(l * c) * (b - l * m)| ≤ L * c * (ε * L) := by
      rw [abs_mul, abs_mul, abs_of_pos hc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hl hc.le) hb (abs_nonneg _) (by positivity)
    have g₃ : |(a - l * c) * (b - l * m)| ≤ ε * L * L := by
      rw [abs_mul]
      exact mul_le_mul ha (hb.trans (mul_le_of_le_one_left hL.le hε₁)) (abs_nonneg _)
        (by positivity)
    have g₄ : ε * L ^ 2 * (c + m + 1) ≤ ε * L ^ 2 * K :=
      mul_le_mul_of_nonneg_left hcK (by positivity)
    linarith [neg_abs_le ((a - l * c) * (l * m)), neg_abs_le ((l * c) * (b - l * m)),
      neg_abs_le ((a - l * c) * (b - l * m))]
  have k₁ := key l₁ c₁ m₁ a₁ b₁ hc₁ hm₁ (by simp only [K]; linarith)
    (le_add_of_nonneg_right (abs_nonneg _)) h₁ h₃
  have k₂ := key l₂ c₂ m₂ a₂ b₂ hc₂ hm₂ (by simp only [K]; linarith)
    (le_add_of_nonneg_left (abs_nonneg _)) h₂ h₄
  have g₁ : γ * l₁ ^ 2 ≤ l₁ ^ 2 * (c₁ * m₁) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
  have g₂ : γ * l₂ ^ 2 ≤ l₂ ^ 2 * (c₂ * m₂) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
  have g₃ : γ * L ^ 2 ≤ γ * (2 * (l₁ ^ 2 + l₂ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hγ.le
    rw [← sq_abs l₁, ← sq_abs l₂]
    simp only [L]
    nlinarith [sq_nonneg (|l₁| - |l₂|)]
  have g₄ : ε * (8 * K) * L ^ 2 ≤ γ * L ^ 2 := mul_le_mul_of_nonneg_right hεγ (sq_nonneg _)
  nlinarith [mul_pos hγ (pow_pos hL 2)]

end Algebra

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A form that evaluates paths takes on a path near a multiple of `v` nearly that multiple of
its value on `v`. -/
theorem exists_abs_evalForm_sub_le {q : PairPath M → ℝ} (hq : q ∈ evalForms M) (v : PairPath M) :
    ∃ R W, 0 ≤ W ∧ ∀ (u : PairPath M) (c l ε : ℝ),
      (∀ s ∈ Icc (-R) R, ∀ x, ‖(u (c + s)).1 x - l • (v s).1 x‖ ≤ ε ∧
        ∀ i, ‖(u (c + s)).2 i x - l • (v s).2 i x‖ ≤ ε) →
      |q (shift (-c) u) - l * q v| ≤ ε * W := by
  obtain ⟨p, w, rfl⟩ := hq
  refine ⟨|p.1|, ‖w.1‖ + ∑ i, ‖w.2 i‖, by positivity, fun u c l ε hu => ?_⟩
  obtain ⟨h₁, h₂⟩ := hu p.1 ⟨neg_abs_le _, le_abs_self _⟩ p.2
  simp only [shift, show p.1 - -c = c + p.1 by ring]
  rw [show (⟪(u (c + p.1)).1 p.2, w.1⟫ + ∑ a, ⟪(u (c + p.1)).2 a p.2, w.2 a⟫) -
      l * (⟪(v p.1).1 p.2, w.1⟫ + ∑ a, ⟪(v p.1).2 a p.2, w.2 a⟫) =
      ⟪(u (c + p.1)).1 p.2 - l • (v p.1).1 p.2, w.1⟫ +
        ∑ a, ⟪(u (c + p.1)).2 a p.2 - l • (v p.1).2 a p.2, w.2 a⟫ by
    simp only [inner_sub_left, real_inner_smul_left, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring, mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => ?_)))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h₂ a) (norm_nonneg _))

/-- Conjugation back of the velocity of a transformed path gives the velocity. -/
theorem gaugeConj_inv_velocity_gaugeTransform {B : ℝ → Form M} (hB : IsSmoothPath B)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    gaugeConj g⁻¹ (velocity fun t => InstantonFloer.Closed.gaugeTransform e g (B t)) =
      velocity B := by
  funext t
  refine Prod.ext (funext fun x => by simp [gaugeConj, velocity])
    (funext fun a => funext fun x => ?_)
  have h := (isSmoothPath_gaugeTransform (e := e) hB hg).2 t a x
  rw [← inv_eq_star_of_mem_gaugeGroup hg] at h
  have hne : g x ≠ 0 := fun h0 => by simpa [h0] using hg.2 x
  simp only [gaugeConj, velocity, formVelocity, Pi.inv_apply, inv_inv] at h ⊢
  simp [h, mul_assoc, hne]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- On a window the weighted product of a path near a multiple of `v` with a field near `v` is
nearly that multiple of the weighted square of `v`. -/
theorem exists_abs_windowProduct_sub_le {f : OrientedFrame o} {ρ : ℝ → ℝ} {R : ℝ}
    (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0) {v : ℝ → Form M}
    (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2) :
    ∃ W, 0 ≤ W ∧ ∀ (u w : ℝ → Form M) (l L ε : ℝ),
      (∀ a, Continuous fun p : ℝ × M => u p.1 a p.2) →
      (∀ a, Continuous fun p : ℝ × M => w p.1 a p.2) → 0 ≤ ε → ε ≤ 1 → |l| ≤ L →
      (∀ s ∈ Icc (-R) R, ∀ a x, ‖u s a x - l • v s a x‖ ≤ ε * L ∧ ‖w s a x - v s a x‖ ≤ ε) →
      |(∫ s, ρ s * l2Inner f (u s) (w s)) - l * ∫ s, ρ s * l2Inner f (v s) (v s)| ≤
        W * (ε * L) := by
  set vol := (Manifold.frameVolume f.toFun).real univ
  choose C hC using fun a => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hv a).continuousOn
  set K := ∑ a, |C a|
  have hK : ∀ s ∈ Icc (-R) R, ∀ a x, ‖v s a x‖ ≤ K := fun s hs a x =>
    (hC a (s, x) ⟨hs, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ a)))
  have hsupp : ∀ {φ : ℝ → ℝ}, Continuous φ → Integrable fun s => ρ s * φ s := fun hφ =>
    (hρ.mul hφ).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc
      (K := Icc (-R) R) fun s hs => by simp [hρs s (lt_of_not_ge fun h => hs (abs_le.1 h))])
  have hint : Integrable fun s => |ρ s| := by
    simpa using (hsupp (continuous_const (y := (1 : ℝ)))).abs
  have hK₀ : 0 ≤ K := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨(∫ s, |ρ s|) * (3 * (2 * K + 1) * vol),
    mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity),
    fun u w l L ε hu hw hε hε₁ hl h => ?_⟩
  have hL : 0 ≤ L := (abs_nonneg l).trans hl
  have hkey : ∀ s, |ρ s * l2Inner f (u s) (w s) - l * (ρ s * l2Inner f (v s) (v s))| ≤
      |ρ s| * (3 * ((2 * K + 1) * (ε * L)) * vol) := fun s => by
    rcases lt_or_ge R |s| with hs | hs
    · simp [hρs s hs]
    rw [mul_left_comm, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_l2Inner_sub_mul_le (continuous_form_slice hu s)
      (continuous_form_slice hv s) (continuous_form_slice hw s) fun a x => ?_) (abs_nonneg _)
    obtain ⟨h₁, h₂⟩ := h s (abs_le.1 hs) a x
    have h₃ := hK s (abs_le.1 hs) a x
    rw [show ⟪u s a x, w s a x⟫ - l * ⟪v s a x, v s a x⟫ =
        ⟪u s a x - l • v s a x, w s a x⟫ + l * ⟪v s a x, w s a x - v s a x⟫ by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have g₁ := (abs_real_inner_le_norm (u s a x - l • v s a x) (w s a x)).trans
      (mul_le_mul h₁ ((norm_le_norm_add_norm_sub' _ (v s a x)).trans (add_le_add h₃
        (h₂.trans hε₁))) (norm_nonneg _) (mul_nonneg hε hL))
    have g₂ := mul_le_mul hl ((abs_real_inner_le_norm (v s a x) (w s a x - v s a x)).trans
      (mul_le_mul h₃ h₂ (norm_nonneg _) hK₀)) (abs_nonneg _) hL
    linarith
  have herr := norm_integral_le_of_norm_le (hint.mul_const _)
    (ae_of_all _ fun s => (Real.norm_eq_abs _).trans_le (hkey s))
  rw [integral_sub (hsupp (continuous_l2Inner_family hu hw))
    ((hsupp (continuous_l2Inner_family hv hv)).const_mul _), integral_const_mul,
    integral_mul_const, Real.norm_eq_abs] at herr
  exact herr.trans_eq (by ring)

variable {P : PerturbationFamily e} {π : P.Element} {α β γ : Form M} {A B : ℝ → Form M}
  {fα fβ fγ : Border (PairPath M) (PairPath M)} {a b : ℝ → ℝ} {f : OrientedFrame o}
  {χ : ℝ → ℝ} {R : ℝ} {V₀ V₁ : ℝ → ℝ → Form M}

/-- **The sign of a plane along glued pairs of trajectories.**  The second trajectory is carried by
`g` to the end of the first.  Glued at `a T` and `b T`, borders of one equation positive on the
velocities frame the operators along `E` with the product of their signs for the framing `fend` of
the late end (`hnear`), and the kernel vectors are near combinations of the velocities on the
windows about `a T` and `b T`.  Then a plane of the kernel is positive exactly when the product of
the signs times the determinant of the phases, the later window first, is. -/
theorem eventually_isPositivePlane_iff_of_gluedPair (hS : HasSwitchTheory P π)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P π β fβ) (hγ : IsEndFraming P π γ fγ)
    (hβ' : IsEndFraming P π (InstantonFloer.Closed.gaugeTransform e g β)
      ((gaugeBorderEquiv e hg).push fβ))
    (hA : IsFlowLine P π α (InstantonFloer.Closed.gaugeTransform e g β) A)
    (hB : IsFlowLine P π β γ B) {σ τ : ℤ}
    (hσ : IsTrajectorySign P π fα ((gaugeBorderEquiv e hg).push fβ) A σ)
    (hτ : IsTrajectorySign P π fβ fγ B τ) {B' : ℝ → Form M}
    (hB' : B' = fun u => InstantonFloer.Closed.gaugeTransform e g (B u))
    {E : ℝ → ℝ → Form M} {fend : ℝ → Border (PairPath M) (PairPath M)}
    (hswitch : ∀ᶠ T in atTop, IsSwitchable e (fun t => hessian P π (E T t)) fα (fend T))
    (hnear : ∀ x₁ x₂ : Border (PairPath M) (PairPath M), x₁.m = 0 → x₁.n = 1 → x₂.m = 0 →
      x₂.n = 1 → IsPathFraming e (fun t => hessian P π (A t)) x₁ →
      IsPathFraming e (fun t => hessian P π (B' t)) x₂ →
      (∀ i, 0 < x₁.Q (velocity A) i) → (∀ i, 0 < x₂.Q (velocity B') i) → ∀ s t : ℤ,
      IsUnit s → IsUnit t →
      IsPathSign e (fun t => hessian P π (A t)) x₁ fα ((gaugeBorderEquiv e hg).push fβ) s →
      IsPathSign e (fun t => hessian P π (B' t)) x₂ ((gaugeBorderEquiv e hg).push fβ)
        ((gaugeBorderEquiv e hg).push fγ) t →
      ∀ᶠ T in atTop,
        IsPathFraming e (fun t => hessian P π (E T t)) (gluedBorder x₂ x₁ (b T, a T)) ∧
        IsPathSign e (fun t => hessian P π (E T t)) (gluedBorder x₂ x₁ (b T, a T)) fα (fend T)
          (s * t))
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ u ∈ sections e, u ≠ 0 →
      linearizedOperator P π (E T) u = 0 → ∃ l₁ l₂ : ℝ, 0 < |l₁| + |l₂| ∧
        ∀ s ∈ Icc (-r) r, ∀ x,
          (‖(u (a T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
            ∀ i, ‖(u (a T + s)).2 i x - l₁ • (velocity A s).2 i x‖ ≤ ε * (|l₁| + |l₂|)) ∧
          (‖(u (b T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
            ∀ i, ‖(u (b T + s)).2 i x - l₂ • (velocity B' s).2 i x‖ ≤ ε * (|l₁| + |l₂|)))
    (hχ : Continuous χ) (hχs : ∀ s, R < |s| → χ s = 0)
    (hposA : 0 < ∫ s, χ s * l2Inner f (velocity A s).2 (velocity A s).2)
    (hposB : 0 < ∫ s, χ s * l2Inner f (velocity B' s).2 (velocity B' s).2)
    (hV₀ : ∀ T i, Continuous fun p : ℝ × M => V₀ T p.1 i p.2)
    (hV₁ : ∀ T i, Continuous fun p : ℝ × M => V₁ T p.1 i p.2)
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖V₀ T (a T + s) i x - (velocity A s).2 i x‖ ≤ ε ∧
        ‖V₁ T (b T + s) i x - (velocity B' s).2 i x‖ ≤ ε) :
    ∀ᶠ T in atTop, ∀ v ∈ sections e, ∀ k ∈ sections e, linearizedOperator P π (E T) v = 0 →
      linearizedOperator P π (E T) k = 0 →
      (IsPositivePlane e (fun t => hessian P π (E T t)) fα (fend T) v k ↔
        0 < ((σ * τ : ℤ) : ℝ) *
          ((∫ s, χ s * l2Inner f (v (b T + s)).2 (V₁ T (b T + s))) *
              (∫ s, χ s * l2Inner f (k (a T + s)).2 (V₀ T (a T + s))) -
            (∫ s, χ s * l2Inner f (v (a T + s)).2 (V₀ T (a T + s))) *
              (∫ s, χ s * l2Inner f (k (b T + s)).2 (V₁ T (b T + s))))) := by
  subst hB'
  obtain ⟨hσu, ⟨x₁, _, ⟨hm₁, hn₁, hf₁, hp₁, -⟩, -⟩, -⟩ := id hσ
  obtain ⟨hτu, ⟨x₀, _, ⟨hm₀, hn₀, hf₀, hp₀, -⟩, -⟩, -⟩ := id hτ
  have hb₁ : IsPathFraming e (fun t => hessian P π (A t)) x₁ :=
    ⟨by simp [hm₁], by rw [pathOperator_hessian_zero, coe_orientationSubmodule]; exact hf₁⟩
  have hb₀ : IsPathFraming e (fun t => hessian P π (B t)) x₀ :=
    ⟨by simp [hm₀], by rw [pathOperator_hessian_zero, coe_orientationSubmodule]; exact hf₀⟩
  set x₂ := (gaugeBorderEquiv e hg).push x₀ with hx₂
  have hb₂ := hb₀.gaugeTransform hg hB.1
  rw [← hx₂] at hb₂
  obtain ⟨hm₂, hn₂⟩ : x₂.m = 0 ∧ x₂.n = 1 := by
    obtain ⟨h₁, h₂⟩ := (gaugeBorderEquiv e hg).push_levels x₀
    exact ⟨h₁.trans hm₀, h₂.trans hn₀⟩
  have hswA := hS.switchable _ _ A _ _ hα hβ' (isEndPath_of_isFlowLine hA)
  have hswB := hS.switchable _ _ B _ _ hβ hγ (isEndPath_of_isFlowLine hB)
  obtain ⟨σ', -, hσ'⟩ := hswA.exists_isPathSign hb₁
  obtain rfl := hswA.eq_of_isTrajectorySign hσ hm₁ hn₁ hb₁ hp₁ hσ'
  obtain ⟨τ', -, hτ'⟩ := hswB.exists_isPathSign hb₀
  obtain rfl := hswB.eq_of_isTrajectorySign hτ hm₀ hn₀ hb₀ hp₀ hτ'
  have hAc := fun i => (isSmoothPath_formVelocity hA.2.1 i).continuous
  have hBc := fun i =>
    (isSmoothPath_formVelocity (isSmoothPath_gaugeTransform (e := e) hB.2.1 hg).1 i).continuous
  let i₁ : Fin x₁.n := Fin.cast hn₁.symm 0
  let i₂ : Fin x₂.n := Fin.cast hn₂.symm 0
  set B' := fun u => InstantonFloer.Closed.gaugeTransform e g (B u) with hB'
  have hp₂ : 0 < x₂.Q (velocity B') i₂ := by
    have h := hp₀ (Fin.cast hn₀.symm 0)
    rw [← gaugeConj_inv_velocity_gaugeTransform (e := e) hB.2.1 hg] at h
    exact h
  have key := hnear x₁ x₂ hm₁ hn₁ hm₂ hn₂ hb₁ hb₂ hp₁
    (fun i => by
      obtain rfl : i = i₂ := Fin.ext (by have := i.2; simp [i₂]; omega)
      exact hp₂) _ _ hσu hτu hσ' (hτ'.gaugeTransform hg hB.1)
  obtain ⟨R₁, W₁, hW₁, hq₁⟩ := exists_abs_evalForm_sub_le (hb₁.2.2.1 i₁) (velocity A)
  obtain ⟨R₂, W₂, hW₂, hq₂⟩ := exists_abs_evalForm_sub_le (hb₂.2.2.1 i₂) (velocity B')
  obtain ⟨W₃, hW₃, hw₃⟩ := exists_abs_windowProduct_sub_le (f := f)
    (v := fun s => (velocity A s).2) hχ hχs hAc
  obtain ⟨W₄, hW₄, hw₄⟩ := exists_abs_windowProduct_sub_le (f := f)
    (v := fun s => (velocity B' s).2) hχ hχs hBc
  obtain ⟨ε₀, hε₀, hpair⟩ := exists_pos_pairing_near hp₂ (hp₁ i₁) hposB hposA
  set ε := min 1 (ε₀ / (W₁ + W₂ + W₃ + W₄ + 1))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεW : ∀ {W : ℝ}, W ≤ W₁ + W₂ + W₃ + W₄ → ε * W ≤ ε₀ := fun {W} hW => by
    refine (mul_le_mul_of_nonneg_left (hW.trans (le_add_of_nonneg_right zero_le_one)) hε.le).trans
      ((le_div_iff₀ (by positivity)).1 (min_le_right _ _))
  filter_upwards [hswitch, key, hconc (max R (max R₁ R₂)) ε hε, hVv ε hε] with
    T hsw ⟨hfr, hsgn⟩ hc hV v hv k hk hDv hDk
  have hso : ∀ {u : PairPath M}, u ∈ sections e → u ∈ orientationSubmodule e := fun hu =>
    sectionsSubmodule_le_orientationSubmodule (by
      rw [← SetLike.mem_coe, coe_sectionsSubmodule]; exact hu)
  set qL : PairPath M → ℝ := fun u => x₂.Q (shift (-b T) u) i₂
  set qE : PairPath M → ℝ := fun u => x₁.Q (shift (-a T) u) i₁
  set pL : PairPath M → ℝ := fun u => ∫ s, χ s * l2Inner f (u (b T + s)).2 (V₁ T (b T + s))
  set pE : PairPath M → ℝ := fun u => ∫ s, χ s * l2Inner f (u (a T + s)).2 (V₀ T (a T + s))
  have hsum : ∀ r r' : ℝ, r • v + r' • k ∈ sections e ∧
      linearizedOperator P π (E T) (r • v + r' • k) = 0 := fun r r' => by
    rw [← coe_sectionsSubmodule, SetLike.mem_coe] at hv hk ⊢
    refine ⟨add_mem (Submodule.smul_mem _ r hv) (Submodule.smul_mem _ r' hk), ?_⟩
    have hv' := sectionsSubmodule_le_orientationSubmodule hv
    have hk' := sectionsSubmodule_le_orientationSubmodule hk
    have e := hsw.linear.map_add (r • ⟨v, hv'⟩) (r' • ⟨k, hk'⟩)
    rw [hsw.linear.map_smul, hsw.linear.map_smul] at e
    simp only [Submodule.coe_add, Submodule.coe_smul, pathOperator_hessian_zero, hDv, hDk,
      smul_zero, add_zero] at e
    exact e
  have hcont : ∀ {u : PairPath M}, u ∈ sections e → ∀ (c : ℝ) i,
      Continuous fun p : ℝ × M => (u (c + p.1)).2 i p.2 := fun hu c i =>
    (hu.2.1 i).continuous.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have hVc : ∀ {V : ℝ → ℝ → Form M}, (∀ T i, Continuous fun p : ℝ × M => V T p.1 i p.2) →
      ∀ (c : ℝ) i, Continuous fun p : ℝ × M => V T (c + p.1) i p.2 := fun hV c i =>
    (hV T i).comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have hint : ∀ {u : PairPath M}, u ∈ sections e → ∀ {V : ℝ → ℝ → Form M},
      (∀ T i, Continuous fun p : ℝ × M => V T p.1 i p.2) → ∀ c : ℝ,
      Integrable fun s => χ s * l2Inner f (u (c + s)).2 (V T (c + s)) := fun {u} hu {V} hV c =>
    (hχ.mul (continuous_l2Inner_family (hcont hu c) (hVc hV c))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R) fun s hs => by
        simp [hχs s (lt_of_not_ge fun h => hs (abs_le.1 h))])
  have hw : ∀ {V : ℝ → ℝ → Form M}, (∀ T i, Continuous fun p : ℝ × M => V T p.1 i p.2) →
      ∀ c r r' : ℝ, ∫ s, χ s * l2Inner f ((r • v + r' • k) (c + s)).2 (V T (c + s)) =
        r * (∫ s, χ s * l2Inner f (v (c + s)).2 (V T (c + s))) +
          r' * ∫ s, χ s * l2Inner f (k (c + s)).2 (V T (c + s)) := fun {V} hV c r r' => by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint hv hV c).const_mul r) ((hint hk hV c).const_mul r')]
    congr 1
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd]
    rw [l2Inner_add_smul_left f (u := (v (c + s)).2) (v := (k (c + s)).2) (w := V T (c + s))
      (continuous_form_slice (v := fun t => (v t).2) (fun i => (hv.2.1 i).continuous) (c + s))
      (continuous_form_slice (v := fun t => (k t).2) (fun i => (hk.2.1 i).continuous) (c + s))
      (continuous_form_slice (hV T) (c + s)) r r']
    ring
  have hqlin : ∀ {x : Border (PairPath M) (PairPath M)} {L : ℝ → Pair M → Pair M},
      IsPathFraming e L x → ∀ (i : Fin x.n) (c r r' : ℝ),
      x.Q (shift c (r • v + r' • k)) i = r * x.Q (shift c v) i + r' * x.Q (shift c k) i := by
    intro x L hx i c r r'
    have hs : ∀ {u : PairPath M}, u ∈ sections e → shift c u ∈ orientationSubmodule e := fun hu =>
      shift_mem_orientationSubmodule c (hso hu)
    rw [show shift c (r • v + r' • k) = r • shift c v + r' • shift c k from rfl,
      hx.2.2.2.1 _ (Submodule.smul_mem _ r (hs hv)) _ (Submodule.smul_mem _ r' (hs hk)),
      hx.2.2.2.2.1 r _ (hs hv), hx.2.2.2.2.1 r' _ (hs hk)]
    simp
  have hlev : ∀ (x y : Border (PairPath M) (PairPath M)) (p : ℝ × ℝ),
      (gluedBorder x y p).m = x.m + y.m ∧ (gluedBorder x y p).n = x.n + y.n := fun x y p => by
    obtain ⟨m, n, ψ, Q, N⟩ := x
    obtain ⟨m', n', ψ', Q', N'⟩ := y
    exact ⟨rfl, rfl⟩
  have hm : (gluedBorder x₂ x₁ (b T, a T)).m = 0 := by rw [(hlev _ _ _).1, hm₂, hm₁]
  have hn : (gluedBorder x₂ x₁ (b T, a T)).n = 2 := by rw [(hlev _ _ _).2, hn₂, hn₁]
  by_cases hind : LinearIndependent ℝ ![v, k]
  swap
  · obtain ⟨r, r', h0, hne⟩ : ∃ r r' : ℝ, r • v + r' • k = 0 ∧ (r ≠ 0 ∨ r' ≠ 0) := by
      simp only [LinearIndependent.pair_iff, not_forall, not_and_or, exists_prop] at hind
      exact hind
    refine iff_of_false ?_ ?_
    · rintro ⟨b', hn', hm', hb', -, hpos⟩
      have hl : ∀ i (r r' : ℝ), b'.Q (r • v + r' • k) i = r * b'.Q v i + r' * b'.Q k i :=
        fun i r r' => by simpa using hqlin hb' i 0 r r'
      exact hpos.ne' (det_eq_zero_of_dependent (φ := fun u => b'.Q u (Fin.cast hn'.symm 0))
        (ψ := fun u => b'.Q u (Fin.cast hn'.symm 1)) (hl _) (hl _) hne h0)
    · intro hpos
      rw [det_eq_zero_of_dependent (φ := pL) (ψ := pE) (hw hV₁ _) (hw hV₀ _) hne h0,
        mul_zero] at hpos
      exact lt_irrefl _ hpos
  rw [hsw.isPositivePlane_iff hfr hm hn hsgn (hso hv) (hso hk)
    (by rw [pathOperator_hessian_zero]; exact hDv) (by rw [pathOperator_hessian_zero]; exact hDk)
    hind, planeDet_gluedBorder hn₁ hn₂]
  refine det_pos_iff_of_pairing_pos (v := v) (k := k) (a₁ := qL) (a₂ := qE) (b₁ := pL)
    (b₂ := pE) _ (fun φ hφ r r' => ?_) fun r r' hne => ?_
  · simp only [mem_insert_iff, mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    exacts [hqlin hb₂ i₂ _ r r', hqlin hb₁ i₁ _ r r', hw hV₁ _ r r', hw hV₀ _ r r']
  · obtain ⟨hu, hDu⟩ := hsum r r'
    obtain ⟨l₁, l₂, hL, hl⟩ := hc _ hu hne hDu
    have hIcc : ∀ {r₀ : ℝ}, r₀ ≤ max R (max R₁ R₂) → ∀ s ∈ Icc (-r₀) r₀,
        s ∈ Icc (-max R (max R₁ R₂)) (max R (max R₁ R₂)) := fun h s hs =>
      ⟨(neg_le_neg h).trans hs.1, hs.2.trans h⟩
    have hr₁ : R₁ ≤ max R (max R₁ R₂) := (le_max_left _ _).trans (le_max_right _ _)
    have hr₂ : R₂ ≤ max R (max R₁ R₂) := (le_max_right _ _).trans (le_max_right _ _)
    have hL' : |l₂| + |l₁| = |l₁| + |l₂| := add_comm _ _
    refine hpair l₂ l₁ _ _ _ _ (by linarith) ?_ ?_ ?_ ?_ <;> rw [hL']
    · refine (hq₂ _ (b T) l₂ _ fun s hs x => ?_).trans (by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (hεW (by linarith)) hL.le)
      obtain ⟨g₁, g₂⟩ := (hl s (hIcc hr₂ s hs) x).2
      exact ⟨by simpa [velocity] using g₁, g₂⟩
    · refine (hq₁ _ (a T) l₁ _ fun s hs x => ?_).trans (by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (hεW (by linarith)) hL.le)
      obtain ⟨g₁, g₂⟩ := (hl s (hIcc hr₁ s hs) x).1
      exact ⟨by simpa [velocity] using g₁, g₂⟩
    · refine (hw₄ _ _ l₂ (|l₁| + |l₂|) ε (hcont hu (b T)) (hVc hV₁ (b T)) hε.le (min_le_left _ _)
        (le_add_of_nonneg_left (abs_nonneg _)) fun s hs i x =>
          ⟨((hl s (hIcc (le_max_left _ _) s hs) x).2).2 i, (hV s hs i x).2⟩).trans (by
        rw [← mul_assoc, mul_comm W₄]
        exact mul_le_mul_of_nonneg_right (hεW (by linarith)) hL.le)
    · refine (hw₃ _ _ l₁ (|l₁| + |l₂|) ε (hcont hu (a T)) (hVc hV₀ (a T)) hε.le (min_le_left _ _)
        (le_add_of_nonneg_right (abs_nonneg _)) fun s hs i x =>
          ⟨((hl s (hIcc (le_max_left _ _) s hs) x).1).2 i, (hV s hs i x).1⟩).trans (by
        rw [← mul_assoc, mul_comm W₃]
        exact mul_le_mul_of_nonneg_right (hεW (by linarith)) hL.le)

omit [CompactSpace M] in
/-- **A positive tangent makes with the velocity a positive plane** for the framings of the ends
of any parametrisation of its point. -/
theorem isPositivePlane_of_isPositiveTangent {d : OrientationData P π}
    {a c : IrreducibleCriticalClass P π} {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} {k : PairPath M}
    (hk : IsPositiveTangent d a c F k) {C : ℝ → Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hC : IsFlowLine P π (d.rep a) (InstantonFloer.Closed.gaugeTransform e g (d.rep c)) C)
    (hF : ∀ t x i, F (t, x) i = C t i x) :
    k ∈ sections e ∧ linearizedOperator P π C k = 0 ∧
      IsPositivePlane e (fun t => hessian P π (C t)) (d.framing a)
        ((d.framing c).transport (gaugeConj g) (gaugeConj g⁻¹)) (velocity C) k := by
  obtain ⟨D, g', hg', hD, hFD, hks, hk0, hpos⟩ := hk
  obtain rfl : D = C := funext fun t => funext fun i => funext fun x =>
    (hFD t x i).symm.trans (hF t x i)
  have hend : InstantonFloer.Closed.gaugeTransform e g' (d.rep c) =
      InstantonFloer.Closed.gaugeTransform e g (d.rep c) :=
    eq_of_isExpSmall_sub (c := 0) hD.2.2.2.2 (by simpa using hC.2.2.2.2)
  rw [transport_gaugeConj_eq (isIrreducible_rep d c) hg' hg hend] at hpos
  exact ⟨hks, hk0, hpos⟩

/-- **The determinant of the phases on positive tangents at a glued pair has the product of the
signs.**  This is the hypothesis on the sign of the two phases of a half-line at a broken pair. -/
theorem eventually_pos_of_isPositiveTangent_gluedPair [T2Space M] (hS : HasSwitchTheory P π)
    {d : OrientationData P π} {η : ℝ} {a₀ b₀ c₀ : IrreducibleCriticalClass P π}
    {h k : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a₀ b₀)
    (hB : (B, k) ∈ indexOneTrajectories d b₀ c₀) {σ τ : ℤ}
    (hσ : IsTrajectorySign P π (d.framing a₀)
      ((d.framing b₀).transport (gaugeConj h) (gaugeConj h⁻¹)) A σ)
    (hτ : IsTrajectorySign P π (d.framing b₀)
      ((d.framing c₀).transport (gaugeConj k) (gaugeConj k⁻¹)) B τ)
    {B' : ℝ → Form M} (hB' : B' = fun u => InstantonFloer.Closed.gaugeTransform e h (B u))
    {E : ℝ → trajectoryModuli d η a₀ c₀} {gend : ℝ → M → ℍ[ℝ]}
    (hend : ∀ᶠ T in atTop, gend T ∈ gaugeGroup M ∧ IsFlowLine P π (d.rep a₀)
      (InstantonFloer.Closed.gaugeTransform e (gend T) (d.rep c₀)) (pathForm (E T).1))
    (hnear : ∀ x₁ x₂ : Border (PairPath M) (PairPath M), x₁.m = 0 → x₁.n = 1 → x₂.m = 0 →
      x₂.n = 1 → IsPathFraming e (fun t => hessian P π (A t)) x₁ →
      IsPathFraming e (fun t => hessian P π (B' t)) x₂ →
      (∀ i, 0 < x₁.Q (velocity A) i) → (∀ i, 0 < x₂.Q (velocity B') i) → ∀ s t : ℤ,
      IsUnit s → IsUnit t →
      IsPathSign e (fun t => hessian P π (A t)) x₁ (d.framing a₀)
        ((gaugeBorderEquiv e hA.1).push (d.framing b₀)) s →
      IsPathSign e (fun t => hessian P π (B' t)) x₂
        ((gaugeBorderEquiv e hA.1).push (d.framing b₀))
        ((gaugeBorderEquiv e hA.1).push ((d.framing c₀).transport (gaugeConj k) (gaugeConj k⁻¹)))
        t →
      ∀ᶠ T in atTop,
        IsPathFraming e (fun t => hessian P π (pathForm (E T).1 t))
          (gluedBorder x₂ x₁ (b T, a T)) ∧
        IsPathSign e (fun t => hessian P π (pathForm (E T).1 t))
          (gluedBorder x₂ x₁ (b T, a T)) (d.framing a₀)
          ((d.framing c₀).transport (gaugeConj (gend T)) (gaugeConj (gend T)⁻¹)) (s * t))
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ u ∈ sections e, u ≠ 0 →
      linearizedOperator P π (pathForm (E T).1) u = 0 → ∃ l₁ l₂ : ℝ, 0 < |l₁| + |l₂| ∧
        ∀ s ∈ Icc (-r) r, ∀ x,
          (‖(u (a T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
            ∀ i, ‖(u (a T + s)).2 i x - l₁ • (velocity A s).2 i x‖ ≤ ε * (|l₁| + |l₂|)) ∧
          (‖(u (b T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
            ∀ i, ‖(u (b T + s)).2 i x - l₂ • (velocity B' s).2 i x‖ ≤ ε * (|l₁| + |l₂|)))
    (hχ : Continuous χ) (hχs : ∀ s, R < |s| → χ s = 0)
    (hposA : 0 < ∫ s, χ s * l2Inner f (velocity A s).2 (velocity A s).2)
    (hposB : 0 < ∫ s, χ s * l2Inner f (velocity B' s).2 (velocity B' s).2)
    {V : ℝ → ℝ → Form M} (hV : ∀ T i, Continuous fun p : ℝ × M => V T p.1 i p.2)
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖V T (a T + s) i x - (velocity A s).2 i x‖ ≤ ε ∧
        ‖V T (b T + s) i x - (velocity B' s).2 i x‖ ≤ ε) :
    ∀ᶠ T in atTop, ∀ u, IsPositiveTangent d a₀ c₀ (E T).1 u →
      0 < ((σ * τ : ℤ) : ℝ) *
        ((∫ s, χ s * l2Inner f (velocity (pathForm (E T).1) (b T + s)).2 (V T (b T + s))) *
            (∫ s, χ s * l2Inner f (u (a T + s)).2 (V T (a T + s))) -
          (∫ s, χ s * l2Inner f (velocity (pathForm (E T).1) (a T + s)).2 (V T (a T + s))) *
            (∫ s, χ s * l2Inner f (u (b T + s)).2 (V T (b T + s)))) := by
  have hrep : ∀ c, IsEndFraming P π (d.rep c) (d.framing c) := fun c => by
    rw [← pointFraming_rep d c]
    exact isEndFraming_pointFraming d (rep_mem_criticalSet d c) (isIrreducible_rep d c)
  have hgauge : ∀ c {g : M → ℍ[ℝ]}, g ∈ gaugeGroup M →
      IsEndFraming P π (InstantonFloer.Closed.gaugeTransform e g (d.rep c))
        ((d.framing c).transport (gaugeConj g) (gaugeConj g⁻¹)) := fun c g hg => by
    rw [← pointFraming_rep_gauge d c hg]
    exact isEndFraming_pointFraming d
      (gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d c))
      (isIrreducible_gaugeTransform (isIrreducible_rep d c) hg)
  have hb₀ := hgauge b₀ hA.1
  rw [← push_gaugeBorderEquiv (e := e) hA.1] at hσ hb₀
  have hiff := eventually_isPositivePlane_iff_of_gluedPair hS hA.1 (hrep a₀) (hrep b₀)
    (hgauge c₀ hB.1) hb₀ hA.2.1 hB.2.1 hσ hτ hB' (E := fun T => pathForm (E T).1)
    (fend := fun T => (d.framing c₀).transport (gaugeConj (gend T)) (gaugeConj (gend T)⁻¹))
    (hend.mono fun T hT => hS.switchable _ _ _ _ _ (hrep a₀) (hgauge c₀ hT.1)
      (isEndPath_of_isFlowLine hT.2))
    hnear hconc hχ hχs hposA hposB hV hV hVv
  filter_upwards [hiff, hend] with T hT ⟨hg, hflow⟩ u hu
  obtain ⟨hus, hu0, hpos⟩ :=
    isPositivePlane_of_isPositiveTangent hu hg hflow fun t x i => rfl
  exact (hT _ (velocity_mem_sections hflow) u hus (linearizedOperator_velocity hflow) hu0).1 hpos

end FarTopology.InstantonClosed

end
