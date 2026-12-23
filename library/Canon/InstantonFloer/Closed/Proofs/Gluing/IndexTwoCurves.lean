/-
Curves through the normalised trajectories of index two with positive tangents.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GradientReading
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedGauge
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoIsolated
import Canon.InstantonFloer.Closed.Proofs.Gluing.NormalisedCurve
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ReadingInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryLevel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.HomotopicFrame
import Canon.Lemmas.InstantonFloer.Closed.PerturbationExists

/-!
# Curves through the trajectories of index two

Let there be at each normalised trajectory of index two a positive tangent and for each of these
a curve of trajectories with it as derivative at its origin, and let positive tangents move
continuously.  Near each point the space is seen injectively by a continuous function.  A
perturbation with gradient positive on the tangent at a point is a function of the point whose
derivatives at the origins of the curves nearby are positive.  So this reading is injective near
the point, and its inverse is the curve asked for, near each time the curve of the point there
with positive speed.

## Main results

* `FarTopology.InstantonClosed.exists_bound_formVelocity_two_trajectoryModuli`: bounded second
  velocities.
* `FarTopology.InstantonClosed.eventually_norm_vectorField_sub_le_trajectoryModuli`: the vector
  fields move continuously.
* `FarTopology.InstantonClosed.hasDerivAt_eval_pathForm`: the derivative of the reading.
* `FarTopology.InstantonClosed.exists_indexTwoCurves`: the curves.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Interpolation

/-- A function near another with bounded second derivatives has the derivative near. -/
theorem norm_deriv_sub_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' u'' : ℝ → E} (hu : ∀ s, HasDerivAt u (u' s) s) (hu' : ∀ s, HasDerivAt u' (u'' s) s)
    {D h K : ℝ} (hh : 0 < h) {t : ℝ} (hD : ∀ s, ‖u s‖ ≤ D) (hK : ∀ s, ‖u'' s‖ ≤ K) :
    ‖u' t‖ ≤ 2 * D / h + K * h := by
  have h1 : ∀ s ∈ Icc t (t + h), ‖u' s - u' t‖ ≤ K * h := fun s hs => by
    refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hu' r).hasDerivWithinAt) (fun r _ => hK r) convex_univ (mem_univ t)
      (mem_univ s)).trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hK t)))
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => u s - s • u' t) (C := K * h)
    (fun s _ => ((hu s).sub ((hasDerivAt_id s).smul_const (u' t))).hasDerivWithinAt)
    (fun s hs => by simpa using h1 s hs) (convex_Icc t (t + h))
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  simp only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh] at h2
  rw [show u (t + h) - (t + h) • u' t - (u t - t • u' t) = (u (t + h) - u t) - h • u' t by
    rw [add_smul]; abel] at h2
  have h3 : h * ‖u' t‖ ≤ 2 * D + K * h * h := by
    rw [← abs_of_pos hh, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    linarith [norm_le_norm_add_norm_sub (u (t + h) - u t) (h • u' t),
      norm_sub_le (u (t + h)) (u t), hD (t + h), hD t]
  rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
  linarith

end Interpolation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} (d : OrientationData P π)
  {η : ℝ} {a c : IrreducibleCriticalClass P π}

section Forms

omit [T2Space M] in
/-- The inequality of Cauchy and Schwarz for forms. -/
theorem abs_l2Inner_le_sqrt_mul {u w : Form M} (hu : IsConnection u) (hw : IsConnection w) :
    |l2Inner e u w| ≤ √(l2Inner e u u) * √(l2Inner e w w) := by
  have h : ∀ {p q : Form M} (hp : IsConnection p) (hq : IsConnection q),
      ⟪toFormFields e p hp, toFormFields e q hq⟫ = l2Inner e p q := fun {p q} hp hq => by
    rw [Submodule.coe_inner]
    exact (inner_formField hp _).trans (by rw [toPair_toFormFields])
  rw [← h hu hw, ← h hu hu, ← h hw hw, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

omit [T2Space M] in
/-- Pairings of uniformly near forms are near. -/
theorem tendsto_l2Inner_of_norm_sub_le {X : Type*} {l : Filter X} {u w : X → Form M}
    {u₀ w₀ : Form M} (hu₀ : IsConnection u₀) (hw₀ : IsConnection w₀)
    (hu : ∀ᶠ z in l, IsConnection (u z)) (hw : ∀ᶠ z in l, IsConnection (w z))
    (hun : ∀ ε > 0, ∀ᶠ z in l, ∀ i x, ‖u z i x - u₀ i x‖ ≤ ε)
    (hwn : ∀ ε > 0, ∀ᶠ z in l, ∀ i x, ‖w z i x - w₀ i x‖ ≤ ε) :
    Tendsto (fun z => l2Inner e (u z) (w z)) l (𝓝 (l2Inner e u₀ w₀)) := by
  choose Cu hCu using fun i => isCompact_univ.exists_bound_of_continuousOn
    (hu₀ i).1.continuous.continuousOn
  choose Cw hCw using fun i => isCompact_univ.exists_bound_of_continuousOn
    (hw₀ i).1.continuous.continuousOn
  set W := ∑ i, (|Cu i| + |Cw i|) + 1
  have hW : 0 < W := by positivity
  have hWu : ∀ i x, ‖u₀ i x‖ ≤ W - 1 ∧ ‖w₀ i x‖ ≤ W - 1 := fun i x => by
    have h := Finset.single_le_sum (f := fun i => |Cu i| + |Cw i|)
      (fun i _ => by positivity) (Finset.mem_univ i)
    simp only [W, add_sub_cancel_right]
    constructor <;> linarith [hCu i x (mem_univ x), hCw i x (mem_univ x), le_abs_self (Cu i),
      le_abs_self (Cw i), abs_nonneg (Cu i), abs_nonneg (Cw i)]
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hvol : 0 ≤ vol := measureReal_nonneg
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set r := min 1 (ε / (2 * (3 * (2 * W) * vol + 1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  filter_upwards [hu, hw, hun r hr, hwn r hr] with z huz hwz hu' hw'
  have hc : ∀ {p : Form M}, IsConnection p → ∀ i, Continuous (p i) :=
    fun hp i => (hp i).1.continuous
  have h1 := l2Inner_add_smul_left e (hc huz) (hc hu₀) (hc hwz) 1 (-1)
  have h2 := l2Inner_add_smul_left e (hc hwz) (hc hw₀) (hc hu₀) 1 (-1)
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  have e₁ : (1 : ℝ) • u z + (-1 : ℝ) • u₀ = u z - u₀ := by module
  have e₂ : (1 : ℝ) • w z + (-1 : ℝ) • w₀ = w z - w₀ := by module
  rw [e₁] at h1
  rw [e₂, l2Inner_comm e (w z) u₀, l2Inner_comm e w₀ u₀] at h2
  have hwb : ∀ i x, ‖w z i x‖ ≤ W := fun i x => by
    linarith [norm_le_norm_add_norm_sub' (w z i x) (w₀ i x), hw' i x, (hWu i x).2,
      min_le_left 1 (ε / (2 * (3 * (2 * W) * vol + 1)))]
  have b1 := abs_l2Inner_le (e := e) (f := u z - u₀) (g := w z) hr.le hu' hwb
  have b2 := abs_l2Inner_le (e := e) (f := w z - w₀) (g := u₀) hr.le hw' fun i x =>
    (hWu i x).1.trans (sub_le_self W zero_le_one)
  rw [h1] at b1
  rw [h2] at b2
  have h3 : r * (2 * (3 * (2 * W) * vol + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [(abs_le.1 b1).1, (abs_le.1 b1).2, (abs_le.1 b2).1, (abs_le.1 b2).2]

end Forms

variable [ConnectedSpace M] (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    InstantonFloer.Closed.IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hindexTwo : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      (IsIndexTwoTrajectory P π p q w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2))
  (hη : 0 < η)
  (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
    0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
      2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)

include hπ hinv hone hindexTwo hη hquantum

/-- The second velocities of the normalised trajectories of index two have one bound. -/
theorem exists_bound_formVelocity_two_trajectoryModuli :
    ∃ K, 0 ≤ K ∧ ∀ (y : trajectoryModuli d η a c) t i z,
      ‖formVelocity (formVelocity (pathForm y.1)) t i z‖ ≤ K := by
  by_contra! hne
  choose y t i z hbad using fun n : ℕ => hne n (Nat.cast_nonneg n)
  choose A g hg hA hlost hy using fun n => (y n).2
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ :=
    exists_subseq_decay_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum hg hA hlost
  obtain ⟨n, hn⟩ := exists_nat_ge (|C 1 []| * 2)
  have hexp : ∀ s, Real.exp (-δ * |s|) ≤ 1 := fun s =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg s))
  have h0 := hbad (φ n)
  rw [show pathForm (y (φ n)).1 = A (φ n) from
    funext fun t => funext fun i => funext fun x => hy (φ n) t x i] at h0
  refine (h0.trans_le ?_).not_ge ((le_refl _).trans (hn.trans (Nat.cast_le.2 hφ.le_apply)))
  rcases hC with hC | ⟨S, -, -, hC⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left one_le_two (abs_nonneg _))
    rw [mul_one]
    simpa [OrientedFrame.iteratedDeriv] using (hC n 1 [] (t (φ n)) (i (φ n)) (z (φ n))).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hexp _)))
  · simpa [OrientedFrame.iteratedDeriv] using (hC n 1 [] (t (φ n)) (i (φ n)) (z (φ n))).trans
      (mul_le_mul (le_abs_self _) (show Real.exp (-δ * |t (φ n)|) +
          Real.exp (-δ * |t (φ n) - S n|) ≤ 2 by linarith [hexp (t (φ n)), hexp (t (φ n) - S n)])
        (add_pos (Real.exp_pos _) (Real.exp_pos _)).le (abs_nonneg _))

/-- **The vector fields move continuously** with the normalised trajectories of index two. -/
theorem eventually_norm_vectorField_sub_le_trajectoryModuli (x : trajectoryModuli d η a c)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, ∀ t i z,
      ‖vectorField P π (pathForm y.1 t) i z - vectorField P π (pathForm x.1 t) i z‖ ≤ ε := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_bound_formVelocity_two_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum (a := a)
      (c := c)
  set h := ε / (2 * (2 * K + 1)) with hhdef
  have hh : 0 < h := by positivity
  filter_upwards [eventually_norm_sub_le_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum x
    (show 0 < ε * h / 4 by positivity)] with y hy t i z
  obtain ⟨B, g, -, hB, -, hFB⟩ := y.2
  obtain ⟨B₀, g₀, -, hB₀, -, hFB₀⟩ := x.2
  have e₁ : pathForm y.1 = B := funext fun t => funext fun i => funext fun x => hFB t x i
  have e₀ : pathForm x.1 = B₀ := funext fun t => funext fun i => funext fun x => hFB₀ t x i
  have hs := isSmoothPath_of_isFlowLine hB.1
  have hs₀ := isSmoothPath_of_isFlowLine hB₀.1
  rw [e₁, e₀, ← formVelocity_of_isFlowLine hB.1, ← formVelocity_of_isFlowLine hB₀.1]
  refine (norm_deriv_sub_le_of_bound (u := fun s => B s i z - B₀ s i z)
    (fun s => (hasDerivAt_formVelocity hs s i z).sub (hasDerivAt_formVelocity hs₀ s i z))
    (fun s => (hasDerivAt_formVelocity (isSmoothPath_formVelocity hs) s i z).sub
      (hasDerivAt_formVelocity (isSmoothPath_formVelocity hs₀) s i z)) (K := 2 * K) hh
    (fun s => by rw [← hFB, ← hFB₀]; exact hy s z i) fun s => ?_).trans ?_
  · have h1 := hK y s i z
    have h2 := hK x s i z
    rw [e₁] at h1
    rw [e₀] at h2
    linarith [norm_sub_le (formVelocity (formVelocity B) s i z)
      (formVelocity (formVelocity B₀) s i z)]
  · have h1 : (2 * K) * h ≤ ε / 2 := by
      rw [hhdef, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h2 : 2 * (ε * h / 4) / h = ε / 2 := by field_simp; ring
    linarith

omit hπ hinv hone hindexTwo hη hquantum

omit [ConnectedSpace M] in
/-- **The derivative of a perturbation read along a curve** of normalised trajectories. -/
theorem hasDerivAt_eval_pathForm (Q : PerturbationFamily e) (ρ : Q.Element) (t : ℝ)
    {y : trajectoryModuli d η a c} {k : PairPath M} {G : ℝ → trajectoryModuli d η a c}
    (h0 : G 0 = y)
    (hlip : ∀ K, ∃ L : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-K) K, ∀ i z,
      ‖pathForm (G r).1 s i z - pathForm y.1 s i z‖ ≤ L * |r|)
    (hd : ∀ (t : ℝ) (h : Form M), IsConnection h →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (covDeriv e (pathForm y.1 t) ψ) h = 0) →
      HasDerivAt (fun r => l2Inner e (pathForm (G r).1 t) h) (l2Inner e (k t).2 h) 0) :
    HasDerivAt (fun r => Q.eval ρ (matForm (e.transition e) (pathForm (G r).1 t)))
      (l2Inner e (k t).2 (gradientReading Q e ρ (pathForm y.1 t))) 0 := by
  have hconn := fun F : trajectoryModuli d η a c =>
    isConnection_pathForm_of_mem_trajectoryModuli d F.1 F.2 t
  obtain ⟨C, hC0, hC⟩ := exists_bound_gradientReading Q ρ 1
  have hT : ∀ x a b, |e.transition e x a b| ≤ 1 := fun x a b => by
    simp only [transition_self_eq_one, Matrix.one_apply]
    split_ifs <;> simp
  set B := pathForm y.1 t
  set g := gradientReading Q e ρ B
  have hder := hd t g (isConnection_gradientReading Q e ρ (hconn y)) fun ψ hψ =>
    l2Inner_covDeriv_gradientReading Q e ρ (hconn y) hψ
  obtain ⟨L, hL⟩ := hlip |t|
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hder ⊢
  simp only [zero_add, h0] at hder ⊢
  refine ((Asymptotics.isLittleO_norm_right.1 ?_).add hder).congr' (f₁ := fun r =>
    (Q.eval ρ (matForm (e.transition e) (pathForm (G r).1 t)) -
      Q.eval ρ (matForm (e.transition e) B) -
      (l2Inner e (pathForm (G r).1 t) g - l2Inner e B g)) +
    (l2Inner e (pathForm (G r).1 t) g - l2Inner e B g - r • l2Inner e (k t).2 g))
    (.of_forall fun r => by ring) EventuallyEq.rfl
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun r : ℝ => r * r)
    (Asymptotics.IsBigO.of_bound (C * L ^ 2) ?_) ?_
  · filter_upwards [hL] with r hr
    have hb := (hC e hT B (hconn y)).2 (pathForm (G r).1 t - B) (|L| * |r|)
      ((hconn _).sub (hconn y)) (by positivity) fun i z =>
        (hr t ⟨neg_abs_le t, le_abs_self t⟩ i z).trans
          (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg r))
    rw [l2Inner_pathForm_sub _ _ _ fun i =>
      (isConnection_gradientReading Q e ρ (hconn y) i).1.continuous]
    have hb' := hb.2
    rw [add_sub_cancel] at hb'
    refine hb'.trans_eq ?_
    rw [mul_pow, sq_abs, sq_abs, Real.norm_eq_abs, abs_mul, abs_mul_abs_self]
    ring
  · simpa [sq] using ((Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two).norm_right)

omit [T2Space M] [ConnectedSpace M] in
/-- Perturbations read at a time are continuous on the moduli space. -/
theorem continuous_eval_pathForm (Q : PerturbationFamily e) (ρ : Q.Element) (t : ℝ) :
    Continuous fun y : trajectoryModuli d η a c =>
      Q.eval ρ (matForm (e.transition e) (pathForm y.1 t)) := by
  have hconn := fun F : trajectoryModuli d η a c =>
    isConnection_pathForm_of_mem_trajectoryModuli d F.1 F.2 t
  obtain ⟨C, hC0, hC⟩ := exists_bound_gradientReading Q ρ 1
  have hT : ∀ x a b, |e.transition e x a b| ≤ 1 := fun x a b => by
    simp only [transition_self_eq_one, Matrix.one_apply]
    split_ifs <;> simp
  refine continuous_iff_continuousAt.2 fun y => Metric.tendsto_nhds.2 fun ε hε => ?_
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hvol : 0 ≤ vol := measureReal_nonneg
  set r := min 1 (ε / (2 * (C + 3 * C * vol + 1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  filter_upwards [eventually_norm_pathForm_sub_le (X := trajectoryModuli d η a c)
    (Z := fun z => z.1) (s := univ) continuous_subtype_val.continuousOn (mem_univ y) t hr
    |>.filter_mono (by rw [nhdsWithin_univ])] with z hz
  obtain ⟨hg, hb⟩ := hC e hT _ (hconn y)
  have h1 := (hb (pathForm z.1 t - pathForm y.1 t) r ((hconn z).sub (hconn y)) hr.le hz).2
  rw [add_sub_cancel] at h1
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have h2 := abs_l2Inner_le (e := e) (f := pathForm z.1 t - pathForm y.1 t)
    (g := gradientReading Q e ρ (pathForm y.1 t)) hr.le hz hg
  have h3 : r * (2 * (C + 3 * C * vol + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h4 : r ^ 2 ≤ r := by
    nlinarith [min_le_left 1 (ε / (2 * (C + 3 * C * vol + 1)))]
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [(abs_le.1 h1).1, (abs_le.1 h1).2, (abs_le.1 h2).1, (abs_le.1 h2).2,
    mul_le_mul_of_nonneg_left h4 hC0]

omit [T2Space M] [ConnectedSpace M] in
/-- A positive multiple of a positive tangent is positive. -/
theorem IsPositiveTangent.smul {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} {k : PairPath M} {p : ℝ} (hp : 0 < p)
    (h : IsPositiveTangent d a c F k) : IsPositiveTangent d a c F (p • k) := by
  obtain ⟨B, g, hg, hB, hFB, hks, hkL, b, hbn, hbm, hbf, hbs, hbd⟩ := h
  have hmem : ∀ {u : PairPath M}, u ∈ sections e ↔ u ∈ sectionsSubmodule e := fun {u} => by
    rw [← coe_sectionsSubmodule, SetLike.mem_coe]
  have hk' : k ∈ orientationSubmodule e :=
    sectionsSubmodule_le_orientationSubmodule (hmem.1 hks)
  refine ⟨B, g, hg, hB, hFB, hmem.2 ((sectionsSubmodule e).smul_mem p (hmem.1 hks)), ?_,
    b, hbn, hbm, hbf, hbs, ?_⟩
  · have hlm := isLinearMap_linearizedOperator (P := P) (π := π) hB.1
      (sectionsSubmodule_le_smoothPaths (e := e))
    have h1 := hlm.map_smul p ⟨k, hmem.1 hks⟩
    simpa [hkL] using h1
  · rw [hbf.2.2.2.2.1 p k hk']
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A pairing with a multiple of a section. -/
theorem l2Inner_smul_snd (p : ℝ) (k : PairPath M) (t : ℝ) (h : Form M) :
    l2Inner e ((p • k) t).2 h = p * l2Inner e (k t).2 h := by
  simp [l2Inner, inner_smul_left, ← Finset.mul_sum, integral_const_mul]

include hπ hinv hone hindexTwo hη hquantum

/-- **The curves through the normalised trajectories of index two**, from positive tangents which
move continuously and, at each of them, a curve of trajectories with such a tangent. -/
theorem exists_indexTwoCurves (hS : HasSwitchTheory P π)
    (hpos : ∀ y : trajectoryModuli d η a c, ∃ k, IsPositiveTangent d a c y.1 k)
    (hraw : ∀ (y : trajectoryModuli d η a c) (k : PairPath M), IsPositiveTangent d a c y.1 k →
      ∃ (Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (s : ℝ), 0 < s ∧ Z 0 = y.1 ∧
        ContinuousOn Z (Icc (-s) s) ∧
        (∀ r ∈ Icc (-s) s, ∃ g ∈ gaugeGroup M,
          IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) (pathForm (Z r)) ∧
            η < perturbedChernSimons P π (d.rep a) -
              perturbedChernSimons P π (gaugeTransform e g (d.rep c))) ∧
        (∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i z,
          ‖vectorField P π (pathForm (Z r) t) i z - vectorField P π (pathForm y.1 t) i z‖ ≤ ε) ∧
        (∀ K, ∃ L : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-K) K, ∀ i z,
          ‖pathForm (Z r) t i z - pathForm y.1 t i z‖ ≤ L * |r|) ∧
        ∀ t h, IsConnection h →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner e (covDeriv e (pathForm y.1 t) ψ) h = 0) →
          HasDerivAt (fun r => l2Inner e (pathForm (Z r) t) h) (l2Inner e (k t).2 h) 0)
    (hnear : ∀ (x : trajectoryModuli d η a c) (k : PairPath M), IsPositiveTangent d a c x.1 k →
      ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y : trajectoryModuli d η a c,
        (∀ t z i, ‖y.1 (t, z) i - x.1 (t, z) i‖ ≤ δ) → ∃ k₂, IsPositiveTangent d a c y.1 k₂ ∧
          ∀ t, l2Inner e ((k₂ t).2 - (k t).2) ((k₂ t).2 - (k t).2) ≤ ε) :
    ∃ G : trajectoryModuli d η a c → ℝ → trajectoryModuli d η a c,
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ k, IsPositiveTangent d a c (G x r).1 k ∧
        ∀ (t : ℝ) (h : Form M), IsConnection h →
          (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner e (covDeriv e (pathForm (G x r).1 t) ψ) h = 0) →
          HasDerivAt (fun s => l2Inner e (pathForm (G x s).1 t) h) (l2Inner e (k t).2 h) r) ∧
      ∀ x, ∃ k, IsPositiveTangent d a c x.1 k ∧
        ∀ (ρ : ℝ → ℝ) (R t : ℝ) (V : ℝ → Form M), Continuous ρ → (∀ s, R < |s| → ρ s = 0) →
          (∀ i, Continuous fun p : ℝ × M => V p.1 i p.2) →
          (∀ s, |s| ≤ R → IsConnection (V (t + s)) ∧
            ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
              l2Inner e (covDeriv e (pathForm x.1 (t + s)) ψ) (V (t + s)) = 0) →
          HasDerivAt (fun r => neckPhase e ρ 1 (fun _ => V) t (G x r).1)
            (-∫ s, ρ s * l2Inner e (k (t + s)).2 (V (t + s))) 0 := by
  obtain ⟨Q⟩ := InstantonFloer.Closed.nonempty_perturbationSpace (e := e)
  have hnormal := fun y => (hpos y).elim fun _ h => exists_isPositiveTangent_normal hη y h
  choose k hk hnorm using hnormal
  have hcurve := fun y => (hraw y (k y) (hk y)).elim fun Z hZ => hZ.elim
    fun s ⟨hs, h0, hc, hi, hv, hl, hd⟩ =>
      exists_normalisedCurve hη y (hnorm y) h0 hs hc hi hv hl hd
  choose Γ r₁ hr₁ hΓc h0 hderiv hphase hlip using hcurve
  have hcont : ∀ y, ∀ᶠ r in 𝓝 (0 : ℝ), ContinuousAt (Γ y) r := fun y =>
    Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.2 (hr₁ y)) (hr₁ y)) fun r hr =>
      (hΓc y).continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hchart : ∀ x, ∃ G : ℝ → trajectoryModuli d η a c,
      ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧
      (∀ ε, 0 < ε → ε ≤ 1 → G '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1, ∃ (ψ : ℝ → ℝ) (p : ℝ), 0 < p ∧ ψ r = 0 ∧ HasDerivAt ψ p r ∧
        ∀ᶠ s in 𝓝 r, G s = Γ (G r) (ψ s) := fun x => by
    obtain ⟨t, h, hh, horth, -, hpos⟩ := exists_readingForm_trajectory hS x
    have hconn := fun (F : trajectoryModuli d η a c) s =>
      isConnection_pathForm_of_mem_trajectoryModuli d F.1 F.2 s
    have hkc : ∀ {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} {u : PairPath M}, IsPositiveTangent d a c F u →
        ∀ s, IsConnection (u s).2 := fun hu s => by
      obtain ⟨-, -, -, -, -, hus, -⟩ := hu
      exact fun i => ⟨contMDiff_slice (F := fun r x => (_ : PairPath M) r |>.2 i x) (hus.2.1 i) s,
        fun x => (hus.2.2.1 s x).2 i⟩
    have hirr : IsIrreducible e (pathForm x.1 t) := by
      obtain ⟨B, g, hg, hB, -, hFB⟩ := x.2
      rw [show pathForm x.1 t = B t from funext fun i => funext fun z => hFB t z i]
      exact isIrreducible_flowLine_of_start hB.1 (isConnection_rep d a)
        (isConnection_gaugeTransform e hg (isConnection_rep d c)) (isIrreducible_rep d a) t
    set Qf := Q.toPerturbationFamily
    obtain ⟨ρ, hρ⟩ := exists_gradientReading_pos e Q (hconn x t) hirr (hkc (hk x) t) (by
      rintro ⟨ψ, hψ, -, hψe⟩
      exact (hpos _ (hk x)).ne' (by rw [hψe]; exact horth ψ hψ))
    set g := fun y : trajectoryModuli d η a c => gradientReading Qf e ρ (pathForm y.1 t)
    set V := fun (y : trajectoryModuli d η a c) s => vectorField P π (pathForm y.1 s)
    have hVc := fun y s => isConnection_vectorField P π (hconn y s)
    have hgc := fun y => isConnection_gradientReading Qf e ρ (hconn y t)
    -- continuity at the point
    have hgn : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ i z, ‖g y i z - g x i z‖ ≤ ε := fun ε hε => by
      obtain ⟨C, hC0, hC⟩ := exists_bound_gradientReading Qf ρ 1
      filter_upwards [eventually_norm_sub_le_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum
        x (show 0 < ε / (C + 1) by positivity)] with y hy i z
      have h1 := ((hC e (fun x a b => by
        simp only [transition_self_eq_one, Matrix.one_apply]; split_ifs <;> simp) _ (hconn x t)).2
          (pathForm y.1 t - pathForm x.1 t) (ε / (C + 1)) ((hconn y t).sub (hconn x t))
          (by positivity) fun i z => hy t z i).1 i z
      rw [add_sub_cancel] at h1
      refine h1.trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hVn : ∀ s, ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ i z, ‖V y s i z - V x s i z‖ ≤ ε := fun s ε hε =>
      (eventually_norm_vectorField_sub_le_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum
        x hε).mono fun y hy => hy s
    have hVV : 0 < l2Inner e (V x 0) (V x 0) := by
      refine (l2Inner_self_nonneg _).lt_of_ne fun h' => ?_
      obtain ⟨B, g₁, hg₁, hB, hlost, hFB⟩ := x.2
      have hx0 : pathForm x.1 0 = B 0 := funext fun i => funext fun z => hFB 0 z i
      refine formVelocity_ne_zero_of_isFlowLine hB.1 (fun he => ?_) 0 ?_
      · obtain ⟨s, hs⟩ : ∃ s, B s ≠ gaugeTransform e g₁ (d.rep c) := by
          refine ⟨0, fun hB0 => ?_⟩
          rw [hB0, ← he, sub_self] at hlost
          exact hη.ne' hlost.symm
        have := perturbedChernSimons_lt_of_ne_right hB.1 (isConnection_rep d a)
          (isConnection_gaugeTransform e hg₁ (isConnection_rep d c)) ⟨s, hs⟩
        rw [← he] at this
        exact lt_irrefl _ this
      · rw [formVelocity_of_isFlowLine hB.1, ← hx0]
        exact eq_zero_of_l2Inner_self_eq_zero (fun i => (hVc x 0 i).1.continuous) h'.symm
    -- the limits
    have hden := tendsto_l2Inner_of_norm_sub_le (e := e) (hVc x 0) (hVc x 0)
      (.of_forall fun y => hVc y 0) (.of_forall fun y => hVc y 0) (hVn 0) (hVn 0)
    have hC := tendsto_l2Inner_of_norm_sub_le (e := e) (hVc x t) (hgc x)
      (.of_forall fun y => hVc y t) (.of_forall hgc) (hVn t) hgn
    have hA := tendsto_l2Inner_of_norm_sub_le (e := e) (hkc (hk x) t) (hgc x)
      (.of_forall fun _ : trajectoryModuli d η a c => hkc (hk x) t) (.of_forall hgc)
      (fun ε hε => .of_forall fun _ i z => by simp [hε.le]) hgn
    have hN := tendsto_l2Inner_of_norm_sub_le (e := e) (hVc x 0) (hkc (hk x) 0)
      (.of_forall fun y => hVc y 0) (.of_forall fun _ : trajectoryModuli d η a c => hkc (hk x) 0)
      (hVn 0) fun ε hε => .of_forall fun _ i z => by simp [hε.le]
    rw [l2Inner_comm, hnorm x] at hN
    have hgg := tendsto_l2Inner_of_norm_sub_le (e := e) (hgc x) (hgc x) (.of_forall hgc)
      (.of_forall hgc) hgn hgn
    set q := l2Inner e ((k x) t).2 (g x)
    have hq : 0 < q := by simpa only [q, g, Qf] using hρ
    set D := l2Inner e (V x 0) (V x 0)
    set W := √(D + 1) + √(l2Inner e (g x) (g x) + 1)
    set C₀ := |l2Inner e (V x t) (g x)| + 1
    set ε₀ := q / (8 * (W + 1) * (1 + C₀ * (2 / D)))
    have hW : 0 ≤ W := by positivity
    have hε₀ : 0 < ε₀ := by positivity
    obtain ⟨δ, hδ, hδk⟩ := hnear x (k x) (hk x) (ε₀ ^ 2) (by positivity)
    -- positive derivatives nearby
    have hev : ∀ᶠ y in 𝓝 x, ∃ q' > 0,
        HasDerivAt (fun r => Qf.eval ρ (matForm (e.transition e) (pathForm (Γ y r).1 t))) q' 0 := by
      filter_upwards [eventually_norm_sub_le_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum
          x hδ, hden.eventually (Ioo_mem_nhds (half_lt_self hVV) (lt_add_one D)),
        hA.eventually (lt_mem_nhds (half_lt_self hq)),
        (hC.abs).eventually (gt_mem_nhds (lt_add_one _)),
        (hN.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < ε₀ by simpa using hε₀)),
        hgg.eventually (gt_mem_nhds (lt_add_one _))] with y hy hD hAy hCy hNy hGy
      refine ⟨_, ?_, hasDerivAt_eval_pathForm d Qf ρ t (h0 y) (hlip y) (hderiv y)⟩
      obtain ⟨k₂, hk₂, hk₂n⟩ := hδk y hy
      obtain ⟨r, s, hs, hr⟩ := exists_eq_smul_add_smul_of_isPositiveTangent hS hk₂ (hk y)
      obtain ⟨B, g₁, -, hB, -, hFB⟩ := y.2
      have hyB : pathForm y.1 = B := funext fun t => funext fun i => funext fun z => hFB t z i
      have hky : ∀ u, ((k y) u).2 = r • V y u + s • (k₂ u).2 := fun u => by
        rw [hr, hyB]
        show r • (velocity B u).2 + s • (k₂ u).2 = _
        rw [show (velocity B u).2 = vectorField P π (B u) from formVelocity_of_isFlowLine hB.1 u,
          ← hyB]
      have hlin : ∀ u w, IsConnection w → l2Inner e ((k y) u).2 w =
          r * l2Inner e (V y u) w + s * l2Inner e (k₂ u).2 w := fun u w hw => by
        rw [hky, l2Inner_add_smul_left e (fun i => (hVc y u i).1.continuous)
          (fun i => (hkc hk₂ u i).1.continuous) fun i => (hw i).1.continuous]
      have hdiff : ∀ u w, IsConnection w →
          |l2Inner e (k₂ u).2 w - l2Inner e ((k x) u).2 w| ≤ ε₀ * √(l2Inner e w w) :=
        fun u w hw => by
          have h1 := l2Inner_add_smul_left e (fun i => (hkc hk₂ u i).1.continuous)
            (fun i => (hkc (hk x) u i).1.continuous) (fun i => (hw i).1.continuous) 1 (-1)
          rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1
          rw [← h1, show (1 : ℝ) • (k₂ u).2 + (-1 : ℝ) • ((k x) u).2 =
            (k₂ u).2 - ((k x) u).2 by module]
          refine (abs_l2Inner_le_sqrt_mul ((hkc hk₂ u).sub (hkc (hk x) u)) hw).trans
            (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
          rw [← Real.sqrt_sq hε₀.le]
          exact Real.sqrt_le_sqrt (hk₂n u)
      have hn := hnorm y
      rw [hlin 0 _ (hVc y 0)] at hn
      rw [hlin t _ (hgc y)]
      set μ := l2Inner e (k₂ 0).2 (V y 0) / l2Inner e (V y 0) (V y 0) with hμ
      have hDy : 0 < l2Inner e (V y 0) (V y 0) := (half_pos hVV).trans hD.1
      have hr' : r = -(s * μ) := by
        rw [hμ]; field_simp; linarith
      rw [hr', show -(s * μ) * l2Inner e (V y t) (g y) + s * l2Inner e (k₂ t).2 (g y) =
        s * (l2Inner e (k₂ t).2 (g y) - μ * l2Inner e (V y t) (g y)) by ring]
      refine mul_pos hs ?_
      have hWb : ∀ {p : ℝ}, p < D + 1 ∨ p < l2Inner e (g x) (g x) + 1 → √p ≤ W := fun h => by
        rcases h with h | h
        · exact (Real.sqrt_le_sqrt h.le).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        · exact (Real.sqrt_le_sqrt h.le).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      have h1 := (hdiff t _ (hgc y)).trans
        (mul_le_mul_of_nonneg_left (hWb (.inr hGy)) hε₀.le)
      have h2 := (hdiff 0 _ (hVc y 0)).trans
        (mul_le_mul_of_nonneg_left (hWb (.inl hD.2)) hε₀.le)
      rw [l2Inner_comm e ((k x) 0).2] at h2
      have hμb : |μ| ≤ ε₀ * (W + 1) * (2 / D) := by
        rw [hμ, abs_div, abs_of_pos hDy, div_le_iff₀ hDy]
        have h3 : |l2Inner e (k₂ 0).2 (V y 0)| ≤ ε₀ * (W + 1) := by
          linarith [(abs_sub_abs_le_abs_sub (l2Inner e (k₂ 0).2 (V y 0))
            (l2Inner e (V y 0) ((k x) 0).2)).trans h2]
        rw [mul_assoc (ε₀ * (W + 1))]
        refine h3.trans (le_mul_of_one_le_right (by positivity) ?_)
        rw [div_mul_eq_mul_div, le_div_iff₀ hVV]
        linarith [hD.1]
      have h4 : |μ * l2Inner e (V y t) (g y)| ≤ ε₀ * (W + 1) * (2 / D) * C₀ := by
        rw [abs_mul]
        exact mul_le_mul hμb hCy.le (abs_nonneg _) (by positivity)
      have h5 : ε₀ * (W + 1) + ε₀ * (W + 1) * (2 / D) * C₀ ≤ q / 8 := by
        rw [show ε₀ * (W + 1) + ε₀ * (W + 1) * (2 / D) * C₀ =
          ε₀ * ((W + 1) * (1 + C₀ * (2 / D))) by ring]
        simp only [ε₀]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith [(abs_le.1 h1).1, (abs_le.1 h4).2]
    obtain ⟨U, hU, Ph, hPh, hPhi⟩ :=
      exists_injOn_reading_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum x
    obtain ⟨G, g1, g2, g3, g4, -, g6⟩ := exists_readingChart (U := U ∩ {y | ∃ q' > 0,
        HasDerivAt (fun r => Qf.eval ρ (matForm (e.transition e) (pathForm (Γ y r).1 t))) q' 0})
      (inter_mem hU hev) (hPh.mono inter_subset_left) (hPhi.mono inter_subset_left)
      (continuous_eval_pathForm d Qf ρ t).continuousOn Γ
      fun y hy => ⟨h0 y, hcont y, hy.2⟩
    exact ⟨G, g1, g2, g3, g4, g6⟩
  choose G g1 g2 g3 g4 g6 using hchart
  refine ⟨G, g1, g2, g3, g4, fun x => ?_, fun x => ?_⟩
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with r hr
    obtain ⟨ψ, p, hp, hψ, hψd, heq⟩ := g6 x r hr
    refine ⟨p • k (G x r), IsPositiveTangent.smul d hp (hk _), fun t h hh horth => ?_⟩
    have hd := hderiv (G x r) t h hh horth
    rw [← hψ] at hd
    refine ((hd.comp r hψd).congr_of_eventuallyEq (heq.mono fun s hs => ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, hs]
    · rw [l2Inner_smul_snd]; ring
  · obtain ⟨ψ, p, hp, hψ, hψd, heq⟩ := g6 x 0 ⟨by norm_num, by norm_num⟩
    rw [g3] at heq
    refine ⟨p • k x, IsPositiveTangent.smul d hp (hk x), fun ρ R t V hρ hρR hV horth => ?_⟩
    have hd := hphase x ρ R t V hρ hρR hV horth
    rw [← hψ] at hd
    refine ((hd.comp 0 hψd).congr_of_eventuallyEq (heq.mono fun s hs => ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, hs]
    · simp only [l2Inner_smul_snd, mul_left_comm _ p, integral_const_mul]
      ring

end FarTopology.InstantonClosed

end
