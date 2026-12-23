/-
Perturbed anti-self-dual connections of finite energy on the cylinder, in any gauge.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FiniteEnergy
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.FurtherNotions.InstantonFloer.CylinderModuli

/-!
# Finite energy

Where all critical points are non-degenerate, a perturbed anti-self-dual connection on `ℝ × M` has
finite energy exactly when in some gauge it approaches two critical points exponentially with all
derivatives.  So the moduli spaces of trajectories consist of the gauge classes of the solutions of
finite energy.

## Main results

* `FurtherNotions.InstantonFloer.IsCylinderSolution.cylinderTransform`: the equation is gauge invariant.
* `FurtherNotions.InstantonFloer.integrable_energy_iff`: the solutions of finite energy.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherNotions.InstantonFloer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {P : PerturbationFamily e} {π : P.Element}
  {u : ℝ → M → ℍ[ℝ]} {X : PairPath M}

/-- The field of the equation is covariant. -/
theorem orientedField_gaugeTransform {oY : Manifold.Orientation (𝓡 3) M} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {A : Form M} (hA : IsConnection A) (a : Fin 3) (x : M) :
    orientedField P π oY (gaugeTransform e g A) a x =
      star (g x) * orientedField P π oY A a x * g x := by
  have h : vectorField P π (gaugeTransform e g A) a x =
      star (g x) * vectorField P π A a x * g x := by
    simp only [vectorField, Pi.add_apply, starCurvature_gaugeTransform e hg hA,
      P.gradient_gaugeTransform π hg hA, ← add_mul, ← mul_add]
  simp only [orientedField, h]
  split_ifs <;> simp

/-- **The equation of perturbed instantons is gauge invariant.** -/
theorem IsCylinderSolution.cylinderTransform {oY : Manifold.Orientation (𝓡 3) M}
    (h : IsCylinderSolution P π oY X) (hu : IsSmoothFamily u) (hu1 : ∀ t x, ‖u t x‖ = 1) :
    IsCylinderSolution P π oY (cylinderTransform e u X) := by
  have hug := mem_gaugeGroup_of_isSmoothFamily hu hu1
  have hinv : ∀ t x, (u t x)⁻¹ = star (u t x) := fun t => inv_eq_star_of_mem_gaugeGroup (hug t)
  have hs := isSmoothFamily_star hu
  have hA := fun t => isConnection_gaugeTransform e (hug t) (h.isConnection t)
  have hsmooth : ∀ {f k : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f → IsSmoothFamily k →
      IsSmoothFamily fun t x => (u t x)⁻¹ * f t x * u t x + (u t x)⁻¹ * k t x := fun hf hk => by
    simp only [hinv]
    exact (isSmoothFamily_mul (isSmoothFamily_mul hs hf) hu).add (isSmoothFamily_mul hs hk)
  refine ⟨hsmooth h.smooth_fst (isSmoothFamily_familyTimeDeriv hu), fun a =>
    hsmooth (h.smooth_snd a) (isSmoothFamily_familyFrameDeriv hu a),
    fun t x => ⟨?_, fun a => (hA t a).2 x⟩, fun t a x => ?_⟩
  · show ((u t x)⁻¹ * (X t).1 x * u t x + (u t x)⁻¹ * deriv (fun s => u s x) t).re = 0
    rw [hinv, Quaternion.re_add, re_star_mul_mul (star_mul_of_mem_gaugeGroup (hug t) x),
      (h.re_eq_zero t x).1, zero_add]
    exact SingularInstanton.re_star_mul_deriv (fun s => hu1 s x) (hasDerivAt_familyTimeDeriv hu t x)
  · show timeCurvature e _ t a x + orientedField P π oY (gaugeTransform e (u t) (X t).2) a x = 0
    rw [timeCurvature_cylinderTransform hu hug h.smooth_fst h.smooth_snd,
      orientedField_gaugeTransform (hug t) (h.isConnection t), ← add_mul, ← mul_add,
      h.antiSelfDual, mul_zero, zero_mul]

omit [CompactSpace M] in
/-- The energy density is gauge invariant. -/
theorem energy_cylinderTransform {oY : Manifold.Orientation (𝓡 3) M}
    (h : IsCylinderSolution P π oY X) (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M)
    (t : ℝ) :
    l2Inner e (timeCurvature e (cylinderTransform e u X) t)
        (timeCurvature e (cylinderTransform e u X) t) =
      l2Inner e (timeCurvature e X t) (timeCurvature e X t) := by
  simp only [l2Inner, real_inner_self_eq_norm_sq,
    timeCurvature_cylinderTransform hu hug h.smooth_fst h.smooth_snd, norm_mul, norm_star,
    (hug t).2, one_mul, mul_one]

omit [CompactSpace M] in
/-- The energy density in a temporal gauge is that of the path of connections. -/
theorem energy_temporal {oY : Manifold.Orientation (𝓡 3) M} (h : IsCylinderSolution P π oY X)
    (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : cylinderTransform e u X = fun t => (0, A t)) (t : ℝ) :
    l2Inner e (formVelocity A t) (formVelocity A t) =
      l2Inner e (timeCurvature e X t) (timeCurvature e X t) := by
  rw [← energy_cylinderTransform h hu hug, hA,
    show timeCurvature e (fun t => (0, A t)) t = formVelocity A t from
      funext fun a => funext fun x => timeCurvature_temporal A t a x]

variable [T2Space M] [ConnectedSpace M]

/-- **Finite energy**: where all critical points are non-degenerate, a perturbed anti-self-dual
connection on `ℝ × M` has finite energy if and only if in some gauge it approaches two critical
points, exponentially with all derivatives. -/
theorem integrable_energy_iff (hnd : ∀ γ ∈ criticalSet P π, IsNondegenerate P π γ)
    (hX : IsCylinderSolution P π (-o) X) :
    (Integrable fun t => l2Inner e (timeCurvature e X t) (timeCurvature e X t)) ↔
      ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π, ∃ u : ℝ → M → ℍ[ℝ], IsSmoothFamily u ∧
        (∀ t x, ‖u t x‖ = 1) ∧ IsCylinderInstanton P π (-o) α β (cylinderTransform e u X) := by
  constructor
  · intro hE
    obtain ⟨u, hu, -, hu1, hud⟩ := exists_unitSolution (c := fun t x => -(X t).1 x)
      hX.smooth_fst.neg fun t x => by simp [(hX.re_eq_zero t x).1]
    have hug := mem_gaugeGroup_of_isSmoothFamily hu hu1
    set A : ℝ → Form M := fun t => gaugeTransform e (u t) (X t).2
    have hA : cylinderTransform e u X = fun t => (0, A t) := funext fun t =>
      Prod.ext (funext fun x => by
        simp only [InstantonFloer.cylinderTransform, (hud t x).deriv, Pi.zero_apply]
        noncomm_ring) rfl
    have hY := hX.cylinderTransform hu hu1
    rw [hA] at hY
    have hflow : ∀ t, formVelocity A t = vectorField P π (A t) := fun t =>
      funext fun a => funext fun x => by
        have h := hY.antiSelfDual t a x
        rw [timeCurvature_temporal, orientedField_opposite] at h
        exact eq_of_sub_eq_zero h
    -- the functional drops by the energy
    have hdrop : ∀ s t, s ≤ t →
        |perturbedChernSimons P π (A s) - perturbedChernSimons P π (A t)| ≤
          (∫ t, l2Inner e (timeCurvature e X t) (timeCurvature e X t)) / (2 * Real.pi ^ 2) :=
      fun s t hst => by
        have h := integral_Icc_energy hY.smooth_snd hY.isConnection hst fun r _ => hflow r
        simp only [energy_temporal hX hu hug hA] at h
        have h1 : 0 ≤ ∫ r in Icc s t, l2Inner e (timeCurvature e X r) (timeCurvature e X r) :=
          integral_nonneg fun _ => l2Inner_self_nonneg _
        have h2 := setIntegral_le_integral hE (s := Icc s t)
          (.of_forall fun _ => l2Inner_self_nonneg _)
        rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < 2 * Real.pi ^ 2 by positivity),
          ← abs_mul, mul_comm, ← h, abs_of_nonneg h1]
        exact h2
    obtain ⟨α, hα, β, hβ, h⟩ := exists_isFlowLine_of_bounded_chernSimons hnd hY.smooth_snd
      hY.isConnection hflow (m := |perturbedChernSimons P π (A 0)| +
        (∫ t, l2Inner e (timeCurvature e X t) (timeCurvature e X t)) / (2 * Real.pi ^ 2))
      fun t => by
        rcases le_total 0 t with ht | ht
        · have := hdrop 0 t ht
          rw [abs_sub_comm] at this
          linarith [abs_sub_abs_le_abs_sub (perturbedChernSimons P π (A t))
            (perturbedChernSimons P π (A 0))]
        · linarith [hdrop t 0 ht, abs_sub_abs_le_abs_sub (perturbedChernSimons P π (A t))
            (perturbedChernSimons P π (A 0))]
    exact ⟨α, hα, β, hβ, u, hu, hu1, by
      rwa [hA, isCylinderInstanton_temporal_iff, isInstanton_opposite_iff]⟩
  · rintro ⟨α, hα, β, hβ, u, hu, hu1, hY⟩
    obtain ⟨v, g, A, hv, hvg, -, hg, hA, hflow⟩ := hY.exists_temporal hα.1 hβ.1
    refine (integral_energy hflow hα.1 (isConnection_gaugeTransform e hg hβ.1)).1.congr
      (.of_forall fun t => (energy_temporal hY.toIsCylinderSolution hv hvg hA t).trans ?_)
    exact energy_cylinderTransform hX hu (mem_gaugeGroup_of_isSmoothFamily hu hu1) t

end FurtherNotions.InstantonFloer

end
