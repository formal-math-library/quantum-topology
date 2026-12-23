/-
A small gauge moves a near path into a slice and keeps it near.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CoulombSlice
import Canon.InstantonFloer.Closed.Proofs.Generic.Nondegenerate
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets

/-!
# Near paths in a slice

The velocities of a path with ends decay exponentially with all derivatives.  If a path with ends
is near such a path `u`, with the velocities near in a larger weight, then a small gauge constant
in time moves its early end into the slice at that of `u`, and the weighted velocities stay near
those of `u`.

## Main results

* `FarTopology.InstantonClosed.exists_velocity_decay_of_endPath`: the decay.
* `FarTopology.InstantonClosed.exists_gauge_slice_near`: the gauge.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- **The velocities of a path with ends decay** at one rate with all derivatives. -/
theorem exists_velocity_decay_of_endPath {α β : Form M} {A : ℝ → Form M}
    (h : IsEndPath e α β A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j n, ∃ C : ℝ, 0 ≤ C ∧ ∀ t a x, ∀ w : List (Fin 3), w.length ≤ n →
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t a) x‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨-, -, ⟨δ₁, hδ₁, h₁⟩, δ₂, hδ₂, h₂⟩ := h
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun j n => ?_⟩
  choose C₁ hC₁ using h₁ (j + 1)
  choose C₂ hC₂ using h₂ (j + 1)
  set W := (List.finite_length_le (Fin 3) n).toFinset
  refine ⟨∑ w ∈ W, (|C₁ w| + |C₂ w|), by positivity, fun t a x w hw => ?_⟩
  have hexp : ∀ {d : ℝ}, min δ₁ δ₂ ≤ d →
      Real.exp (-d * |t|) ≤ Real.exp (-min δ₁ δ₂ * |t|) := fun {d} hd =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hd) (abs_nonneg t))
  have hW : |C₁ w| + |C₂ w| ≤ ∑ w ∈ W, (|C₁ w| + |C₂ w|) :=
    Finset.single_le_sum (f := fun w => |C₁ w| + |C₂ w|) (fun _ _ => by positivity)
      ((List.finite_length_le (Fin 3) n).mem_toFinset.2 hw)
  rcases le_total t 0 with ht | ht
  · have h := (hC₁ w t ht x).2 a
    rw [timeDeriv_iterate_sub] at h
    refine h.trans (mul_le_mul ((le_abs_self _).trans ?_) (hexp (min_le_left _ _))
      (Real.exp_pos _).le (by positivity))
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hW
  · have h := (hC₂ w t ht x).2 a
    rw [timeDeriv_iterate_sub] at h
    refine h.trans (mul_le_mul ((le_abs_self _).trans ?_) (hexp (min_le_right _ _))
      (Real.exp_pos _).le (by positivity))
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hW

variable [ConnectedSpace M]

/-- The logarithmic weight is below the linear one. -/
theorem weightLog_le_mul_abs {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : weightLog r t ≤ r * |t| := by
  refine mul_le_mul_of_nonneg_left ?_ hr
  rw [Real.log_le_iff_le_exp (Real.cosh_pos t), Real.cosh_eq]
  nlinarith [Real.exp_le_exp.2 (le_abs_self t), Real.exp_le_exp.2 (neg_le_abs t)]

/-- Conjugation by a gauge near one moves the third jets little. -/
theorem exists_jetNorm_conj_sub_le (e : OrientedFrame o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y X : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ y →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X → jetNorm e.toFun 3 y ≤ 1 →
        jetNorm e.toFun 3 (fun x => star (1 + y x) * X x * (1 + y x) - X x) ≤
          C * jetNorm e.toFun 3 y * jetNorm e.toFun 3 X := by
  obtain ⟨A₁, hA₁, h₁⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]) 3 (by norm_num)
  obtain ⟨A₂, hA₂, h₂⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin
    starMulCLM 3 (by norm_num)
  refine ⟨A₁ + A₂ + A₂ * A₁, by positivity, fun y X hy hX hy1 => ?_⟩
  set P₁ := fun x => starMulCLM (y x) (X x)
  set P₂ := fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (X x) (y x)
  set P₃ := fun x => starMulCLM (y x) (P₂ x)
  have hP₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ P₁ := Manifold.contMDiff_bilin starMulCLM hy hX
  have hP₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ P₂ := Manifold.contMDiff_bilin _ hX hy
  have hP₃ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ P₃ := Manifold.contMDiff_bilin starMulCLM hy hP₂
  rw [show (fun x => star (1 + y x) * X x * (1 + y x) - X x) = P₁ + P₂ + P₃ from funext fun x => by
    simp only [P₁, P₂, P₃, Pi.add_apply, starMulCLM_apply, ContinuousLinearMap.mul_apply',
      star_add, star_one]
    noncomm_ring]
  refine ((jetNorm_add_le e.isFrame 3 (hP₁.add hP₂) hP₃).trans
    (add_le_add (jetNorm_add_le e.isFrame 3 hP₁ hP₂) le_rfl)).trans ?_
  have hp₁ := h₂ y hy X hX
  have hp₂ := h₁ X hX y hy
  have hy0 := jetNorm_nonneg (e := e.toFun) 3 y
  have hX0 := jetNorm_nonneg (e := e.toFun) 3 X
  have hp₃ := (h₂ y hy P₂ hP₂).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hp₂ hy0).trans
      (mul_le_mul_of_nonneg_right hy1 (mul_nonneg hA₁ (mul_nonneg hX0 hy0)))) hA₂)
  simp only [P₁, P₂, P₃] at hp₁ hp₂ hp₃ ⊢
  linarith

/-- A logarithmic weight is killed by a faster exponential decay. -/
theorem exp_weightLog_mul_exp_le {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) (t : ℝ) :
    Real.exp (weightLog r t) * Real.exp (-s * |t|) ≤ 1 := by
  rw [← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [weightLog_le_mul_abs hr t, abs_nonneg t]

omit [T2Space M] [ConnectedSpace M] in
/-- The first two velocities of a path with ends are bounded in the third jets with a small
weight. -/
theorem exists_weighted_jetNorm_velocity_le {α β : Form M} {A : ℝ → Form M}
    (h : IsEndPath e α β A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 ≤ r → r ≤ δ → ∃ U : ℝ, 0 ≤ U ∧ ∀ j < 2, ∀ t a,
      Real.exp (weightLog r t) * jetNorm e.toFun 3 (formVelocity^[j + 1] A t a) ≤ U := by
  obtain ⟨δ, hδ, hdec⟩ := exists_velocity_decay_of_endPath h
  obtain ⟨V, hV, hsup⟩ := exists_jetNorm_le_of_sup (e := e) 3
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  obtain ⟨C₁, hC₁, hd₁⟩ := hdec 0 3
  obtain ⟨C₂, hC₂, hd₂⟩ := hdec 1 3
  have hb : ∀ {j : ℕ} {C : ℝ}, 0 ≤ C → (∀ t a x, ∀ w : List (Fin 3), w.length ≤ 3 →
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t a) x‖ ≤ C * Real.exp (-δ * |t|)) → ∀ t a,
      Real.exp (weightLog r t) * jetNorm e.toFun 3 (formVelocity^[j + 1] A t a) ≤ V * C :=
    fun {j C} hC hd t a => by
    refine (mul_le_mul_of_nonneg_left (hsup _ _ (by positivity) fun w hw x => hd t a x w hw)
      (Real.exp_pos _).le).trans ?_
    calc Real.exp (weightLog r t) * (V * (C * Real.exp (-δ * |t|)))
        = V * C * (Real.exp (weightLog r t) * Real.exp (-δ * |t|)) := by ring
      _ ≤ V * C := mul_le_of_le_one_right (by positivity) (exp_weightLog_mul_exp_le hr hrδ t)
  refine ⟨V * C₁ + V * C₂, by positivity, fun j hj t a => ?_⟩
  interval_cases j
  · exact (hb hC₁ hd₁ t a).trans (le_add_of_nonneg_right (by positivity))
  · exact (hb hC₂ hd₂ t a).trans (le_add_of_nonneg_left (by positivity))

variable {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {u : ℝ → Form M}

/-- **A small gauge moves a near path into the slice**: its early end becomes near `α` in the
third jets and its weighted velocities stay near those of `u`. -/
theorem exists_gauge_slice_near (hα : α ∈ criticalSet P π) (hu : IsEndPath e α β u) {ρ r : ℝ}
    (hr : 0 ≤ r) (hrρ : r ≤ ρ) {U : ℝ} (hU0 : 0 ≤ U) (hU : ∀ j < 2, ∀ t a,
      Real.exp (weightLog r t) * jetNorm e.toFun 3 (formVelocity^[j + 1] u t a) ≤ U) {E : ℝ}
    (hE : 0 < E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {α₁ β₁ : Form M} {v : ℝ → Form M}, IsEndPath e α₁ β₁ v →
      IsConnection α₁ →
      (∀ t i x, ∀ w : List (Fin 3), w.length ≤ 3 →
        (∀ j ≤ 3, Real.exp (ρ * |t|) * ‖e.iteratedDeriv w (formVelocity^[j + 1] v t i) x -
          e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤ ε) ∧
        ‖e.iteratedDeriv w (v t i) x - e.iteratedDeriv w (u t i) x‖ ≤ ε) →
      ∃ y, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ y ∧ (fun x => 1 + y x) ∈ gaugeGroup M ∧
        jetNorm e.toFun 3 y ≤ E ∧
        covAdjoint e α (gaugeTransform e (fun x => 1 + y x) α₁ - α) = 0 ∧
        (∀ a, jetNorm e.toFun 3 ((gaugeTransform e (fun x => 1 + y x) α₁ - α) a) ≤ E) ∧
        ∀ j < 2, ∀ t a, Real.exp (weightLog r t) * jetNorm e.toFun 3
          (formVelocity^[j + 1] (fun s => gaugeTransform e (fun x => 1 + y x) (v s)) t a -
            formVelocity^[j + 1] u t a) ≤ E := by
  obtain ⟨Cc, hCc, hconj⟩ := exists_jetNorm_conj_sub_le e
  obtain ⟨V, hV, hsup⟩ := exists_jetNorm_le_of_sup (e := e) 3
  set ε₂ := min (min 1 E) (E / (2 * (Cc * (U + 1) + 1)))
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨ρc, hρc, hslice⟩ := exists_coulombGauge_jetNorm (e := e) hα hε₂
  set ε₁ := min (min 1 ρc) (E / 2) / (V + 1)
  have hε₁ : 0 < ε₁ := by positivity
  have hVε : V * ε₁ ≤ min (min 1 ρc) (E / 2) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < min (min 1 ρc) (E / 2) by positivity]
  refine ⟨ε₁, hε₁, fun {α₁ β₁ v} hv hα₁ hnear => ?_⟩
  have hend : ∀ a, jetNorm e.toFun 3 (α₁ a - α a) ≤ V * ε₁ := fun a =>
    hsup _ _ hε₁.le fun w hw x => by
      rw [iteratedDeriv_sub_apply e w (hα₁ a).1 (hα.1 a).1]
      exact le_of_tendsto' ((tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hv.1 t i).1) hα₁
        (s := id) (eventually_le_atBot 0) tendsto_abs_atBot_atTop hv.2.2.1 w a x).sub
        (tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hu.1 t i).1) hα.1 (s := id)
          (eventually_le_atBot 0) tendsto_abs_atBot_atTop hu.2.2.1 w a x)).norm
        fun t => (hnear t a x w hw).2
  obtain ⟨y, hy, hg, hy4, hco, hyb⟩ := hslice α₁ hα₁ fun a =>
    (hend a).trans (hVε.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hy3 : jetNorm e.toFun 3 y ≤ ε₂ := (jetNorm_mono (by norm_num) _).trans hy4
  have hεE : ε₂ ≤ E := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨y, hy, hg, hy3.trans hεE, hco, fun a => (hyb a).trans hεE, fun j hj t a => ?_⟩
  rw [formVelocity_iterate_gaugeTransform hv.2.1 hg]
  set X := formVelocity^[j + 1] v t a
  set Y := formVelocity^[j + 1] u t a
  set x₀ := Real.exp (weightLog r t)
  have hx₀ : 0 ≤ x₀ := (Real.exp_pos _).le
  have hX : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X :=
    contMDiff_slice (isSmoothPath_formVelocity_iterate hv.2.1 (j + 1) a) t
  have hY : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Y :=
    contMDiff_slice (isSmoothPath_formVelocity_iterate hu.2.1 (j + 1) a) t
  have hXY : x₀ * jetNorm e.toFun 3 (X - Y) ≤ V * ε₁ := by
    refine (mul_le_mul_of_nonneg_left (hsup _ (ε₁ * Real.exp (-ρ * |t|)) (by positivity)
      fun w hw z => ?_) hx₀).trans ?_
    · rw [iteratedDeriv_sub_apply e w hX hY, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀' (Real.exp_pos _)]
      exact (hnear t a z w hw).1 j (by omega)
    · calc x₀ * (V * (ε₁ * Real.exp (-ρ * |t|)))
          = V * ε₁ * (x₀ * Real.exp (-ρ * |t|)) := by ring
        _ ≤ V * ε₁ := mul_le_of_le_one_right (by positivity) (exp_weightLog_mul_exp_le hr hrρ t)
  have hXn : x₀ * jetNorm e.toFun 3 X ≤ U + 1 := by
    have h3 := jetNorm_add_le e.isFrame 3 (u := X - Y) (v := Y) (hX.sub hY) hY
    rw [sub_add_cancel] at h3
    refine (mul_le_mul_of_nonneg_left h3 hx₀).trans ?_
    rw [mul_add]
    linarith [hU j hj t a, hXY.trans (hVε.trans ((min_le_left _ _).trans (min_le_left _ _)))]
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => star (1 + y z) * X z * (1 + y z)) :=
    contMDiff_mul_quaternion (contMDiff_mul_quaternion (star_mem_gaugeGroup hg).1 hX) hg.1
  rw [← sub_add_sub_cancel _ X Y]
  refine (mul_le_mul_of_nonneg_left (jetNorm_add_le e.isFrame 3 (hsm.sub hX) (hX.sub hY))
    hx₀).trans ?_
  have h4 : jetNorm e.toFun 3 ((fun z => star (1 + y z) * X z * (1 + y z)) - X) ≤
      Cc * jetNorm e.toFun 3 y * jetNorm e.toFun 3 X :=
    hconj y X hy hX (hy3.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h5 : x₀ * (Cc * jetNorm e.toFun 3 y * jetNorm e.toFun 3 X) ≤ E / 2 :=
    calc x₀ * (Cc * jetNorm e.toFun 3 y * jetNorm e.toFun 3 X)
        = Cc * jetNorm e.toFun 3 y * (x₀ * jetNorm e.toFun 3 X) := by ring
      _ ≤ Cc * ε₂ * (U + 1) := mul_le_mul (mul_le_mul_of_nonneg_left hy3 hCc) hXn
          (mul_nonneg hx₀ (jetNorm_nonneg _ _)) (by positivity)
      _ ≤ E / 2 := by
        have h6 : ε₂ ≤ E / (2 * (Cc * (U + 1) + 1)) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at h6
        nlinarith [mul_nonneg hε₂.le (mul_nonneg hCc (add_nonneg hU0 zero_le_one))]
  rw [mul_add]
  exact (add_le_add ((mul_le_mul_of_nonneg_left h4 hx₀).trans h5)
    (hXY.trans (hVε.trans (min_le_right _ _)))).trans_eq (add_halves E)

end FarTopology.InstantonClosed

end
