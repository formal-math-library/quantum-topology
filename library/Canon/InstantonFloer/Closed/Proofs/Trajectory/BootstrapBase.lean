/-
The second order of a solution over an interval from one bounded slice.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.VelocityBounds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.JetBound

/-!
# The second order of a solution

From a slice bounded in the second order a solution with bounded velocity is bounded in the
supremum, so the acceleration solves the evolution equation with defect linear in itself.  Hence
the acceleration is bounded in square mean on the slices, the velocity in first order, and the
connection in second order by the inequality of Grönwall, as the gradient grows like the root of
the second order only.

* `FarTopology.InstantonClosed.exists_bound_order_two`: the bound.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- A number bounded by a multiple of its root and the root of a second number, squared. -/
theorem sq_le_of_le_add_mul_sqrt {A g n x b z : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x ≤ A + g * z + n * (1 + √b) * √x) :
    x ^ 2 ≤ 12 * ((A + n ^ 2) ^ 2 + g ^ 2 + n ^ 4) * (1 + z ^ 2 + b ^ 2) := by
  have h4 : x ≤ 2 * (A + n ^ 2) + 2 * g * z + 2 * n ^ 2 * b := by
    nlinarith [Real.sq_sqrt hb, Real.sq_sqrt hx, sq_nonneg (n * (1 + √b) - √x),
      sq_nonneg (n * (1 - √b))]
  refine (pow_le_pow_left₀ hx h4 2).trans ?_
  nlinarith [sq_nonneg (2 * (A + n ^ 2) - 2 * g * z), sq_nonneg (2 * g * z - 2 * n ^ 2 * b),
    sq_nonneg (2 * (A + n ^ 2) - 2 * n ^ 2 * b),
    mul_nonneg (sq_nonneg (A + n ^ 2)) (add_nonneg (sq_nonneg z) (sq_nonneg b)),
    mul_nonneg (sq_nonneg g) (add_nonneg (zero_le_one (α := ℝ)) (sq_nonneg b)),
    mul_nonneg (sq_nonneg (n ^ 2)) (add_nonneg (zero_le_one (α := ℝ)) (sq_nonneg z))]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- The first order of a bracket of bounded forms. -/
theorem jetNorm_one_bracket_le {b c : Form M} (hb : IsConnection b) (hc : IsConnection c)
    {S V : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V) (hbS : ∀ i x, ‖b i x‖ ≤ S) (hcV : ∀ i x, ‖c i x‖ ≤ V)
    (i j : Fin 3) :
    jetNorm e.toFun 1 (fun x => ⁅b i x, c j x⁆) ≤
      2 * S * formJet e 1 c + 2 * V * formJet e 1 b := by
  have hd : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ k : Fin 3,
      Continuous (Manifold.frameDeriv e.toFun k f) :=
    fun hf k => (contMDiff_frameDeriv' e.isFrame k hf).continuous
  have hlie : ∀ {f g : M → ℍ[ℝ]}, Continuous f → Continuous g →
      Continuous fun x => ⁅f x, g x⁆ := fun hf hg => by
    simp only [Ring.lie_def]
    exact (hf.mul hg).sub (hg.mul hf)
  have hk : ∀ k, meanNorm e.toFun (Manifold.frameDeriv e.toFun k fun x => ⁅b i x, c j x⁆) ≤
      2 * V * meanNorm e.toFun (Manifold.frameDeriv e.toFun k (b i)) +
        2 * S * meanNorm e.toFun (Manifold.frameDeriv e.toFun k (c j)) := fun k => by
    have h := frameDeriv_bilin' (e := e.toFun) bracketMul (hb i).1 (hc j).1 k
    simp only [bracketMul_apply] at h
    rw [h]
    exact (meanNorm_add_le e.isFrame (hlie (hd (hb i).1 k) (hc j).1.continuous)
      (hlie (hb i).1.continuous (hd (hc j).1 k))).trans
        (add_le_add (meanNorm_lie_le (hd (hb i).1 k) hV (hcV j)).2
          (meanNorm_lie_le (hd (hc j).1 k) hS (hbS i)).1)
  have h0 := (meanNorm_lie_le (e := e) (hc j).1.continuous hS (hbS i)).1
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (jetNorm_le_formJet 1 c j) (by positivity))
    (mul_le_mul_of_nonneg_left (jetNorm_le_formJet 1 b i) (by positivity)))
  simp only [jetNorm, Fin.sum_univ_three, mul_add]
  have hb0 : 0 ≤ 2 * V * meanNorm e.toFun (b i) :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  linarith [hk 0, hk 1, hk 2]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The coderivative and the rotation of the frame pass the derivative in time. -/
theorem hasDerivAt_covAdjoint_starCovCurl {w : ℝ → Form M} (hw : IsSmoothPath w) (t : ℝ) (x : M) :
    HasDerivAt (fun s => covAdjoint e 0 (w s) x) (covAdjoint e 0 (formVelocity w t) x) t ∧
      ∀ i, HasDerivAt (fun s => starCovCurl e 0 (w s) i x)
        (starCovCurl e 0 (formVelocity w t) i x) t := by
  have h := hasDerivAt_systemApply e (σ := hessianSymbol) (Y := zeroOrder e 0)
    (isSmoothFamily_pairVec hw) t x
  rw [timePartial_pairVec hw,
    systemApply_pairVec fun a => contMDiff_slice (isSmoothPath_formVelocity hw a) t] at h
  simp only [systemApply_pairVec fun a => contMDiff_slice (hw a) _] at h
  refine ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).hasFDerivAt.comp_hasDerivAt t h,
    fun i => ?_⟩
  refine (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ).hasFDerivAt.comp_hasDerivAt t
    h).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · fin_cases i <;> simp [pairVec]
  · fin_cases i <;> simp [pairVec]

variable (P : PerturbationFamily e) (N : ℝ)

/-- **The defect of the acceleration in square mean** is linear in the acceleration where the
velocity and the connection are bounded. -/
theorem exists_acceleration_defect_le (V S : ℝ) (hV : 0 ≤ V) (hS : 0 ≤ S) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ π : P.Element, P.norm π ≤ N → ∀ B : ℝ → Form M, IsSmoothPath B →
      (∀ t, IsConnection (B t)) → ∀ a b t : ℝ, t ∈ Ioo a b →
      (∀ r ∈ Icc a b, formVelocity B r = vectorField P π (B r) ∧
        ∀ i x, ‖formVelocity B r i x‖ ≤ V) → (∀ i x, ‖B t i x‖ ≤ S) →
      jetNorm e.toFun 0 (covAdjoint e 0 (formVelocity (formVelocity B) t)) ≤
          C * (1 + formJet e 0 (formVelocity (formVelocity B) t)) ∧
        formJet e 0 (formVelocity (formVelocity (formVelocity B)) t -
          starCovCurl e 0 (formVelocity (formVelocity B) t)) ≤
            C * (1 + formJet e 0 (formVelocity (formVelocity B) t)) := by
  obtain ⟨K', hK'0, hK'⟩ := exists_formJet_zero_gradientDeriv_path_le P
  set K := K' * max N 0
  have hK0 : 0 ≤ K := mul_nonneg hK'0 (le_max_right N 0)
  obtain ⟨c, hc0, hc⟩ := exists_formJet_zero_le_of_norm_le (e := e)
  set β : ℝ := 2
  have hβ : 0 ≤ β := zero_le_two
  refine ⟨6 * (β * S + β * V * (c * V)) + K * ((V + 1) ^ 2 + 1), by positivity,
    fun π hπ B hB hB' a b t ht hsol hBS => ?_⟩
  have hflow : ∀ r ∈ Icc a b, formVelocity B r = vectorField P π (B r) :=
    fun r hr => (hsol r hr).1
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hab : a < b := ht.1.trans ht.2
  set v := formVelocity B
  have hv : IsSmoothPath v := isSmoothPath_formVelocity hB
  have hv' : ∀ r, IsConnection (v r) := isConnection_formVelocity hB hB'
  set z := formVelocity v
  have hz : IsSmoothPath z := isSmoothPath_formVelocity hv
  have hz' : ∀ r, IsConnection (z r) := isConnection_formVelocity hv hv'
  set X := formJet e 0 (z t)
  have hX : 0 ≤ X := formJet_nonneg _ _
  have hbz : ∀ i j, meanNorm e.toFun (fun x => ⁅B t i x, z t j x⁆) ≤ β * S * X := fun i j => by
    have h := (meanNorm_lie_le (e := e) (hz' t j).1.continuous hS (hBS i)).1
    exact h.trans (mul_le_mul_of_nonneg_left (jetNorm_le_formJet 0 (z t) j) (by positivity))
  have hvv : ∀ i j, meanNorm e.toFun (fun x => ⁅v t i x, v t j x⁆) ≤ β * V * (c * V) := 
      fun i j => by
    have h := (meanNorm_lie_le (e := e) (hv' t j).1.continuous hV ((hsol t ht').2 i)).1
    exact h.trans (mul_le_mul_of_nonneg_left
      ((jetNorm_le_formJet 0 (v t) j).trans (hc _ V hV (hsol t ht').2)) (by positivity))
  have hsm : ∀ {f g : ℝ → Form M}, IsSmoothPath f → IsSmoothPath g → ∀ i j,
      IsSmoothFamily fun r x => ⁅f r i x, g r j x⁆ := fun hf hg i j => by
    simp only [Ring.lie_def]
    exact (isSmoothFamily_mul (hf i) (hg j)).sub (isSmoothFamily_mul (hg j) (hf i))
  have hder : ∀ i j x, HasDerivAt (fun r => ⁅B r i x, v r j x⁆)
      (⁅v t i x, v t j x⁆ + ⁅B t i x, z t j x⁆) t := fun i j x => by
    simp only [Ring.lie_def]
    refine (((hasDerivAt_formVelocity hB t i x).fun_mul (hasDerivAt_formVelocity hv t j x)).fun_sub
      ((hasDerivAt_formVelocity hv t j x).fun_mul
        (hasDerivAt_formVelocity hB t i x))).congr_deriv ?_
    simp only [v, z]
    abel
  constructor
  · have heq : covAdjoint e 0 (z t) = ∑ i, fun x => ⁅B t i x, z t i x⁆ := funext fun x => by
      rw [Finset.sum_apply]
      refine ((hasDerivAt_covAdjoint_starCovCurl (e := e) hv t x).1.congr_of_eventuallyEq ?_).unique
        ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
          fun i _ => hder i i x).congr_deriv (by simp [Ring.lie_def]))
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact (covAdjoint_zero_velocity P π hB' hflow (Ioo_subset_Icc_self hr) x).symm
    rw [heq]
    refine (jetNorm_sum_le e.isFrame 0 _ fun i =>
      contMDiff_slice (hsm hB hz i i) t).trans ?_
    refine (Finset.sum_le_sum fun i _ => hbz i i).trans ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    nlinarith [mul_nonneg (mul_nonneg hβ hS) hX, mul_nonneg (mul_nonneg hβ hV) (mul_nonneg hc0 hV),
      mul_nonneg (mul_nonneg (mul_nonneg hβ hV) (mul_nonneg hc0 hV)) hX,
      mul_nonneg hK0 (sq_nonneg (V + 1)), mul_nonneg (mul_nonneg hK0 (sq_nonneg (V + 1))) hX]
  · set h : ℝ → Form M := fun r i x => z r i x - starCovCurl e 0 (v r) i x -
      (⁅B r (i + 1) x, v r (i + 2) x⁆ - ⁅B r (i + 2) x, v r (i + 1) x⁆)
    have hh : IsSmoothPath h := fun i =>
      ((hz i).sub ((isSmoothFamily_covAdjoint_starCovCurl (e := e) hv).2 i)).sub
        ((hsm hB hv (i + 1) (i + 2)).sub (hsm hB hv (i + 2) (i + 1)))
    have hev : ∀ᶠ r in 𝓝 t, h r = P.gradientDeriv π (B r) (v r) ∧ ∀ i x, ‖v r i x‖ ≤ V + 1 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      refine ⟨funext fun i => funext fun x => ?_,
        fun i x => ((hsol r (Ioo_subset_Icc_self hr)).2 i x).trans (by linarith)⟩
      simp only [h, z, v]
      rw [formVelocity_velocity P π hB hB' hflow hab (Ioo_subset_Icc_self hr) i x]
      abel
    have hh1 := (hK' π B h hB hB' hh t (V + 1) (by linarith) hev).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hπ.trans (le_max_left N 0)) hK'0)
        (add_nonneg (sq_nonneg _) (formJet_nonneg _ _)))
    set T : Form M := fun i => ((fun x => ⁅v t (i + 1) x, v t (i + 2) x⁆) +
      fun x => ⁅B t (i + 1) x, z t (i + 2) x⁆) - ((fun x => ⁅v t (i + 2) x, v t (i + 1) x⁆) +
        fun x => ⁅B t (i + 2) x, z t (i + 1) x⁆)
    have heq : formVelocity z t - starCovCurl e 0 (z t) = formVelocity h t + T :=
      funext fun i => funext fun x => by
        have hd : HasDerivAt (fun r => h r i x) (formVelocity z t i x - starCovCurl e 0 (z t) i x -
            T i x) t := by
          refine (((hasDerivAt_formVelocity hz t i x).fun_sub
            ((hasDerivAt_covAdjoint_starCovCurl (e := e) hv t x).2 i)).fun_sub
              ((hder (i + 1) (i + 2) x).fun_sub (hder (i + 2) (i + 1) x))).congr_deriv ?_
          simp only [T, Pi.sub_apply, Pi.add_apply, z]
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [(hasDerivAt_formVelocity hh t i x).unique hd, sub_add_cancel]
    have hTs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (T i) := fun i =>
      ((contMDiff_slice (hsm hv hv _ _) t).add (contMDiff_slice (hsm hB hz _ _) t)).sub
        ((contMDiff_slice (hsm hv hv _ _) t).add (contMDiff_slice (hsm hB hz _ _) t))
    have hT : formJet e 0 T ≤ 6 * (β * S * X + β * V * (c * V)) := by
      refine (Finset.sum_le_sum (g := fun _ => 2 * (β * S * X + β * V * (c * V)))
        fun i _ => ?_).trans_eq (by simp; ring)
      refine (jetNorm_sub_le e.isFrame 0
        ((contMDiff_slice (hsm hv hv _ _) t).add (contMDiff_slice (hsm hB hz _ _) t))
        ((contMDiff_slice (hsm hv hv _ _) t).add (contMDiff_slice (hsm hB hz _ _) t))).trans ?_
      refine le_trans (add_le_add
        (jetNorm_add_le e.isFrame 0 (contMDiff_slice (hsm hv hv _ _) t)
          (contMDiff_slice (hsm hB hz _ _) t))
        (jetNorm_add_le e.isFrame 0 (contMDiff_slice (hsm hv hv _ _) t)
          (contMDiff_slice (hsm hB hz _ _) t))) ?_
      simp only [jetNorm]
      linarith [hvv (i + 1) (i + 2), hvv (i + 2) (i + 1), hbz (i + 1) (i + 2),
        hbz (i + 2) (i + 1)]
    rw [heq]
    refine (formJet_add_le 0 (fun i => contMDiff_slice (isSmoothPath_formVelocity hh i) t)
      hTs).trans ((add_le_add hh1 hT).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hβ hS) hX, mul_nonneg (mul_nonneg hβ hV) (mul_nonneg hc0 hV),
      mul_nonneg (mul_nonneg (mul_nonneg hβ hV) (mul_nonneg hc0 hV)) hX,
      mul_nonneg hK0 (sq_nonneg (V + 1)), mul_nonneg (mul_nonneg hK0 (sq_nonneg (V + 1))) hX]

/-- **One derivative of the acceleration in square mean** and the acceleration on the slices,
where the connection is bounded and the acceleration is square integrable over a longer interval. -/
theorem exists_integral_acceleration_le (V S W : ℝ) (hV : 0 ≤ V) (hS : 0 ≤ S) {δ L : ℝ}
    (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ π : P.Element, P.norm π ≤ N → ∀ B : ℝ → Form M,
      IsSmoothPath B → (∀ t, IsConnection (B t)) →
      ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L → (∀ t ∈ Icc a b,
        formVelocity B t = vectorField P π (B t) ∧ ∀ i x, ‖formVelocity B t i x‖ ≤ V) →
      (∀ t ∈ Icc a b, ∀ i x, ‖B t i x‖ ≤ S) →
      ∫ t in (a + δ / 8)..(b - δ / 8), formJet e 0 (formVelocity (formVelocity B) t) ^ 2 ≤ W →
        (∀ t ∈ Icc (a + δ / 4) (b - δ / 4), formJet e 0 (formVelocity (formVelocity B) t) ≤ C) ∧
          ∫ t in (a + δ / 4)..(b - δ / 4),
            formJet e 1 (formVelocity (formVelocity B) t) ^ 2 ≤ C := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_formJet_sq_le_integral (e := e) 0 (L := L) hδ
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_integral_formJet_le (e := e) 0 (L := L) (δ := δ / 8)
    (by linarith)
  obtain ⟨D, hD0, hD⟩ := exists_acceleration_defect_le P N V S hV hS
  set W₂ := K₀ * (4 * D ^ 2 * |L| + (4 * D ^ 2 + 1) * |W|)
  refine ⟨√(C₀ * W₂) + W₂, by positivity,
    fun π hπ B hB hB' a b hab hbL hsol hsup hW => ?_⟩
  set z := formVelocity (formVelocity B) with hzdef
  have hz : IsSmoothPath z := isSmoothPath_formVelocity (isSmoothPath_formVelocity hB)
  have hI : Icc (a + δ / 8) (b - δ / 8) ⊆ Ioo a b := Icc_subset_Ioo (by linarith) (by linarith)
  have hc₀ : Continuous fun t => formJet e 0 (z t) ^ 2 := (continuous_formJet hz 0).pow 2
  have hc₂ : Continuous fun t => formJet e 1 (z t) ^ 2 + formJet e 0 (formVelocity z t) ^ 2 :=
    ((continuous_formJet hz 1).pow 2).add
      ((continuous_formJet (isSmoothPath_formVelocity hz) 0).pow 2)
  have hW₂ : ∫ t in (a + δ / 4)..(b - δ / 4),
      (formJet e 1 (z t) ^ 2 + formJet e 0 (formVelocity z t) ^ 2) ≤ W₂ := by
    have h := hK₀ z hz (a + δ / 8) (b - δ / 8) (by linarith) (by linarith)
    rw [show a + δ / 8 + δ / 8 = a + δ / 4 by ring,
      show b - δ / 8 - δ / 8 = b - δ / 4 by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK₀0)
    refine (intervalIntegral.integral_mono_on
      (g := fun t => 4 * D ^ 2 + (4 * D ^ 2 + 1) * formJet e 0 (z t) ^ 2) (by linarith) ?_
      ((continuous_const.add (hc₀.const_mul _)).intervalIntegrable _ _) fun t ht => ?_).trans ?_
    · exact ((((continuous_jetNorm e (isSmoothFamily_covAdjoint_starCovCurl (e := e) hz).1 0).pow
        2).add ((continuous_formJet (fun i => (isSmoothPath_formVelocity hz i).sub
          ((isSmoothFamily_covAdjoint_starCovCurl (e := e) hz).2 i)) 0).pow 2)).add
            hc₀).intervalIntegrable _ _
    · obtain ⟨h1, h2⟩ := hD π hπ B hB hB' a b t (hI ht) hsol (hsup t (Ioo_subset_Icc_self (hI ht)))
      have h1' := pow_le_pow_left₀ (jetNorm_nonneg _ _) h1 2
      have h2' := pow_le_pow_left₀ (formJet_nonneg _ _) h2 2
      rw [← hzdef] at h1' h2'
      nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg (1 - formJet e 0 (z t)))]
    · rw [intervalIntegral.integral_add (f := fun _ => 4 * D ^ 2) intervalIntegrable_const
        ((hc₀.const_mul _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hW.trans (le_abs_self W)) (by positivity))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((by linarith : b - δ / 8 - (a + δ / 8) ≤ L).trans (le_abs_self L)) (by positivity)
  have hW₂0 : 0 ≤ W₂ := by positivity
  refine ⟨fun t ht => le_add_of_le_of_nonneg ?_ hW₂0,
    le_add_of_nonneg_of_le (Real.sqrt_nonneg _) ?_⟩
  · refine Real.le_sqrt_of_sq_le ((hC₀ z hz _ _ (by linarith) (by linarith) t ht).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ hW₂) hC₀0))
    exact intervalIntegral.integral_mono_on (by linarith)
      ((hc₀.add ((continuous_formJet (isSmoothPath_formVelocity hz) 0).pow 2)).intervalIntegrable
        _ _) (hc₂.intervalIntegrable _ _) fun r _ => add_le_add
          (pow_le_pow_left₀ (formJet_nonneg _ _) (formJet_mono zero_le_one _) 2) le_rfl
  · refine le_trans ?_ hW₂
    exact intervalIntegral.integral_mono_on (by linarith)
      (((continuous_formJet hz 1).pow 2).intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)
      fun r _ => le_add_of_nonneg_right (sq_nonneg _)

/-- **The velocity in second order on a slice** is linear in the first order of the acceleration
and the second order of the connection where the lower orders are bounded. -/
theorem exists_velocity_two_le (V S T Z : ℝ) (hV : 0 ≤ V) (hS : 0 ≤ S) (hT : 0 ≤ T) (hZ : 0 ≤ Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : P.Element, P.norm π ≤ N → ∀ B : ℝ → Form M, IsSmoothPath B →
      (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a < b →
      (∀ t ∈ Icc a b, formVelocity B t = vectorField P π (B t) ∧
        ∀ i x, ‖formVelocity B t i x‖ ≤ V) → ∀ t ∈ Icc a b, (∀ i x, ‖B t i x‖ ≤ S) →
      formJet e 1 (B t) ≤ T → formJet e 0 (formVelocity (formVelocity B) t) ≤ Z →
        formJet e 2 (formVelocity B t) ^ 2 ≤ C * (1 +
          formJet e 1 (formVelocity (formVelocity B) t) ^ 2 + formJet e 2 (B t) ^ 2) := by
  obtain ⟨G₀, hG₀0, hG₀⟩ := exists_formJet_succ_le (e := e) 0
  obtain ⟨G₁, hG₁0, hG₁⟩ := exists_formJet_succ_le (e := e) 1
  obtain ⟨D₀', hD₀'0, hD₀'⟩ := exists_formJet_zero_gradientDeriv_le P
  set D₀ := D₀' * max N 0
  have hD₀0 : 0 ≤ D₀ := mul_nonneg hD₀'0 (le_max_right N 0)
  obtain ⟨D₁, hD₁0, hD₁⟩ := exists_formJet_one_gradientDeriv_le P
  obtain ⟨c, hc0, hc⟩ := exists_formJet_zero_le_of_norm_le (e := e)
  have hN0 : 0 ≤ max N 0 := le_max_right N 0
  set Q₀ := 2 * V * T
  set v₁ := G₀ * (3 * Q₀ + (Z + (6 * Q₀ + D₀ * (c * V))) + c * V)
  have hv₁0 : 0 ≤ v₁ := by positivity
  set Q₁ := 2 * S * v₁ + 2 * V * T
  set A := G₁ * (3 * Q₁ + 6 * Q₁ + v₁)
  set n := G₁ * (D₁ * max N 0 * (1 + √T) * √v₁)
  refine ⟨12 * ((A + n ^ 2) ^ 2 + G₁ ^ 2 + n ^ 4), by positivity,
    fun π hπ B hB hB' a b hab hsol t ht hsup hBT hzZ => ?_⟩
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hπ' : P.norm π ≤ max N 0 := hπ.trans (le_max_left N 0)
  set v := formVelocity B
  have hv : IsSmoothPath v := isSmoothPath_formVelocity hB
  have hv' : ∀ r, IsConnection (v r) := isConnection_formVelocity hB hB'
  set z := formVelocity v
  have hz : IsSmoothPath z := isSmoothPath_formVelocity hv
  have hflow : ∀ r ∈ Icc a b, formVelocity B r = vectorField P π (B r) :=
    fun r hr => (hsol r hr).1
  have hcurl : ∀ k : ℕ, formJet e k (starCovCurl e 0 (v t)) ≤
      formJet e k (z t) + formJet e k (z t - starCovCurl e 0 (v t)) := fun k => by
    have hs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (starCovCurl e 0 (v t) i) := fun i =>
      contMDiff_slice ((isSmoothFamily_covAdjoint_starCovCurl (e := e) hv).2 i) t
    conv_lhs => rw [← sub_sub_cancel (z t) (starCovCurl e 0 (v t))]
    exact formJet_sub_le k (fun i => contMDiff_slice (hz i) t)
      fun i => (contMDiff_slice (hz i) t).sub (hs i)
  have hv0 : formJet e 0 (v t) ≤ c * V := hc _ V hV (hsol t ht).2
  have hv1 : formJet e 1 (v t) ≤ v₁ := by
    have hQ : ∀ i j, jetNorm e.toFun 0 (fun x => ⁅B t i x, v t j x⁆) ≤ Q₀ := fun i j =>
      (meanNorm_bracket_velocity_le (hB' t) hV (hsol t ht).2 i j).trans
        (mul_le_mul_of_nonneg_left ((formJet_mono zero_le_one _).trans hBT) (by positivity))
    refine (hG₀ _ (hv' t)).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (jetNorm_covAdjoint_velocity_le P π hB hB' hflow ht hQ)
      ((hcurl 0).trans (add_le_add hzZ ?_))) hv0) hG₀0)
    exact (formJet_velocityDefect_le P π hB hB' hflow hab ht hQ).trans
      (add_le_add le_rfl ((hD₀' π _ _ (hB' t) (hv' t)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hπ' hD₀'0) hv0 (formJet_nonneg _ _) hD₀0)))
  have hQ : ∀ i j, jetNorm e.toFun 1 (fun x => ⁅B t i x, v t j x⁆) ≤ Q₁ := fun i j =>
    (jetNorm_one_bracket_le (hB' t) (hv' t) hS hV hsup (hsol t ht).2 i j).trans
      (add_le_add (mul_le_mul_of_nonneg_left hv1 (by positivity))
        (mul_le_mul_of_nonneg_left hBT (by positivity)))
  set x₂ := formJet e 2 (v t)
  set b₂ := formJet e 2 (B t)
  set z₁ := formJet e 1 (z t)
  have hx : 0 ≤ x₂ := formJet_nonneg _ _
  have hb₂ : 0 ≤ b₂ := formJet_nonneg _ _
  have hgrad : formJet e 1 (P.gradientDeriv π (B t) (v t)) ≤
      D₁ * max N 0 * (1 + √T) * √v₁ * ((1 + √b₂) * √x₂) := by
    refine (hD₁ π _ _ (hB' t) (hv' t)).trans ?_
    have h1 : √(formJet e 1 (B t) * b₂) ≤ √T * √b₂ :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hBT hb₂)).trans_eq (Real.sqrt_mul hT _)
    have h2 : √(formJet e 1 (v t) * x₂) ≤ √v₁ * √x₂ :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hv1 hx)).trans_eq (Real.sqrt_mul hv₁0 _)
    have h3 : 1 + √(formJet e 1 (B t) * b₂) ≤ (1 + √T) * (1 + √b₂) := by
      nlinarith [Real.sqrt_nonneg T, Real.sqrt_nonneg b₂]
    calc D₁ * P.norm π * (1 + √(formJet e 1 (B t) * b₂)) * √(formJet e 1 (v t) * x₂)
        ≤ D₁ * max N 0 * ((1 + √T) * (1 + √b₂)) * (√v₁ * √x₂) := by gcongr
      _ = _ := by ring
  have hmain : x₂ ≤ A + G₁ * z₁ + n * (1 + √b₂) * √x₂ := by
    refine ((hG₁ _ (hv' t)).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (jetNorm_covAdjoint_velocity_le P π hB hB' hflow ht hQ)
      ((hcurl 1).trans (add_le_add le_rfl
        ((formJet_velocityDefect_le P π hB hB' hflow hab ht hQ).trans
          (add_le_add le_rfl hgrad))))) hv1) hG₁0)).trans_eq ?_
    simp only [A, n, z₁]
    ring
  exact sq_le_of_le_add_mul_sqrt hx hb₂ hmain

variable [ConnectedSpace M]

/-- **The second order of a solution** over an interval from one bounded slice. -/
theorem exists_bound_order_two (V S : ℝ) (hV : 0 ≤ V) {δ L : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : P.Element, P.norm π ≤ N → ∀ B : ℝ → Form M, IsSmoothPath B →
      (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      (∀ t ∈ Icc a b, formVelocity B t = vectorField P π (B t) ∧
        ∀ i x, ‖formVelocity B t i x‖ ≤ V) →
      ∀ s ∈ Icc (a + δ / 2) (b - δ / 2), formJet e 2 (B s) ≤ S →
        (∀ t ∈ Icc (a + δ / 4) (b - δ / 4), formJet e 2 (B t) ≤ C) ∧
          ∫ t in (a + δ / 4)..(b - δ / 4), formJet e 2 (formVelocity B t) ^ 2 ≤ C := by
  obtain ⟨E, hE0, hE⟩ :=
    exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  set S₀ := E * |S| + V * |L|
  have hS₀ : 0 ≤ S₀ := add_nonneg (mul_nonneg hE0 (abs_nonneg S)) (mul_nonneg hV (abs_nonneg L))
  obtain ⟨W₁, hW₁0, hW₁⟩ := exists_integral_velocity_le P N V |S| hV (L := L)
    (δ := δ / 8) (by linarith)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_formJet_growth (e := e) 1 L
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_formJet_growth (e := e) 2 L
  obtain ⟨Z, hZ0, hZ⟩ := exists_integral_acceleration_le P N V S₀ W₁ hV hS₀ (L := L) hδ
  set T₁ := √(C₁ * (S ^ 2 + W₁))
  obtain ⟨p, hp, hv2'⟩ := exists_velocity_two_le P N V S₀ T₁ Z hV hS₀ (Real.sqrt_nonneg _) hZ0
  set R := √(C₂ * (S ^ 2 + p * (|L| + Z)) * Real.exp (C₂ * p * |L|))
  refine ⟨R + p * (|L| + Z + R ^ 2 * |L|), by positivity,
    fun π hπ B hB hB' a b hab hbL hsol s hs hS => ?_⟩
  set v := formVelocity B
  have hv : IsSmoothPath v := isSmoothPath_formVelocity hB
  set z := formVelocity v
  have hz : IsSmoothPath z := isSmoothPath_formVelocity hv
  have hS' : formJet e 2 (B s) ≤ |S| := hS.trans (le_abs_self S)
  have hs₂ : s ∈ Icc (a + δ / 4) (b - δ / 4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs₁ : s ∈ Icc (a + δ / 8) (b - δ / 8) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsab : s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlen : ∀ {p q}, p ∈ Icc a b → q ∈ Icc a b → |q - p| ≤ L := fun hp hq =>
    abs_le.2 ⟨by linarith [hp.2, hq.1], by linarith [hp.1, hq.2]⟩
  have hI₁ : Icc (a + δ / 8) (b - δ / 8) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have hI₂ : Icc (a + δ / 4) (b - δ / 4) ⊆ Icc (a + δ / 8) (b - δ / 8) :=
    Icc_subset_Icc (by linarith) (by linarith)
  -- the supremum of the connection
  have hsup : ∀ t ∈ Icc a b, ∀ i x, ‖B t i x‖ ≤ S₀ := fun t ht i x => by
    have h1 : ‖B t i x - B s i x‖ ≤ V * |t - s| :=
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => (hasDerivAt_formVelocity hB u i x).hasDerivWithinAt)
        (fun u hu => (hsol u hu).2 i x) hsab ht
    have h2 := (hE _ (hB' s i).1 x).trans
      (mul_le_mul_of_nonneg_left ((jetNorm_le_formJet 2 (B s) i).trans hS') hE0)
    have h3 : V * |t - s| ≤ V * |L| :=
      mul_le_mul_of_nonneg_left ((hlen hsab ht).trans (le_abs_self L)) hV
    exact (norm_le_norm_sub_add _ (B s i x)).trans (by simp only [S₀]; linarith)
  -- the first order
  have hint₁ := hW₁ π hπ B hB hB' a b (by linarith) hbL hsol s hsab
    ((formJet_mono (Nat.zero_le 2) _).trans hS')
  have hc₁ : Continuous fun t => formJet e 1 (v t) ^ 2 + formJet e 0 (z t) ^ 2 :=
    ((continuous_formJet hv 1).pow 2).add ((continuous_formJet hz 0).pow 2)
  have hT₁ : ∀ t ∈ Icc (a + δ / 8) (b - δ / 8), formJet e 1 (B t) ≤ T₁ := fun t ht => by
    refine Real.le_sqrt_of_sq_le ((hC₁ B hB s t (hlen hsab (hI₁ ht))).trans ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₁0
    · rw [← sq_abs S]
      exact pow_le_pow_left₀ (formJet_nonneg _ _) ((formJet_mono one_le_two _).trans hS') 2
    · refine (abs_integral_le_of_mem_Icc ((continuous_formJet hv 1).pow 2) (fun r => sq_nonneg _)
        hs₁ ht).trans (le_trans ?_ hint₁)
      exact intervalIntegral.integral_mono_on (by linarith)
        (((continuous_formJet hv 1).pow 2).intervalIntegrable _ _)
        (hc₁.intervalIntegrable _ _) fun r _ => le_add_of_nonneg_right (sq_nonneg _)
  -- the acceleration
  obtain ⟨hzZ, hzint⟩ := hZ π hπ B hB hB' a b hab hbL hsol hsup (le_trans
    (intervalIntegral.integral_mono_on (by linarith)
      (((continuous_formJet hz 0).pow 2).intervalIntegrable _ _)
      (hc₁.intervalIntegrable _ _) fun r _ => le_add_of_nonneg_left (sq_nonneg _)) hint₁)
  have hv2 : ∀ t ∈ Icc (a + δ / 4) (b - δ / 4), formJet e 2 (v t) ^ 2 ≤
      p * (1 + formJet e 1 (z t) ^ 2 + formJet e 2 (B t) ^ 2) := fun t ht =>
    hv2' π hπ B hB hB' a b (by linarith) hsol t (hI₁ (hI₂ ht)) (hsup t (hI₁ (hI₂ ht)))
      (hT₁ t (hI₂ ht)) (hzZ t ht)
  -- Grönwall
  have hcb : Continuous fun t => formJet e 2 (B t) ^ 2 := (continuous_formJet hB 2).pow 2
  have hcv : Continuous fun t => formJet e 2 (v t) ^ 2 := (continuous_formJet hv 2).pow 2
  have hcz : Continuous fun t => formJet e 1 (z t) ^ 2 := (continuous_formJet hz 1).pow 2
  have hz2 : ∀ {r₁ r₂}, r₁ ∈ Icc (a + δ / 4) (b - δ / 4) → r₂ ∈ Icc (a + δ / 4) (b - δ / 4) →
      |∫ r in r₁..r₂, formJet e 2 (v r) ^ 2| ≤
        p * (|L| + Z + |∫ r in r₁..r₂, formJet e 2 (B r) ^ 2|) := fun {r₁ r₂} hp₁ hp₂ => by
    have hf : Continuous fun r => p * (1 + formJet e 1 (z r) ^ 2 + formJet e 2 (B r) ^ 2) :=
      ((continuous_const.add hcz).add hcb).const_mul p
    have h1 : |∫ r in r₁..r₂, formJet e 2 (v r) ^ 2| ≤
        |∫ r in r₁..r₂, p * (1 + formJet e 1 (z r) ^ 2 + formJet e 2 (B r) ^ 2)| := by
      rw [← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq, ← Real.norm_eq_abs,
        intervalIntegral.norm_intervalIntegral_eq,
        Real.norm_of_nonneg (integral_nonneg fun r => sq_nonneg _),
        Real.norm_of_nonneg (integral_nonneg fun r => by positivity)]
      exact setIntegral_mono_on hcv.integrableOn_uIoc hf.integrableOn_uIoc measurableSet_uIoc
        fun r hr => hv2 r (uIcc_subset_Icc hp₁ hp₂ (uIoc_subset_uIcc hr))
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hp,
      intervalIntegral.integral_add (f := fun r => 1 + formJet e 1 (z r) ^ 2)
        ((continuous_const.add hcz).intervalIntegrable _ _) (hcb.intervalIntegrable _ _),
      intervalIntegral.integral_add intervalIntegrable_const (hcz.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    refine mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans
      (add_le_add (add_le_add ((hlen (hI₁ (hI₂ hp₁)) (hI₁ (hI₂ hp₂))).trans (le_abs_self L))
        ?_) le_rfl)) hp
    exact (abs_integral_le_of_mem_Icc hcz (fun r => sq_nonneg _) hp₁ hp₂).trans hzint
  have hgr := le_mul_exp_of_le_add_abs_integral hcb (fun r => sq_nonneg _)
    (by positivity : 0 ≤ C₂ * (S ^ 2 + p * (|L| + Z))) (by positivity : 0 ≤ C₂ * p) hs₂
    fun t ht => by
      have h5 : formJet e 2 (B s) ^ 2 ≤ S ^ 2 :=
        (pow_le_pow_left₀ (formJet_nonneg _ _) hS' 2).trans_eq (sq_abs S)
      exact (hC₂ B hB s t (hlen hsab (hI₁ (hI₂ ht)))).trans ((mul_le_mul_of_nonneg_left
        (add_le_add h5 (hz2 hs₂ ht)) hC₂0).trans_eq (by ring))
  have hR : ∀ t ∈ Icc (a + δ / 4) (b - δ / 4), formJet e 2 (B t) ≤ R := fun t ht =>
    Real.le_sqrt_of_sq_le ((hgr t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ((by linarith : b - δ / 4 - (a + δ / 4) ≤ L).trans
        (le_abs_self L)) (by positivity))) (by positivity)))
  refine ⟨fun t ht => (hR t ht).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  have hle : a + δ / 4 ≤ b - δ / 4 := by linarith
  refine ((le_abs_self _).trans (hz2 (left_mem_Icc.2 hle) (right_mem_Icc.2 hle))).trans
    (le_trans ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hp
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun r _ => sq_nonneg _)]
  refine (intervalIntegral.integral_mono_on hle (hcb.intervalIntegrable _ _)
    ((continuous_const (y := R ^ 2)).intervalIntegrable _ _)
    fun r hr => pow_le_pow_left₀ (formJet_nonneg _ _) (hR r hr) 2).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((by linarith : b - δ / 4 - (a + δ / 4) ≤ L).trans (le_abs_self L)) (sq_nonneg R)

end FarTopology.InstantonClosed
