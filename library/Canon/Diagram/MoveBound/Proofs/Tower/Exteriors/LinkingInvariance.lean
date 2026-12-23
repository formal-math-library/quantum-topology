/-
The linking number with a continuous loop along a deformation of space.
-/
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Port.Knot.Linking.Loop

/-!
# Linking numbers along deformations of space

A differentiable curve and a loop that are moved by an isotopy of space need not stay
differentiable on the way.  The running means of the two give one linking number all along, so
at the two ends, where the curve is differentiable, the linking numbers are equal.

## Main results

* `LowDimensionalTopology.linkingIntegral_eq_mul_gaussLinkingIntegral`: the two normalisations of the
  integral.
* `LowDimensionalTopology.loopLinking_eq_port`: the linking number of the running means.
* `LowDimensionalTopology.loopLinking_eq_of_homotopy`: invariance along a deformation through disjoint
  loops.
* `LowDimensionalTopology.loopLinking_eq_of_isotopy`: invariance along an isotopy of space.
-/

open Set Function Filter
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology

/-- The Gauss integral of two curves of period `2π` is `4π` times that of their rescalings to
period `1`. -/
theorem linkingIntegral_eq_mul_gaussLinkingIntegral {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ) (hpγ : Periodic γ (2 * Real.pi))
    (hpδ : Periodic δ (2 * Real.pi)) (hne : ∀ s t, γ s ≠ δ t) :
    Knot.linkingIntegral γ δ = 4 * Real.pi * Port.gaussLinkingIntegral
      (fun s => γ (2 * Real.pi * s)) (fun s => δ (2 * Real.pi * s)) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have cγ : ContDiff ℝ 1 fun s => γ (2 * Real.pi * s) := hγ.comp (contDiff_const.mul contDiff_id)
  have cδ : ContDiff ℝ 1 fun s => δ (2 * Real.pi * s) := hδ.comp (contDiff_const.mul contDiff_id)
  have hpair : Port.AreDisjointLoops (fun s => γ (2 * Real.pi * s))
      fun s => δ (2 * Real.pi * s) :=
    ⟨cγ, cδ, fun s => by simp only [mul_add, mul_one]; exact hpγ _,
      fun s => by simp only [mul_add, mul_one]; exact hpδ _, fun s t => hne _ _⟩
  have hder : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 f → ∀ s,
      deriv (fun t => Knot.coords3 (f t)) s = Knot.coords3 (deriv f s) := fun hf s =>
    (Knot.coords3.hasFDerivAt.comp_hasDerivAt s
      (hf.differentiable one_ne_zero s).hasDerivAt).deriv
  rw [← Port.gaussLinkingIntegral_comm hpair, Knot.linkingIntegral,
    ← GaussLinking.gaussLinking_comp_mul_left hπ, div_self hπ, Port.gaussLinkingIntegral,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have dγ := hder cγ
  have dδ := hder cδ
  beta_reduce at dγ dδ
  simp only [GaussLinking.gaussLinking, dγ, dδ]
  refine intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun s _ => ?_
  simp only [GaussLinking.gaussIntegrand, GaussLinking.det3, GaussLinking.dot3,
    Knot.coords3_apply, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val,
    Prod.fst_sub, Prod.snd_sub, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs,
    sq_abs, PiLp.sub_apply]
  congr 1
  · ring
  · congr 2
    ring

variable {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
  (hp : Periodic K (2 * Real.pi))

/-- The linking number with a continuous loop is that of the rescaled curve and loop. -/
theorem loopLinking_eq_port (ℓ : C(Circle, ↥(range K)ᶜ)) :
    Knot.loopLinking hK hp ℓ = Port.loopLinking (fun s => K (2 * Real.pi * s))
      (fun s => (ℓ (Circle.exp (2 * Real.pi * s)) : EuclideanSpace ℝ (Fin 3))) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  set γ := fun s => K (2 * Real.pi * s) with hγ
  set δ := fun s : ℝ => (ℓ (Circle.exp (2 * Real.pi * s)) : EuclideanSpace ℝ (Fin 3)) with hδ
  have cγ : ContDiff ℝ 1 γ := hK.comp (contDiff_const.mul contDiff_id)
  have cδ : Continuous δ := continuous_subtype_val.comp
    (ℓ.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))
  have pγ : Periodic γ 1 := fun s => by simp only [hγ, mul_add, mul_one]; exact hp _
  have pδ : Periodic δ 1 := fun s => by
    simp only [hδ, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hfr : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, Periodic f 1 → ∀ s, f (Int.fract s) = f s :=
    fun hf s => by simpa using hf.sub_int_mul_eq ⌊s⌋ (x := s)
  -- the loop keeps a distance from the curve
  obtain ⟨c, hc0, hc⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))) |>.exists_forall_le' (a := 0)
    (f := fun z : ℝ × ℝ => ‖γ z.1 - δ z.2‖)
    ((cγ.continuous.comp continuous_fst).sub (cδ.comp continuous_snd)).norm.continuousOn
    fun z _ => norm_pos_iff.2 (sub_ne_zero.2 fun e =>
      (ℓ (Circle.exp (2 * Real.pi * z.2))).2 ⟨2 * Real.pi * z.1, e⟩)
  have hsep : ∀ s t, c ≤ ‖γ s - δ t‖ := fun s t => by
    have := hc (Int.fract s, Int.fract t) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rwa [hfr pγ, hfr pδ] at this
  obtain ⟨N, hN, hN0⟩ := ((Port.eventually_norm_runningMean_sub_lt (Γ := fun _ => δ)
    (cδ.comp continuous_snd) (fun _ => pδ) hc0).and (eventually_ge_atTop 1)).exists
  set μ := Port.runningMean N δ with hμ
  have cμ : ContDiff ℝ 1 μ := Port.contDiff_runningMean (by omega) cδ
  have pμ : Periodic μ 1 := Port.periodic_runningMean pδ
  have hnear : ∀ s, ‖μ s - δ s‖ < c := hN 0 (left_mem_Icc.2 zero_le_one)
  have hmiss : ∀ (r : I) (s t : ℝ), γ s ≠ (1 - (r : ℝ)) • δ t + (r : ℝ) • μ t := fun r s t e => by
    have h : (1 - (r : ℝ)) • δ t + (r : ℝ) • μ t ∈ Metric.ball (δ t) c :=
      convex_ball _ _ (Metric.mem_ball_self hc0)
        (by rw [Metric.mem_ball, dist_eq_norm]; exact hnear t)
        (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)
    rw [← e, Metric.mem_ball, dist_eq_norm] at h
    exact (hsep s t).not_gt h
  -- the loop of the running mean
  let μ' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => μ ((2 * Real.pi)⁻¹ * t)
  have cμ' : ContDiff ℝ 1 μ' := cμ.comp (contDiff_const.mul contDiff_id)
  have pμ' : Periodic μ' (2 * Real.pi) := fun t => by
    simp only [μ', mul_add, inv_mul_cancel₀ hπ]; exact pμ _
  let m : C(Circle, EuclideanSpace ℝ (Fin 3)) := Knot.curveLoop μ' cμ'.continuous pμ'
  have hm : ∀ t, m (Circle.exp t) = μ' t := Knot.curveLoop_exp _ _ _
  have hexp : ∀ t, (ℓ (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = δ ((2 * Real.pi)⁻¹ * t) :=
    fun t => by simp only [hδ, mul_inv_cancel_left₀ hπ]
  have hK' : ∀ t, K t = γ ((2 * Real.pi)⁻¹ * t) :=
    fun t => by simp only [hγ, mul_inv_cancel_left₀ hπ]
  let H : C(I × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) + (p.1 : ℝ) • m p.2,
      by fun_prop⟩
  have hH : ∀ p, H p ∉ range K := by
    rintro ⟨r, z⟩ ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    simp only [H, ContinuousMap.coe_mk, hexp, hm, hK'] at hs
    exact hmiss r _ _ hs
  have hm' : ∀ z, m z ∉ range K := fun z => by simpa [H] using hH (1, z)
  have h₁ : Knot.loopLinking hK hp ℓ = Knot.linkingWith hK hp m hm' :=
    Knot.linkingWith_eq_of_homotopy hK hp (ℓ := ⟨fun z => (ℓ z : EuclideanSpace ℝ (Fin 3)),
      continuous_subtype_val.comp ℓ.continuous⟩) (fun z => (ℓ z).2) hm' H hH
      (fun z => by simp [H]) (fun z => by simp [H])
  have hne : ∀ s t, K s ≠ μ' t := fun s t e => hm' (Circle.exp t) ⟨s, e.trans (hm t).symm⟩
  have hpair : Port.AreDisjointLoops γ μ := ⟨cγ, cμ, pγ, pμ, fun s t e =>
    hne (2 * Real.pi * s) (2 * Real.pi * t) (e.trans (by simp only [μ', inv_mul_cancel_left₀ hπ]))⟩
  have h₂ : Port.loopLinking γ δ = Port.linkingNumber hpair := by
    rw [← Port.loopLinking_eq_linkingNumber hpair]
    have := Port.loopLinking_eq_of_homotopy (Γ := fun _ => γ)
      (Δ := fun u t => (1 - u) • δ t + u • μ t) (cγ.continuous.comp continuous_snd)
      (by have := cμ.continuous; fun_prop) (fun _ => pγ)
      (fun u t => by simp only [pδ t, pμ t]) fun u hu s t => hmiss ⟨u, hu⟩ s t
    simpa using this
  have h₃ := Knot.linkingWith_mul_eq hK hp cμ' m hm' hm
  rw [linkingIntegral_eq_mul_gaussLinkingIntegral hK cμ' hp pμ' hne] at h₃
  simp only [μ', inv_mul_cancel_left₀ hπ] at h₃
  rw [h₁, h₂]
  have h4π : (4 * Real.pi) ≠ 0 := by positivity
  have : (Knot.linkingWith hK hp m hm' : ℝ) = Port.linkingNumber hpair := by
    rw [Port.linkingNumber_cast]
    exact mul_right_cancel₀ h4π (h₃.trans (mul_comm _ _))
  exact_mod_cast this

variable {K' : ℝ → EuclideanSpace ℝ (Fin 3)} (hK' : ContDiff ℝ 1 K')
  (hp' : Periodic K' (2 * Real.pi))

/-- **The linking number is constant along a deformation through disjoint loops.**  The curve
needs to be differentiable at the two ends only. -/
theorem loopLinking_eq_of_homotopy (G : C(ℝ × ℝ, EuclideanSpace ℝ (Fin 3)))
    (L : C(ℝ × Circle, EuclideanSpace ℝ (Fin 3)))
    (hG : ∀ u s, G (u, s + 2 * Real.pi) = G (u, s))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s z, G (u, s) ≠ L (u, z))
    (h0 : ∀ s, G (0, s) = K s) (h1 : ∀ s, G (1, s) = K' s)
    (ℓ : C(Circle, ↥(range K)ᶜ)) (hℓ : ∀ z, L (0, z) = ℓ z)
    (ℓ' : C(Circle, ↥(range K')ᶜ)) (hℓ' : ∀ z, L (1, z) = ℓ' z) :
    Knot.loopLinking hK' hp' ℓ' = Knot.loopLinking hK hp ℓ := by
  rw [loopLinking_eq_port, loopLinking_eq_port]
  have := Port.loopLinking_eq_of_homotopy (Γ := fun u s => G (u, 2 * Real.pi * s))
    (Δ := fun u s => L (u, Circle.exp (2 * Real.pi * s))) (by fun_prop) (by fun_prop)
    (fun u s => by simp only [mul_add, mul_one, hG])
    (fun u s => by simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi])
    fun u hu s t => hne u hu _ _
  simpa only [h0, h1, hℓ, hℓ'] using this.symm

/-- **The linking number is invariant under an isotopy of space.**  The isotopy needs to be
continuous only; of the moved curve only the end is differentiable. -/
theorem loopLinking_eq_of_isotopy
    (D : C(ℝ × EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)))
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, Injective fun x => D (u, x)) (hD0 : ∀ x, D (0, x) = x)
    (hK₁ : ∀ s, K' s = D (1, K s))
    (ℓ : C(Circle, ↥(range K)ᶜ)) (ℓ' : C(Circle, ↥(range K')ᶜ))
    (hℓ : ∀ z, (ℓ' z : EuclideanSpace ℝ (Fin 3)) = D (1, ℓ z)) :
    Knot.loopLinking hK' hp' ℓ' = Knot.loopLinking hK hp ℓ :=
  loopLinking_eq_of_homotopy hK hp hK' hp'
    (D.comp ⟨fun p : ℝ × ℝ => (p.1, K p.2),
      continuous_fst.prodMk (hK.continuous.comp continuous_snd)⟩)
    (D.comp ⟨fun p : ℝ × Circle => (p.1, (ℓ p.2 : EuclideanSpace ℝ (Fin 3))),
      continuous_fst.prodMk ((continuous_subtype_val.comp ℓ.continuous).comp continuous_snd)⟩)
    (fun u s => by simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hp s])
    (fun u hu s z h => (ℓ z).2 ⟨s, hD u hu h⟩) (fun s => hD0 _) (fun s => (hK₁ s).symm)
    ℓ (fun z => hD0 _) ℓ' fun z => (hℓ z).symm

end LowDimensionalTopology
