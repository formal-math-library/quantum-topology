/-
Holomorphic functions without zeros off finitely many hyperplanes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Osgood
import Mathlib.Analysis.Complex.AbsMax

/-!
# Holomorphic functions without zeros off finitely many hyperplanes

Near a point a holomorphic function without zeros off finitely many hyperplanes through the point
is a product of powers of the equations of the hyperplanes and a function without zeros.  If it is
zero at the point then it vanishes on one of the hyperplanes, by the maximum principle on the lines
in a direction transversal to all of them; so one can divide by its equation.

## Main results

* `FurtherNotions.DeligneWeight.exists_eq_add_smul`: division by a linear function with remainder.
* `FurtherNotions.DeligneWeight.exists_eq_prod_pow_mul`: the factorisation.
* `FurtherNotions.DeligneWeight.exists_eq_prod_coordinate_pow_mul`: the factorisation for coordinate
  hyperplanes.
-/

open Filter Metric Set StableMappingClass.Moduli Topology

namespace FurtherNotions.DeligneWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Division by a linear function**: near zero a holomorphic map is the sum of a map that does not
depend on `l` and a multiple of `l`. -/
theorem exists_eq_add_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (l : E →L[ℂ] ℂ) (e : E) {g : E → F}
    (hg : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z) : ∃ h : E → F,
      (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ h z) ∧ ∀ᶠ z in 𝓝 0, g z = g (z - l z • e) + l z • h z := by
  have := FiniteDimensional.complete ℂ F
  obtain ⟨U, hU, hUo, h0⟩ := _root_.eventually_nhds_iff.1 hg
  let φ : E × ℂ → E := fun b => b.1 - l b.1 • e + b.2 • e
  have hφ : Continuous φ := by fun_prop
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hUo.preimage (hφ.comp (Continuous.prodMk_right (0 : E)))).mem_nhds
      (show φ (0, 0) ∈ U by simpa [φ] using h0))
  let W : Set (E × ℂ) := {b | φ b ∈ U ∧ b.2 ≠ 0 ∧ b.2 - l b.1 ≠ 0}
  have hW : IsOpen W := (hUo.preimage hφ).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))
  let Φ : E × ℂ → F := fun b => (b.2 * (b.2 - l b.1))⁻¹ • g (φ b)
  have hΦ : DifferentiableOn ℂ Φ W := fun b hb => by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.smul ?_ ?_)
    · exact DifferentiableAt.inv (by fun_prop) (mul_ne_zero hb.2.1 hb.2.2)
    · exact (hU _ hb.1).comp b (by fun_prop)
  have hsphere : ∀ ζ ∈ sphere (0 : ℂ) ρ, ((0 : E), ζ) ∈ W := fun ζ hζ => by
    have : ζ ≠ 0 := ne_of_mem_sphere hζ hρ.ne'
    exact ⟨hρU (sphere_subset_closedBall hζ), this, by simpa using this⟩
  refine ⟨fun b => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ), Φ (b, ζ), ?_, ?_⟩
  · filter_upwards [eventually_forall_sphere hW hsphere] with b hb
    obtain ⟨L, hL, -⟩ := hasFDerivAt_circleIntegral_param hW hΦ hρ.le hb
    exact hL.differentiableAt.const_smul _
  · have hball : ∀ᶠ b in 𝓝 (0 : E), ∀ ζ ∈ closedBall (0 : ℂ) ρ, φ (b, ζ) ∈ U :=
      (isCompact_closedBall 0 ρ).eventually_forall_of_forall_eventually fun ζ hζ =>
        (hUo.preimage hφ).eventually_mem (hρU hζ)
    filter_upwards [hball, eventually_forall_sphere hW hsphere,
      l.continuous.continuousAt.preimage_mem_nhds
        (show ball (0 : ℂ) ρ ∈ 𝓝 (l 0) by simpa using ball_mem_nhds 0 hρ)] with b hb hbW hbl
    have hd : DiffContOnCl ℂ (fun ζ => g (φ (b, ζ))) (ball 0 ρ) :=
      DifferentiableOn.diffContOnCl_ball (U := closedBall 0 ρ) (fun ζ hζ =>
        ((hU _ (hb ζ hζ)).comp ζ (by fun_prop)).differentiableWithinAt) subset_rfl
    have hc : ContinuousOn (fun ζ => g (φ (b, ζ))) (sphere 0 ρ) :=
      hd.continuousOn_ball.mono sphere_subset_closedBall
    have h1 := hd.circleIntegral_sub_inv_smul hbl
    have h2 := hd.circleIntegral_sub_inv_smul (mem_ball_self hρ)
    have hi (w : ℂ) (hw : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ - w ≠ 0) :
        CircleIntegrable (fun ζ => (ζ - w)⁻¹ • g (φ (b, ζ))) 0 ρ :=
      ContinuousOn.circleIntegrable hρ.le
        ((ContinuousOn.inv₀ (by fun_prop) hw).smul hc)
    have h3 : l b • ∮ ζ in C(0, ρ), Φ (b, ζ) =
        (2 * Real.pi * Complex.I : ℂ) • (g (φ (b, l b)) - g (φ (b, 0))) := by
      rw [smul_sub, ← h1, ← h2, ← circleIntegral.integral_sub
        (hi _ fun ζ hζ => (hbW ζ hζ).2.2) (hi _ fun ζ hζ => by simpa using (hbW ζ hζ).2.1),
        ← circleIntegral.integral_smul]
      refine circleIntegral.integral_congr hρ.le fun ζ hζ => ?_
      have h0 := (hbW ζ hζ).2.1
      have h1 := (hbW ζ hζ).2.2
      simp only [Φ, ← sub_smul, smul_smul, sub_zero]
      congr 1
      simp only at h0 h1
      field_simp
      ring
    rw [smul_comm, h3, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
    simp [φ]

/-- Finitely many holomorphic functions that are not zero near a point have no zeros at some points
near it. -/
theorem frequently_forall_ne_zero {ι : Type*} [Finite ι] {f : ι → E → ℂ}
    (hf : ∀ i, ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (f i) z) (h0 : ∀ i, ¬∀ᶠ z in 𝓝 0, f i z = 0) :
    ∃ᶠ z in 𝓝 0, ∀ i, f i z ≠ 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨R, hR, hRf⟩ := Metric.nhds_basis_ball.mem_iff.1 (eventually_all.2 hf)
  have hd : ∀ i, DifferentiableOn ℂ (f i) (ball 0 R) := fun i z hz =>
    (hRf hz i).differentiableWithinAt
  have key : ∀ (s : Finset ι) (V : Set E), IsOpen V → V.Nonempty → V ⊆ ball 0 R →
      ∃ z ∈ V, ∀ i ∈ s, f i z ≠ 0 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun V _ ⟨z, hz⟩ _ => ⟨z, hz, by simp⟩
    | insert i s _ ih =>
      intro V hV ⟨x, hx⟩ hVR
      obtain ⟨z, hz, hzs⟩ := ih (V ∩ f i ⁻¹' {0}ᶜ)
        (((hd i).continuousOn.mono hVR).isOpen_inter_preimage hV isOpen_compl_singleton)
        (by
          by_contra! h
          refine h0 i (((analyticOnNhd_of_differentiableOn isOpen_ball
            (hd i)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
              (convex_ball 0 R).isPreconnected (hVR hx) ?_).eventuallyEq_of_mem
                (ball_mem_nhds 0 hR))
          filter_upwards [hV.mem_nhds hx] with y hy
          by_contra hy0
          exact h.subset ⟨hy, hy0⟩) (inter_subset_left.trans hVR)
      exact ⟨z, hz.1, (Finset.forall_mem_insert _ _ _).2 ⟨hz.2, hzs⟩⟩
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨V, hVU, hV, hV0⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (ball_mem_nhds 0 hR))
  obtain ⟨z, hz, hzf⟩ := key Finset.univ V hV ⟨0, hV0⟩ fun z hz => (hVU hz).2
  exact ⟨z, (hVU hz).1, fun i => hzf i (Finset.mem_univ i)⟩

omit [FiniteDimensional ℂ E] in
private theorem tendsto_smul_zero (v : E) : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) :=
  (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ v)

variable {ι : Type*} {l : ι → E →L[ℂ] ℂ} {v : E}

/-- A holomorphic function without zeros off finitely many hyperplanes that is zero at a common
point of the hyperplanes vanishes on one of them. -/
theorem exists_eventually_eq_zero [Finite ι] (hv : ∀ i, l i v ≠ 0) {g : E → ℂ}
    (hg : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z)
    (h0 : ∀ᶠ z in 𝓝 0, (∀ i, l i z ≠ 0) → g z ≠ 0) (hz : g 0 = 0) :
    ∃ i, ∀ᶠ z in 𝓝 0, l i z = 0 → g z = 0 := by
  by_contra hne
  let π : ι → E → E := fun i c => c - (l i c / l i v) • v
  have hπ : ∀ i, Differentiable ℂ (π i) := fun i => by fun_prop
  have hπ0 : ∀ i, Tendsto (π i) (𝓝 0) (𝓝 0) := fun i =>
    (hπ i).continuous.tendsto' 0 0 (by simp [π])
  have hfreq : ∃ᶠ c in 𝓝 0, ∀ i, g (π i c) ≠ 0 := by
    refine frequently_forall_ne_zero (fun i => ?_) fun i h => hne ⟨i, ?_⟩
    · filter_upwards [(hπ0 i).eventually hg] with c hc
      exact hc.comp c (hπ i c)
    · filter_upwards [h] with z hz hl
      simpa [π, hl] using hz
  obtain ⟨R, hR, hRg⟩ := Metric.nhds_basis_ball.mem_iff.1 (hg.and h0)
  obtain ⟨ρ, hρ, hρR⟩ : ∃ ρ > 0, ∀ t ∈ closedBall (0 : ℂ) ρ, t • v ∈ ball (0 : E) R :=
    Metric.nhds_basis_closedBall.mem_iff.1 (tendsto_smul_zero v (ball_mem_nhds 0 hR))
  have hadd : Continuous fun p : E × ℂ => p.1 + p.2 • v := by fun_prop
  have hsphere : ∀ t ∈ sphere (0 : ℂ) ρ, g (t • v) ≠ 0 := fun t ht =>
    (hRg (hρR t (sphere_subset_closedBall ht))).2 fun i => by
      rw [map_smul]
      exact smul_ne_zero (ne_of_mem_sphere ht hρ.ne') (hv i)
  have hcont : ContinuousOn (fun t : ℂ => ‖g (t • v)‖) (sphere 0 ρ) := fun t ht =>
    ((hRg (hρR t (sphere_subset_closedBall ht))).1.continuousAt.comp (f := fun t : ℂ => t • v)
      (by fun_prop)).norm.continuousWithinAt
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) hcont
  have hε : 0 < ‖g (t₀ • v)‖ / 2 := half_pos (norm_pos_iff.2 (hsphere t₀ ht₀))
  have h1 : ∀ᶠ c in 𝓝 (0 : E), ∀ t ∈ sphere (0 : ℂ) ρ, ‖g (t₀ • v)‖ / 2 < ‖g (c + t • v)‖ :=
    (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually fun t ht => by
      refine (ContinuousAt.norm (ContinuousAt.comp (f := fun p : E × ℂ => p.1 + p.2 • v)
        (g := g) ?_ hadd.continuousAt)).eventually_const_lt ?_
      · simpa using (hRg (hρR t (sphere_subset_closedBall ht))).1.continuousAt
      · simpa using (half_lt_self (norm_pos_iff.2 (hsphere t₀ ht₀))).trans_le (hmin ht)
  have h2 : ∀ᶠ c in 𝓝 (0 : E), ∀ t ∈ closedBall (0 : ℂ) ρ, c + t • v ∈ ball (0 : E) R :=
    (isCompact_closedBall (0 : ℂ) ρ).eventually_forall_of_forall_eventually fun t ht =>
      (isOpen_ball.preimage hadd).eventually_mem (by simpa using hρR t ht)
  have h3 : ∀ᶠ c in 𝓝 (0 : E), ‖g c‖ < ‖g (t₀ • v)‖ / 2 :=
    hg.self_of_nhds.continuousAt.norm.eventually_lt_const (by simpa [hz] using hε)
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := (hfreq.and_eventually (h1.and (h2.and h3))).exists
  have hc0 : ∀ t ∈ closedBall (0 : ℂ) ρ, g (c + t • v) ≠ 0 := fun t ht h => by
    obtain ⟨i, hi⟩ : ∃ i, l i (c + t • v) = 0 := by
      by_contra! hl
      exact (hRg (hc2 t ht)).2 hl h
    refine hc i ?_
    rw [map_add, map_smul, smul_eq_mul, ← eq_neg_iff_add_eq_zero] at hi
    rwa [show π i c = c + t • v by simp [π, hi, neg_div, mul_div_cancel_right₀ _ (hv i)]]
  have hd : DifferentiableOn ℂ (fun t : ℂ => (g (c + t • v))⁻¹) (closedBall 0 ρ) := fun t ht =>
    (((hRg (hc2 t ht)).1.comp (f := fun t : ℂ => c + t • v) t (by fun_prop)).fun_inv
      (hc0 t ht)).differentiableWithinAt
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 ρ) isBounded_ball
    (hd.diffContOnCl_ball subset_rfl) (C := (‖g (t₀ • v)‖ / 2)⁻¹) (fun t ht => by
      rw [norm_inv]
      exact inv_anti₀ hε (hc1 t (frontier_ball_subset_sphere ht)).le)
    (subset_closure (mem_ball_self hρ))
  rw [zero_smul, add_zero, norm_inv, inv_le_inv₀ (norm_pos_iff.2 ?_) hε] at this
  · exact this.not_gt hc3
  · simpa using hc0 0 (mem_closedBall_self hρ.le)

/-- The factorisation of a holomorphic function without zeros off finitely many hyperplanes, by
induction on its order on a line transversal to the hyperplanes. -/
private theorem exists_eq_prod_pow_mul_aux [Fintype ι] (hv : ∀ i, l i v ≠ 0) (n : ℕ) :
    ∀ {g : E → ℂ},
    (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z) → (∀ᶠ z in 𝓝 0, (∀ i, l i z ≠ 0) → g z ≠ 0) →
    (∃ k : ℂ → ℂ, ContinuousAt k 0 ∧ k 0 ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] 0, g (t • v) = t ^ n * k t) →
    ∃ (a : ι → ℕ) (u : E → ℂ), (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ u z) ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, g z = (∏ i, l i z ^ a i) * u z := by
  induction n with
  | zero =>
    intro g hg _ ⟨k, hk, hk0, hgk⟩
    refine ⟨0, g, hg, fun h => hk0 ?_, by simp⟩
    have h1 : Tendsto (fun t : ℂ => g (t • v)) (𝓝[≠] 0) (𝓝 (g 0)) :=
      hg.self_of_nhds.continuousAt.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_smul_zero v))
    refine (tendsto_nhds_unique (h1.congr' ?_) (tendsto_nhdsWithin_of_tendsto_nhds hk)).symm.trans h
    filter_upwards [hgk] with t ht
    rw [ht, pow_zero, one_mul]
  | succ n ih =>
    classical
    intro g hg h0 ⟨k, hk, hk0, hgk⟩
    by_cases hz : g 0 = 0
    · obtain ⟨i, hi⟩ := exists_eventually_eq_zero hv hg h0 hz
      let e : E := (l i v)⁻¹ • v
      have he : l i e = 1 := by simp [e, hv i]
      obtain ⟨h, hh, hgh⟩ := exists_eq_add_smul (l i) e hg
      have hproj : Tendsto (fun z : E => z - l i z • e) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) 0 0 (by simp)
      have hgl : ∀ᶠ z in 𝓝 0, g z = l i z * h z := by
        filter_upwards [hgh, hproj.eventually hi] with z hz hz'
        rw [hz, hz' (by simp [he]), zero_add, smul_eq_mul]
      obtain ⟨a, u, hu, hu0, hau⟩ := ih hh (by
        filter_upwards [hgl, h0] with z hz h0 hl h
        exact h0 hl (by rw [hz, h, mul_zero])) ⟨fun t => k t / l i v, hk.div_const _,
          div_ne_zero hk0 (hv i), by
            filter_upwards [hgk, self_mem_nhdsWithin, ((tendsto_smul_zero v).eventually
              hgl).filter_mono nhdsWithin_le_nhds] with t ht ht0 htl
            rw [ht, map_smul, smul_eq_mul] at htl
            rw [mul_div_assoc', eq_div_iff (hv i)]
            exact mul_left_cancel₀ ht0 (by linear_combination -htl)⟩
      refine ⟨a + Pi.single i 1, u, hu, hu0, ?_⟩
      filter_upwards [hgl, hau] with z hz hz'
      have hprod : ∏ j, l j z ^ (Pi.single i 1 : ι → ℕ) j = l i z := by
        rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero])
          (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]
      simp only [hz, hz', Pi.add_apply, pow_add, Finset.prod_mul_distrib, hprod]
      ring
    · exact ⟨0, g, hg, hz, by simp⟩

/-- **Holomorphic functions without zeros off finitely many hyperplanes** are products of powers of
the equations and a function without zeros. -/
theorem exists_eq_prod_pow_mul [Fintype ι] (hl : ∀ i, l i ≠ 0) {g : E → ℂ}
    (hg : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z)
    (h0 : ∀ᶠ z in 𝓝 0, (∀ i, l i z ≠ 0) → g z ≠ 0) :
    ∃ (a : ι → ℕ) (u : E → ℂ), (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ u z) ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, g z = (∏ i, l i z ^ a i) * u z := by
  obtain ⟨v, hv⟩ := exists_forall_apply_ne_zero hl
  have hline := tendsto_smul_zero v
  have ha : AnalyticAt ℂ (fun t : ℂ => g (t • v)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 <| by
      filter_upwards [hline.eventually hg] with t ht
      exact ht.comp (f := fun t : ℂ => t • v) t (by fun_prop)
  obtain ⟨n, k, hk, hk0, hgk⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h => by
    obtain ⟨t, ht, ht', ht0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (((hline.eventually h0).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ)))).exists
    exact ht' (fun i => by simpa [hv i] using ht0) ht
  refine exists_eq_prod_pow_mul_aux hv n hg h0 ⟨k, hk.continuousAt, hk0, ?_⟩
  filter_upwards [hgk.filter_mono nhdsWithin_le_nhds] with t ht
  simpa using ht

/-- **The factorisation for coordinate hyperplanes.** -/
theorem exists_eq_prod_coordinate_pow_mul {d : ℕ} (T : Finset (Fin d)) {g : (Fin d → ℂ) → ℂ}
    (hg : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z)
    (h0 : ∀ᶠ z in 𝓝 0, (∀ i ∈ T, z i ≠ 0) → g z ≠ 0) :
    ∃ (a : Fin d → ℕ) (u : (Fin d → ℂ) → ℂ), (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ u z) ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, g z = (∏ i ∈ T, z i ^ a i) * u z := by
  classical
  obtain ⟨a, u, hu, hu0, h⟩ := exists_eq_prod_pow_mul (ι := T)
    (l := fun i => ContinuousLinearMap.proj i.1) (fun i h => by
      simpa using congr($h (Pi.single i.1 1))) hg (by simpa using h0)
  refine ⟨fun i => if hi : i ∈ T then a ⟨i, hi⟩ else 0, u, hu, hu0, ?_⟩
  filter_upwards [h] with z hz
  rw [hz, ← Finset.prod_coe_sort T]
  exact congrArg (· * u z) (Finset.prod_congr rfl fun i _ => by simp)

end FurtherNotions.DeligneWeight
