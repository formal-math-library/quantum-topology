/-
Contact forms that are changed near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Bounds
import Canon.Lemmas.EmbeddedContact.Flat.Period
import Canon.Lemmas.EmbeddedContact.Flat.ReebVector
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Flattened contact forms

In coordinates near a closed orbit a contact form is `(1 - H) dt + (x dy - y dx) / 2`. If `H` is
replaced there by its quadratic part, with a cut-off, the form remains a contact form.

## Main results

* `EmbeddedContact.Flat.IsContactTube.exists_isSmoothForm`: one-forms `f dt` with support near the
  orbit are one-forms on the manifold.
* `EmbeddedContact.Flat.IsContactTube.wedgeOne_apply`: `α ∧ dα` in the coordinates.
* `EmbeddedContact.Flat.exists_isContactForm_of_eq`: contact forms that are changed near closed
  orbits.
* `EmbeddedContact.Flat.eventually_exists_isContactForm`: the flattened contact form.
-/

open Complex Filter Set Topology Manifold3
open scoped ContDiff Manifold RealInnerProductSpace

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ r : ℝ}
  {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- Periodic functions of the coordinates with support near the axis are functions on the
manifold. -/
theorem IsContactTube.exists_contMDiff [T2Space M] (h : IsContactTube α T ρ Ψ H) (hT : 0 < T)
    (hr : r < ρ) (hb : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r →
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p)) {f : ℝ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t z, f (t + T, z) = f (t, z)) (h0 : ∀ p : ℝ × ℂ, r < ‖p.2‖ → f p = 0) :
    ∃ F : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ p : ℝ × ℂ, ‖p.2‖ < ρ → F (Ψ p) = f p) ∧
      ∀ x ∉ Ψ '' {p | ‖p.2‖ ≤ r}, F x = 0 :=
  exists_contMDiff_of_periodic hT hr h.contMDiffOn hb h.eq_iff hf.contDiffOn hp h0

/-- The value of `α ∧ dα` in the coordinates. -/
theorem IsContactTube.wedgeOne_apply (h : IsContactTube α T ρ Ψ H)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) (u v w : ℝ × ℂ) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) (Ψ p)
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p u, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p v,
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p w] =
      (1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2) *
        (u.1 * ⟪I * v.2, w.2⟫ - v.1 * ⟪I * u.2, w.2⟫ + w.1 * ⟪I * u.2, v.2⟫) := by
  have h1 (v : ℝ × ℂ) : α (Ψ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p v] =
      (1 - H p) * v.1 + ⟪I * p.2, v.2⟫ / 2 := by
    rw [← h.form_apply p v hp]
    exact congrArg (α (Ψ p)) (funext fun i => by fin_cases i; rfl)
  have h2 := h.extDeriv_apply hp (hα.differentiableWithinAt (Ψ p))
  rw [Manifold.wedgeOne_apply_two, h1, h1, h1, h2, h2, h2]
  have hsplit (v : ℝ × ℂ) : fderiv ℝ H p v =
      v.1 * fderiv ℝ H p (1, 0) + ⟪gradient (fun w => H (p.1, w)) p.2, v.2⟫ := by
    have hv : v = v.1 • (1, 0) + (0, v.2) := by ext <;> simp
    rw [inner_gradient h.contDiff, ← smul_eq_mul, ← map_smul, ← map_add, ← hv]
  rw [hsplit u, hsplit v, hsplit w]
  generalize gradient (fun w => H (p.1, w)) p.2 = g
  simp [Complex.inner]
  ring

/-- One-forms `f dt` with support near the axis are one-forms on the manifold. -/
theorem IsContactTube.exists_isSmoothForm [T2Space M] (h : IsContactTube α T ρ Ψ H) (hT : 0 < T)
    (hr0 : 0 < r) (hr : 2 * r < ρ) (hb : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 2 * r →
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p)) {f : ℝ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t z, f (t + T, z) = f (t, z)) (h0 : ∀ p : ℝ × ℂ, r < ‖p.2‖ → f p = 0) :
    ∃ σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) σ ∧
      (∀ p v : ℝ × ℂ, ‖p.2‖ < ρ → σ (Ψ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p v] = f p * v.1) ∧
      ∀ x ∉ Ψ '' {p | ‖p.2‖ ≤ r}, σ x = 0 := by
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  have hG {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : Function.Periodic g (2 * Real.pi)) :
      ∃ G : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ p v : ℝ × ℂ, ‖p.2‖ < ρ → f p ≠ 0 →
        G (Ψ p) = g (2 * Real.pi / T * p.1) ∧ Manifold.differential (𝓡 3) G (Ψ p)
          ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p v] =
            deriv g (2 * Real.pi / T * p.1) * (2 * Real.pi / T * v.1) := by
    have h1 (t : ℝ) : g (2 * Real.pi / T * (t + T)) = g (2 * Real.pi / T * t) := by
      rw [mul_add, div_mul_cancel₀ _ hT.ne', hgp]
    obtain ⟨G, hG, hG', -⟩ := h.exists_contMDiff hT hr hb
      (f := fun p => (1 - cutoff r p.2) * g (2 * Real.pi / T * p.1))
      ((contDiff_const.sub ((contDiff_cutoff r).comp contDiff_snd)).mul
        (hg.comp (contDiff_const.mul contDiff_fst))) (fun t z => by rw [h1]) fun p hp => by
          rw [cutoff_eq_one hr0 hp.le, sub_self, zero_mul]
    refine ⟨G, hG, fun p v hp hfp => ?_⟩
    have h1 : ∀ᶠ q in 𝓝 p, G (Ψ q) = g (2 * Real.pi / T * q.1) := by
      filter_upwards [hopen.mem_nhds hp, hf.continuous.continuousAt.eventually_ne hfp] with q hq
        hfq
      rw [hG' q hq, cutoff_eq_zero hr0 (not_lt.1 fun h => hfq (h0 q h)), sub_zero, one_mul]
    refine ⟨h1.self_of_nhds, ?_⟩
    have h2 := (hG.mdifferentiableAt (x := Ψ p) (by simp)).hasMFDerivAt.comp p
      ((h.contMDiffOn.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := ((hg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * Real.pi / T))).congr_of_eventuallyEq h1
    rw [Manifold.differential_apply (hG.mdifferentiableAt (by simp))]
    exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L v) (hasMFDerivAt_unique h2 h3.hasMFDerivAt)
  obtain ⟨a, ha, ha'⟩ := hG Real.contDiff_cos Real.cos_periodic
  obtain ⟨b, hb₁, hb'⟩ := hG Real.contDiff_sin Real.sin_periodic
  obtain ⟨u, hu, hu', hu0⟩ := h.exists_contMDiff hT (r := r) (by linarith)
    (fun p hp => hb p (by linarith)) (f := fun p => T / (2 * Real.pi) * f p)
      (contDiff_const.mul hf) (fun t z => by rw [hp]) fun p hp => by rw [h0 p hp, mul_zero]
  refine ⟨fun x => u x • ((a x • Manifold.differential (𝓡 3) b x) -
    b x • Manifold.differential (𝓡 3) a x), (((Manifold.isSmoothForm_differential hb₁).fun_smul
      ha).sub ((Manifold.isSmoothForm_differential ha).fun_smul hb₁)).fun_smul hu,
        fun p v hp => ?_, fun x hx => by beta_reduce; rw [hu0 x hx, zero_smul]⟩
  beta_reduce
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, hu' p hp]
  by_cases hfp : f p = 0
  · simp [hfp]
  · rw [(ha' p v hp hfp).1, (ha' p v hp hfp).2, (hb' p v hp hfp).1, (hb' p v hp hfp).2,
      Real.deriv_cos, Real.deriv_sin]
    simp only [smul_eq_mul]
    have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi / T * p.1)
    generalize Real.cos (2 * Real.pi / T * p.1) = c at h1 ⊢
    generalize Real.sin (2 * Real.pi / T * p.1) = s at h1 ⊢
    field_simp
    linear_combination v.1 * h1

/-- The coefficients of `α ∧ dα` are positive near the axis, uniformly for the flattened
functions. -/
theorem exists_pos (hT : 0 < T) (hH : ContDiff ℝ ∞ H) (hp : ∀ t z, H (t + T, z) = H (t, z))
    (h0 : ∀ t, H (t, 0) = 0) (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) :
    ∃ r, 0 < r ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < r →
      0 < 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2 ∧ ∀ δ, 0 < δ →
        0 < 1 - flattened δ H p + ⟪p.2, gradient (fun w => flattened δ H (p.1, w)) p.2⟫ / 2 := by
  obtain ⟨C, hC, -, h⟩ := exists_bounds hT hH hp h0 h1
  have key : ∀ p : ℝ × ℂ, ‖p.2‖ < min 1 (2 * C)⁻¹ → ∀ δ, 0 < δ →
      0 < 1 - flattened δ H p + ⟪p.2, gradient (fun w => flattened δ H (p.1, w)) p.2⟫ / 2 := by
    intro p hp δ hδ
    obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp
    obtain ⟨h2, h3, -⟩ := h δ hδ p.1 p.2 hp1.le
    have h4 := (abs_real_inner_le_norm p.2 (gradient (fun w => flattened δ H (p.1, w)) p.2)).trans
      (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    have h5 : C * ‖p.2‖ ^ 2 < 1 / 2 :=
      calc _ ≤ C * ‖p.2‖ := by
            gcongr
            exact pow_le_of_le_one (norm_nonneg _) hp1.le two_ne_zero
        _ < C * (2 * C)⁻¹ := by gcongr
        _ = _ := by field_simp
    have h6 := (abs_le.1 h2).2
    have h7 := (abs_le.1 h4).1
    have h8 : ‖p.2‖ * (C * ‖p.2‖) = C * ‖p.2‖ ^ 2 := by ring
    change flattened δ H p ≤ _ at h6
    linarith
  refine ⟨min 1 (2 * C)⁻¹, by positivity, fun p hp => ⟨?_, key p hp⟩⟩
  by_cases hz : p.2 = 0
  · have h2 : H p = 0 := by
      rw [← h0 p.1, ← hz]
    simp [hz, h2]
  · have hz' := norm_pos_iff.2 hz
    have h2 := key p hp (‖p.2‖ / 3) (by positivity)
    have h3 : (fun w => flattened (‖p.2‖ / 3) H (p.1, w)) =ᶠ[𝓝 p.2] fun w => H (p.1, w) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 2 * (‖p.2‖ / 3) < ‖p.2‖ by linarith)] with w hw
      exact flattened_eq (by positivity) hw.le
    have h4 : flattened (‖p.2‖ / 3) H p = H p := h3.self_of_nhds
    rwa [h4, gradient, h3.fderiv_eq] at h2

/-- **Contact forms can be changed near closed orbits**: in the coordinates `H` is replaced by a
function `K` that is `H` for `‖z‖ ≥ r`. -/
theorem exists_isContactForm_of_eq {o : Manifold.Orientation (𝓡 3) M} [T2Space M]
    (hα : IsContactForm o α) {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}
    {H K : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i)
    (h : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hr0 : 0 < r) (hr : ∀ i, 2 * r < ρ i)
    (hH : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 * r →
      0 < 1 - H i p + ⟪p.2, gradient (fun w => H i (p.1, w)) p.2⟫ / 2)
    (hK : ∀ i, ContDiff ℝ ∞ (K i)) (hKp : ∀ i t z, K i (t + T i, z) = K i (t, z))
    (hK0 : ∀ i t, K i (t, 0) = 0) (hK1 : ∀ i t, fderiv ℝ (K i) (t, 0) = 0)
    (hKr : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ r →
      0 < 1 - K i p + ⟪p.2, gradient (fun w => K i (p.1, w)) p.2⟫ / 2)
    (hHK : ∀ i (p : ℝ × ℂ), r ≤ ‖p.2‖ → K i p = H i p) :
    ∃ α', IsContactForm o α' ∧ (∀ i, IsContactTube α' (T i) (ρ i) (Ψ i) (K i)) ∧
      ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ r}) → α' x = α x := by
  have := Fintype.ofFinite ι
  have hrρ (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ r) : ‖p.2‖ < ρ i := by linarith [hr i]
  have hb (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ 2 * r) :
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p) :=
    (h i).bijective_mfderiv (hp.trans_lt (hr i)) (hα.1.differentiableWithinAt _) (hH i p hp).ne'
  choose σ hσ hσ' hσ0 using fun i => (h i).exists_isSmoothForm (hT i) hr0 (hr i) (hb i)
    (f := fun p => H i p - K i p) ((h i).contDiff.sub (hK i))
    (fun t z => by rw [(h i).periodic, hKp]) fun p hp => by rw [hHK i p hp.le, sub_self]
  have hα' : Manifold.IsSmoothForm (𝓡 3) (α + ∑ i, σ i) :=
    hα.1.add (CechDeRham.isSmoothForm_sum _ fun i _ => hσ i)
  have hval (x : M) (hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ r}) : (α + ∑ i, σ i) x = α x := by
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun i _ => hσ0 i x (hx i), add_zero]
  have h' (i : ι) : IsContactTube (α + ∑ i, σ i) (T i) (ρ i) (Ψ i) (K i) := by
    refine ⟨(h i).radius_pos, (h i).contMDiffOn, (h i).eq_iff, hK i, hKp i, fun p v hp => ?_,
      hK0 i, hK1 i⟩
    have h1 (j : ι) (_ : j ∈ Finset.univ) (hji : j ≠ i) : σ j (Ψ i p) = 0 :=
      hσ0 j _ fun ⟨q, hq, hq'⟩ => (hd hji).le_bot ⟨⟨q, hrρ j q hq, hq'⟩, p, hp, rfl⟩
    have h2 : (fun _ : Fin 1 => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p v) =
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p v] := funext fun i => by fin_cases i; rfl
    have h3 := (h i).form_apply p v hp
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single i h1 (by simp),
      ContinuousAlternatingMap.add_apply, h3, h2, hσ' i p v hp]
    ring
  refine ⟨α + ∑ i, σ i, ⟨hα', fun x b hb' => ?_⟩, h', hval⟩
  have hx' := hα.2 x b hb'
  by_cases hx : ∃ i, x ∈ Ψ i '' {p | ‖p.2‖ ≤ r}
  · obtain ⟨i, p, hp, rfl⟩ := hx
    have hp2 : ‖p.2‖ ≤ 2 * r := le_trans hp (by linarith)
    choose w hw using fun j : Fin 3 => (hb i p hp2).2
      (b (finCongr finrank_euclideanSpace_fin.symm j))
    have h1 : (fun j : Fin 3 => b (finCongr finrank_euclideanSpace_fin.symm j)) =
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p (w 0), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p (w 1),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p (w 2)] := by
      funext j
      fin_cases j <;> exact (hw _).symm
    rw [h1] at hx' ⊢
    exact (mul_pos (hKr i p hp) ((mul_pos_iff_of_pos_left (hH i p hp2)).1 (hx'.trans_eq
      ((h i).wedgeOne_apply hα.1 (hrρ i p hp) _ _ _)))).trans_eq
        ((h' i).wedgeOne_apply hα' (hrρ i p hp) _ _ _).symm
  · have h1 : ∀ᶠ y in 𝓝 x, (α + ∑ i, σ i) y = α y := by
      have h2 : ∀ i, ∀ᶠ y in 𝓝 x, y ∉ Ψ i '' {p | ‖p.2‖ ≤ r} := fun i =>
        ((h i).isClosed_image (hT i) (by linarith [hr i])).isOpen_compl.mem_nhds
          fun hi => hx ⟨i, hi⟩
      filter_upwards [eventually_all.2 h2] with y hy
      exact hval y hy
    rwa [Manifold.wedgeOne_congr _ h1.self_of_nhds (Manifold.extDeriv_congr_of_eventuallyEq h1)]

/-- **Contact forms can be flattened near closed orbits.** -/
theorem eventually_exists_isContactForm {o : Manifold.Orientation (𝓡 3) M} [T2Space M]
    (hα : IsContactForm o α) {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}
    {H : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i)
    (h : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ α', IsContactForm o α' ∧
      (∀ i, IsContactTube α' (T i) (ρ i) (Ψ i) (flattened δ (H i))) ∧
      ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ 2 * δ}) → α' x = α x := by
  choose r hr0 hr using fun i => exists_pos (hT i) (h i).contDiff (h i).periodic (h i).apply_zero
    (h i).fderiv_zero
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, 2 * (2 * δ) < min (r i) (ρ i) := eventually_all.2 fun i =>
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      |>.eventually_lt_const (lt_min (hr0 i) (h i).radius_pos)
  filter_upwards [hδ, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  have hδr (i : ι) : 2 * (2 * δ) < r i := (hδ i).trans_le (min_le_left _ _)
  exact exists_isContactForm_of_eq hα hT h hd (r := 2 * δ) (by positivity)
    (fun i => (hδ i).trans_le (min_le_right _ _)) (fun i p hp => (hr i p (hp.trans_lt (hδr i))).1)
    (fun i => contDiff_flattened (h i).contDiff δ) (fun i => flattened_periodic (h i).periodic δ)
    (fun i t => by simp [flattened, quadraticPart_eq_fibreDeriv, (h i).apply_zero])
    (fun i => fderiv_flattened_eq_zero (hT i) (h i).contDiff (h i).periodic (h i).apply_zero
      (h i).fderiv_zero hδ0) (fun i p hp => (hr i p (by linarith [hδr i])).2 δ hδ0)
    fun i p hp => flattened_eq hδ0 hp

end EmbeddedContact.Flat
