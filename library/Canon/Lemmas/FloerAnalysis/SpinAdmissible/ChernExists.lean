/-
The pairing of a domain with the first Chern class exists once there are a frame and a dual map.
-/
import Mathlib.Geometry.Manifold.SmoothApprox
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.FrameCoeffContinuous
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.TwiceDegree
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.TangentSection

/-!
# The pairing with the first Chern class exists

On a closed three-manifold with a positive frame every class of vector fields has a smooth field:
approximate the coordinates of a field of the class in the frame.  A continuous dual map of a
domain is deformed in the same way to a smooth one with lifts of the same difference.  Twice the
degree of the two being an integer, the pairing has a value.

## Main results

* `FloerAnalysis.SpinAdmissible.exists_contMDiff_field`: a class has a smooth field.
* `FloerAnalysis.SpinAdmissible.exists_contMDiff_isDual`: a domain with a continuous dual map has
  a smooth one.
* `FloerAnalysis.SpinAdmissible.exists_contMDiff_isDual_eqOn`: the same, keeping it on a closed
  set near which it is smooth.
* `FloerAnalysis.SpinAdmissible.exists_hasChernPairing`: then every class has an integer pairing
  with the domain.
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold Module HeegaardFloer HeegaardFloer.HasChernPairing

noncomputable section

namespace FloerAnalysis.SpinAdmissible

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- A class of fields on a manifold with a frame has a smooth field. -/
theorem exists_contMDiff_field
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) :
    ∃ (v : (x : M) → TangentSpace (𝓡 3) x)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      VectorFieldClass.mk v hv = VectorFieldClass.mk u hu := by
  let c : M → Fin 3 → ℝ := fun x j => he.coeff j x (u x)
  have hc : Continuous c := continuous_pi fun j => continuous_frame_coeff he hu.1 j
  have hsum : ∀ (d : Fin 3 → ℝ) (x : M) (j : Fin 3),
      (he.toBasisAt (mem_univ x)).repr (∑ i, d i • e i x) j = d j := fun d x j => by
    rw [show ∑ i, d i • e i x = (he.toBasisAt (mem_univ x)).equivFun.symm d by
      simp [Basis.equivFun_symm_apply]]
    exact congrFun ((he.toBasisAt (mem_univ x)).equivFun.apply_symm_apply d) j
  have hne : ∀ {d : Fin 3 → ℝ} {x : M}, d ≠ 0 → ∑ i, d i • e i x ≠ 0 := fun {d x} hd h =>
    hd (funext fun j => by simpa [h] using (hsum d x j).symm)
  have hc0 : ∀ x, c x ≠ 0 := fun x h => hu.2.1 x <| by
    rw [he.coeff_sum_eq u (mem_univ x)]
    exact Finset.sum_eq_zero fun i _ => by rw [show he.coeff i x (u x) = 0 from congrFun h i,
      zero_smul]
  obtain ⟨d, hd, -⟩ := Continuous.exists_contMDiff_approx (𝓡 3) ⊤ hc hc.norm
    fun x => norm_pos_iff.2 (hc0 x)
  have hd0 : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ x, t • c x + (1 - t) • d x ≠ 0 := by
    intro t ht x h
    have h1 : ‖(1 - t) • (d x - c x)‖ = ‖c x‖ := by
      rw [show (1 - t) • (d x - c x) = -c x by
        rw [smul_sub, eq_neg_of_add_eq_zero_right h]
        module, norm_neg]
    have h2 := hd x
    rw [dist_eq_norm] at h2
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])] at h1
    nlinarith [norm_nonneg ((d x : Fin 3 → ℝ) - c x), ht.1]
  let v : (x : M) → TangentSpace (𝓡 3) x := fun x => ∑ i, d x i • e i x
  have hvd : ∀ x, d x ≠ 0 := fun x h => hd0 0 (by simp) x (by simp [h])
  have hvs : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) :=
    contMDiffOn_univ.1 (ContMDiffOn.sum_section fun i _ => ContMDiffOn.smul_section
      (((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).contMDiff.comp
        d.contMDiff).contMDiffOn) (he.contMDiffOn i))
  have hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v := by
    refine ⟨hvs.continuous, fun x => hne (hvd x), fun x hx => ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  refine ⟨v, hv, hvs, Quotient.sound fun x =>
    ⟨fun t y => t • u y + (1 - t) • v y, ?_, fun t ht y _ => ?_, fun y _ => by simp⟩⟩
  · exact (Manifold.continuous_tangent_smul_add_smul (p := Prod.snd)
      (σ := fun q : ℝ × M => u q.2) (τ := fun q : ℝ × M => v q.2) (hu.1.comp continuous_snd)
      (hvs.continuous.comp continuous_snd) continuous_fst
      (continuous_const.sub continuous_fst)).continuousOn
  · have hsum' : t • u y + (1 - t) • v y = ∑ i, (t • c y + (1 - t) • d y) i • e i y := by
      rw [he.coeff_sum_eq u (mem_univ y)]
      simp only [v, c, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, add_smul]
    exact ⟨fun h => hne (hd0 t ht y) (hsum'.symm.trans h), fun hy => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact absurd hy (notMem_empty y)⟩

/-- A domain with a continuous dual map to the circle has a smooth one, the same on a closed set
near which the given one is smooth. -/
theorem exists_contMDiff_isDual_eqOn {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {φ : M → ℤ}
    {θ : M → ℂ} (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1) (h : IsDual H₁ H₂ α β φ θ)
    {K U : Set M} (hK : IsClosed K) (hU : U ∈ 𝓝ˢ K)
    (hθU : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ U) :
    ∃ θ' : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ' ∧ (∀ x, ‖θ' x‖ = 1) ∧
      IsDual H₁ H₂ α β φ θ' ∧ EqOn θ' θ K := by
  obtain ⟨G, hG, hGK, -⟩ := Continuous.exists_contMDiff_approx_and_eqOn (𝓡 3) ⊤ hθ
    (continuous_const (y := (1 : ℝ))) (fun _ => one_pos) hK hU hθU
  have hθ0 : ∀ x, θ x ≠ 0 := fun x h0 => by simpa [h0] using hθ1 x
  let w : M → ℂ := fun x => G x / θ x
  have hw1 : ∀ x, ‖w x - 1‖ < 1 := fun x => by
    simp only [w]
    rw [div_sub_one (hθ0 x), norm_div, hθ1, div_one, ← dist_eq_norm]
    exact hG x
  have hwre : ∀ x, w x ∈ Complex.slitPlane := fun x => Or.inl <| by
    have := (Complex.abs_re_le_norm (w x - 1)).trans_lt (hw1 x)
    rw [Complex.sub_re, Complex.one_re, abs_lt] at this
    linarith
  have hG0 : ∀ x, G x ≠ 0 := fun x h0 => by
    have := hw1 x
    simp [w, h0] at this
  let δ : M → ℝ := fun x => Complex.arg (w x) / (2 * π)
  have hδ : Continuous δ := (continuous_iff_continuousAt.2 fun x =>
    (Complex.continuousAt_arg (hwre x)).comp
      ((G.contMDiff.continuous.div₀ hθ hθ0).continuousAt)).div_const _
  let θ' : M → ℂ := fun x => (‖G x‖⁻¹ : ℝ) • G x
  have hθ'1 : ∀ x, ‖θ' x‖ = 1 := fun x => by
    simp [θ', hG0 x]
  have key : ∀ x, θ' x = θ x * Circle.exp (2 * π * δ x) := by
    intro x
    have h2 : (2 * π * δ x) = Complex.arg (w x) := by
      simp only [δ]
      field_simp
    have hwn : ‖w x‖ = ‖G x‖ := by simp [w, hθ1]
    have h3 := Complex.norm_mul_exp_arg_mul_I (w x)
    rw [h2, Circle.coe_exp, show Complex.exp (Complex.arg (w x) * Complex.I) =
      w x / (‖G x‖ : ℂ) by
        rw [eq_div_iff (by simpa using hG0 x), mul_comm, ← hwn, h3]]
    simp only [θ', w, Complex.real_smul, Complex.ofReal_inv]
    field_simp [hθ0 x]
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, h₁, h₂, hj⟩ := h
  have hexp : ∀ (f : M → ℝ) y, θ y = Circle.exp (2 * π * f y) →
      θ' y = Circle.exp (2 * π * (f y + δ y)) := fun f y hy => by
    rw [key, hy, mul_add, Circle.exp_add, Circle.coe_mul]
  refine ⟨θ', ?_, hθ'1, ⟨F₁, F₂, fun y => f₁ y + δ y, fun y => f₂ y + δ y, hF₁, hF₂,
    hc₁.add hδ.continuousOn, hc₂.add hδ.continuousOn, fun y hy => hexp f₁ y (h₁ y hy),
    fun y hy => hexp f₂ y (h₂ y hy), fun y hy => by simpa using hj y hy⟩, fun x hx => ?_⟩
  swap
  · simp [θ', hGK hx, hθ1]
  intro x
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖⁻¹ : ℝ) • z) (G x) :=
    ((contDiffAt_norm ℝ (hG0 x)).inv (norm_ne_zero_iff.2 (hG0 x))).smul contDiffAt_id
  exact hn.comp_contMDiffAt (f := G) (G.contMDiff x)

/-- A domain with a continuous dual map to the circle has a smooth one. -/
theorem exists_contMDiff_isDual {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {φ : M → ℤ}
    {θ : M → ℂ} (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1) (h : IsDual H₁ H₂ α β φ θ) :
    ∃ θ' : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ' ∧ (∀ x, ‖θ' x‖ = 1) ∧
      IsDual H₁ H₂ α β φ θ' := by
  obtain ⟨θ', h1, h2, h3, -⟩ := exists_contMDiff_isDual_eqOn hθ hθ1 h isClosed_empty
    mem_nhdsSet_empty contMDiffOn_empty
  exact ⟨θ', h1, h2, h3⟩

/-- On a manifold with a positive frame each class has an integer pairing with each domain that
has a continuous dual map to the circle. -/
theorem exists_hasChernPairing {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {φ : M → ℤ}
    (o : Manifold.Orientation (𝓡 3) M)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1) (h : IsDual H₁ H₂ α β φ θ)
    (s : VectorFieldClass (𝓡 3) M) : ∃ k : ℤ, HasChernPairing o H₁ H₂ α β φ s k := by
  induction s using Quotient.ind with
  | _ u =>
    obtain ⟨v, hv, hvs, hvc⟩ := exists_contMDiff_field he u.2
    obtain ⟨θ', hθ's, hθ'1, hd⟩ := exists_contMDiff_isDual hθ hθ1 h
    obtain ⟨k, hk⟩ := exists_int_two_mul_degree o he ho hθ's hθ'1 hvs hv.2.1
    exact ⟨k, e, he, v, hv, θ', ho, hvc, hvs, hθ's, hθ'1, hd, hk⟩

end FloerAnalysis.SpinAdmissible
