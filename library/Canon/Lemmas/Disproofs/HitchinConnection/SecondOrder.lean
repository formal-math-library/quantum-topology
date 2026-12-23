/-
Decompositions of a bivector along coordinate fields, and the second order term on a square.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.CriticalPoint

/-!
# The second order term of Hitchin's operator on a square

* `Disproofs.isBivectorDecomposition_of_coord`: a bivector decomposes along the vectors that
  represent the coordinates of a basis.
* `Disproofs.exists_contDiffAt_representative`: these vectors depend smoothly on the form.
* `Disproofs.sum_covDeriv_sq`: on the square of a section the second order term is twice the
  section times its own, plus the value of the bivector at two copies of the derivative.
-/

open Filter Module QuantumRep.SUn
open scoped Manifold Topology ContDiff

noncomputable section

namespace Disproofs

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a non-degenerate form `Ω` and a basis `b` let `X i` be the vectors with
`Ω (X i, w) = b.coord i w`.  They decompose every bivector `G`, with the coefficients
`G (Ω(·, b i), Ω(·, b j))`. -/
theorem isBivectorDecomposition_of_coord {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    (hnd : ∀ w, (∀ v, Ω v w = 0) → w = 0) (G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)) {N : ℕ}
    (b : Basis (Fin N) ℝ E) {X : Fin N → E} (hX : ∀ i w, Ω (X i) w = b.coord i w) :
    IsBivectorDecomposition G (complexCovector Ω) (fun v w => Ω v w)
      (fun i j => G (complexCovector Ω (b i)) (complexCovector Ω (b j))) X := by
  have h1 : ∀ Z, complexCovector Ω Z = ∑ j, (Ω (X j) Z : ℂ) • complexCovector Ω (b j) := fun Z => by
    ext v
    have h2 := congrArg (fun w => (Ω v w : ℂ)) (b.sum_repr Z)
    simp only [map_sum, map_smul, smul_eq_mul] at h2
    simp only [complexCovector, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Complex.ofRealCLM_apply, sum_apply, smul_apply, smul_eq_mul, hX, Basis.coord_apply]
    rw [← h2]
    push_cast
    rfl
  intro α Z
  obtain ⟨Z₁, Z₂, hα⟩ := exists_eq_complexCovector hnd α
  have h3 : α = ∑ i, α (X i) • complexCovector Ω (b i) := by
    have h4 : ∀ i, α (X i) = (Ω (X i) Z₁ : ℂ) + Complex.I * (Ω (X i) Z₂ : ℂ) := fun i => by
      rw [hα]
      rfl
    ext v
    have h5 : α v = complexCovector Ω Z₁ v + Complex.I * complexCovector Ω Z₂ v := by rw [hα]; rfl
    rw [h5, h1 Z₁, h1 Z₂]
    simp only [sum_apply, smul_apply, smul_eq_mul, h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  conv_lhs => rw [h1 Z, h3]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- For a smooth family of forms, non-degenerate at `x₀`, the vectors that represent a covector
depend smoothly on the point near `x₀`. -/
theorem exists_contDiffAt_representative {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {B : D → E →L[ℝ] E →L[ℝ] ℝ} {x₀ : D} (hB : ContDiffAt ℝ ∞ B x₀)
    (hnd : ∀ v, (∀ w, B x₀ v w = 0) → v = 0) :
    ∃ S : D → (E →L[ℝ] ℝ) →L[ℝ] E, ContDiffAt ℝ ∞ S x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ α, B x (S x α) = α := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinj : Function.Injective (B x₀).toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv =>
    hnd v fun w => congrArg (fun f : E →L[ℝ] ℝ => f w) hv
  have hdim : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← Subspace.dual_finrank_eq (K := ℝ) (V := E)]
    exact LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap
  let L : E ≃L[ℝ] E →L[ℝ] ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim).toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] E →L[ℝ] ℝ) = B x₀ := by ext v w; rfl
  refine ⟨fun x => (B x).inverse, ?_, ?_⟩
  · exact ContDiffAt.comp x₀ (hL ▸ contDiffAt_map_inverse L) hB
  · filter_upwards [hB.continuousAt.preimage_mem_nhds (hL ▸ ContinuousLinearEquiv.nhds L)]
      with x ⟨L', hL'⟩ α
    rw [← hL', ContinuousLinearMap.inverse_equiv]
    exact L'.apply_symm_apply α

end Linear

section Product

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ)

/-- The covariant derivative satisfies Leibniz' rule for the product of sections of two powers. -/
theorem covDeriv_mul_apply {f f' : P → ℂ} {p : P} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f p)
    (hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f' p) (k l : ℕ) (v : F) :
    covDeriv I θ (k + l) (fun q => f q * f' q) p v =
      f p * covDeriv I θ l f' p v + covDeriv I θ k f p v * f' p := by
  have h : mfderiv I 𝓘(ℝ, ℂ) (fun q => f q * f' q) p = _ :=
    (hf.hasMFDerivAt.mul hf'.hasMFDerivAt).mfderiv
  simp only [covDeriv, h]
  change f p * (id (mfderiv I 𝓘(ℝ, ℂ) f' p v) : ℂ) + f' p * (id (mfderiv I 𝓘(ℝ, ℂ) f p v) : ℂ) +
    (((k + l : ℕ) : ℝ) * θ p v : ℝ) * Complex.I * (f p * f' p) = _
  push_cast
  ring

/-- The covariant derivative depends only on the germ of the section. -/
theorem covDeriv_congr {f f' : P → ℂ} {p : P} (h : f =ᶠ[𝓝 p] f') (k : ℕ) (v : F) :
    covDeriv I θ k f p v = covDeriv I θ k f' p v := by
  simp only [covDeriv, h.mfderiv_eq, h.self_of_nhds]
  rfl

/-- **The second order term on a square.**  Along vectors `W i` with coefficients `a i j` let
`Δ s = ∑ ∇_{W i} (a i j ∇_{W j} s)`.  Then `Δ (s²) = 2 s Δ s + 2 ∑ a i j ∇_{W i} s ∇_{W j} s`. -/
theorem sum_covDeriv_sq {s : P → ℂ} {k N : ℕ} {a : Fin N → Fin N → P → ℂ} {W : Fin N → P → F}
    {p : P}
    (hs : ∀ᶠ q in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, ℂ) s q)
    (hW : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun q => a i j q * covDeriv I θ k s q (W j q)) p) :
    ∑ i, ∑ j, covDeriv I θ (k + k)
        (fun q => a i j q * covDeriv I θ (k + k) (fun q => s q * s q) q (W j q)) p (W i p) =
      2 * s p * ∑ i, ∑ j, covDeriv I θ k (fun q => a i j q * covDeriv I θ k s q (W j q)) p (W i p) +
        2 * ∑ i, ∑ j, a i j p * covDeriv I θ k s p (W i p) * covDeriv I θ k s p (W j p) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (fun q => a i j q * covDeriv I θ (k + k) (fun q => s q * s q) q (W j q)) =ᶠ[𝓝 p]
      fun q => (2 * s q) * (a i j q * covDeriv I θ k s q (W j q)) := by
    filter_upwards [hs] with q hq
    rw [covDeriv_mul_apply θ hq hq]
    ring
  have hc : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun _ : P => (2 : ℂ)) p := mdifferentiableAt_const
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun q => 2 * s q) p :=
    (hc.hasMFDerivAt.mul hs.self_of_nhds.hasMFDerivAt).mdifferentiableAt
  have h3 : covDeriv I θ k (fun q => 2 * s q) p (W i p) = 2 * covDeriv I θ k s p (W i p) := by
    have h4 := covDeriv_mul_apply θ hc hs.self_of_nhds 0 k (W i p)
    have h5 : covDeriv I θ 0 (fun _ : P => (2 : ℂ)) p (W i p) = 0 := by
      simp only [covDeriv, mfderiv_const, Nat.cast_zero, zero_mul, Complex.ofReal_zero, add_zero]
      rfl
    rwa [zero_add, h5, zero_mul, add_zero] at h4
  rw [covDeriv_congr θ h1, covDeriv_mul_apply θ h2 (hW i j), h3]
  ring

end Product

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
