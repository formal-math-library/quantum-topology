/-
Perturbations of a symmetric family by invariant gradient fields.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Family
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Fredholm
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Perturbed families

A phase family `Φ` is perturbed by `ρ t • ∑ i, s i • V i x` for equivariant fields `V i` with
symmetric compact derivatives, orthogonal to the phases, and a cut-off `ρ` in the parameter.  The
result is again a phase family whose derivatives in `D` have compact resolvent.

## Main definitions and results

* `SymmetricFamilyCount.IsPerturbationField`: the admissible fields.
* `SymmetricFamilyCount.perturbed`: the perturbed family.
* `SymmetricFamilyCount.IsPhaseFamily.perturb`: it is a phase family.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace SymmetricFamilyCount

variable {D H G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [Group G] [MulAction G D]

/-- An admissible field of perturbation: smooth, equivariant, orthogonal to the phases, with
compact symmetric derivatives. -/
structure IsPerturbationField (j : D →L[ℝ] H) (J : H →L[ℝ] H) (U : G → H ≃ₗᵢ[ℝ] H)
    (V : D → H) : Prop where
  contDiff : ContDiff ℝ ∞ V
  equivariant : ∀ (g : G) (x : D), V (g • x) = U g (V x)
  orthogonal : ∀ x, ⟪V x, J (j x)⟫ = 0
  symm : ∀ x a a', ⟪fderiv ℝ V x a, j a'⟫ = ⟪j a, fderiv ℝ V x a'⟫
  isCompactOperator : ∀ x, IsCompactOperator (fderiv ℝ V x)

variable {ι : Type*} [Fintype ι]

/-- The family perturbed by the combination of the fields `V i` with coefficients `s i`, cut off
in the parameter by `ρ`. -/
def perturbed (Φ : ℝ × D → H) (ρ : ℝ → ℝ) (V : ι → D → H) (s : ι → ℝ) (z : ℝ × D) : H :=
  Φ z + ρ z.1 • ∑ i, s i • V i z.2

variable {j : D →L[ℝ] H} {J : H →L[ℝ] H} {JD : D →L[ℝ] D} {A : G → D ≃L[ℝ] D}
  {U : G → H ≃ₗᵢ[ℝ] H} {Φ : ℝ × D → H} {W : Set (ℝ × D)} {ρ : ℝ → ℝ} {V : ι → D → H}

omit [Group G] [MulAction G D] [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem perturbed_zero (z : ℝ × D) : perturbed Φ ρ V 0 z = Φ z := by
  simp [perturbed]

theorem contDiffOn_perturbed (hΦ : ContDiffOn ℝ ∞ Φ W) (hρ : ContDiff ℝ ∞ ρ)
    (hV : ∀ i, IsPerturbationField j J U (V i)) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × D) × (ι → ℝ) => perturbed Φ ρ V q.2 q.1) (W ×ˢ univ) := by
  refine (hΦ.comp contDiff_fst.contDiffOn fun q hq => hq.1).add (ContDiff.contDiffOn ?_)
  exact (hρ.comp (contDiff_fst.comp contDiff_fst)).smul (ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd).smul
      ((hV i).contDiff.comp (contDiff_snd.comp contDiff_fst)))

theorem hasFDerivAt_perturbed (hρ : ContDiff ℝ ∞ ρ) (hV : ∀ i, IsPerturbationField j J U (V i))
    (s : ι → ℝ) {z : ℝ × D} {Φ' : ℝ × D →L[ℝ] H} (hΦ : HasFDerivAt Φ Φ' z) :
    HasFDerivAt (perturbed Φ ρ V s)
      (Φ' + (ρ z.1 • (∑ i, s i • fderiv ℝ (V i) z.2) ∘L .snd ℝ ℝ D
        + (deriv ρ z.1 • ContinuousLinearMap.fst ℝ ℝ D).smulRight (∑ i, s i • V i z.2))) z := by
  have h1 : HasFDerivAt (fun y : ℝ × D => ρ y.1) (deriv ρ z.1 • ContinuousLinearMap.fst ℝ ℝ D) z :=
    ((hρ.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × D => ∑ i, s i • V i y.2)
      ((∑ i, s i • fderiv ℝ (V i) z.2) ∘L .snd ℝ ℝ D) z := by
    have h := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (((hV i).contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
        (hasFDerivAt_snd (p := z))).const_smul (s i)
    refine h.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun w => by simp
  exact hΦ.add (h1.smul h2)

theorem spaceDeriv_perturbed (hρ : ContDiff ℝ ∞ ρ) (hV : ∀ i, IsPerturbationField j J U (V i))
    (s : ι → ℝ) {z : ℝ × D} (hΦ : DifferentiableAt ℝ Φ z) :
    spaceDeriv (perturbed Φ ρ V s) z =
        spaceDeriv Φ z + ρ z.1 • ∑ i, s i • fderiv ℝ (V i) z.2 ∧
      timeDeriv (perturbed Φ ρ V s) z = timeDeriv Φ z + deriv ρ z.1 • ∑ i, s i • V i z.2 := by
  have h := (hasFDerivAt_perturbed hρ hV s hΦ.hasFDerivAt).fderiv
  refine ⟨ContinuousLinearMap.ext fun w => ?_, ?_⟩
  · simp [spaceDeriv, h]
  · simp [timeDeriv, h]

variable [CompleteSpace D] [CompleteSpace H]

omit [CompleteSpace D] [CompleteSpace H] in
theorem isCompactOperator_sum (hV : ∀ i, IsPerturbationField j J U (V i)) (c : ℝ) (s : ι → ℝ)
    (x : D) : IsCompactOperator (c • ∑ i, s i • fderiv ℝ (V i) x : D →L[ℝ] H) := by
  have h : IsCompactOperator (∑ i, s i • fderiv ℝ (V i) x : D →L[ℝ] H) :=
    Finset.sum_induction _ (fun T : D →L[ℝ] H => IsCompactOperator T)
      (fun T T' h h' => h.add h') isCompactOperator_zero
      fun i _ => ((hV i).isCompactOperator x).smul (s i)
  exact h.smul c

theorem compactResolvent_perturbed (hρ : ContDiff ℝ ∞ ρ)
    (hV : ∀ i, IsPerturbationField j J U (V i)) (s : ι → ℝ) {z : ℝ × D}
    (hΦ : DifferentiableAt ℝ Φ z) (hA : SpectralFlow.CompactResolvent j (spaceDeriv Φ z)) :
    SpectralFlow.CompactResolvent j (spaceDeriv (perturbed Φ ρ V s) z) := by
  rw [(spaceDeriv_perturbed hρ hV s hΦ).1]
  refine hA.add (isCompactOperator_sum hV _ s z.2) fun a a' => ?_
  simp only [_root_.smul_apply, sum_apply, real_inner_smul_left, real_inner_smul_right, sum_inner,
    inner_sum, (hV _).symm]

/-- **The perturbed family is a phase family** on an open invariant subset on whose zeros the
phases act freely. -/
theorem IsPhaseFamily.perturb (h : IsPhaseFamily j J JD A U Φ W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hcr : ∀ z ∈ W, SpectralFlow.CompactResolvent j (spaceDeriv Φ z)) (hρ : ContDiff ℝ ∞ ρ)
    (hV : ∀ i, IsPerturbationField j J U (V i)) (s : ι → ℝ) {W' : Set (ℝ × D)} (hW'o : IsOpen W')
    (hsub : W' ⊆ W) (hW' : ∀ (g : G), ∀ z ∈ W', ((z.1, g • z.2) : ℝ × D) ∈ W')
    (hmov : ∀ z ∈ W', perturbed Φ ρ V s z = 0 → J (j z.2) ≠ 0) :
    IsPhaseFamily j J JD A U (perturbed Φ ρ V s) W' := by
  have hd : ∀ z ∈ W', DifferentiableAt ℝ Φ z := fun z hz =>
    ((hΦ.contDiffAt (h.isOpen.mem_nhds (hsub hz))).differentiableAt (by simp))
  refine
    { injective := h.injective, skew := h.skew, cube := h.cube, lift := h.lift
      hasFDerivAt_smul := h.hasFDerivAt_smul, incl_smul := h.incl_smul, skew_smul := h.skew_smul
      phase := h.phase, isOpen := hW'o, smul_mem := hW'
      contDiff := ?_, equivariant := ?_, orthogonal := ?_, symm := ?_, fredholm := ?_
      moved := hmov }
  · refine ContDiffOn.of_le ?_ (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    exact (contDiffOn_perturbed hΦ hρ hV).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun z hz => ⟨hsub hz, trivial⟩
  · intro g z hz
    simp only [perturbed, h.equivariant g z (hsub hz), (hV _).equivariant,
      map_add, map_smul, map_sum]
  · intro z hz
    simp only [perturbed, inner_add_left, h.orthogonal z (hsub hz),
      real_inner_smul_left, sum_inner, (hV _).orthogonal, mul_zero, Finset.sum_const_zero, add_zero]
  · exact fun z hz => (compactResolvent_perturbed hρ hV s (hd z hz) (hcr z (hsub hz))).symm
  · exact fun z hz _ l hl => bordered_bijective_of_injective
      (compactResolvent_perturbed hρ hV s (hd z hz) (hcr z (hsub hz))) hl

end SymmetricFamilyCount
