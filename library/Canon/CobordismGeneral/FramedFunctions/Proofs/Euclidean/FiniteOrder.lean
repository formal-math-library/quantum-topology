import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LieDeriv
import Canon.Lemmas.CobordismGeneral.FramedFunctions.FiniteOrder
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Finite order along a vector over all parameters

A family of functions on a space, on an open set and over all parameters of a simplex, the boundary
included, gets finite order along a vector on a compact set by adding a polynomial in a coordinate
of the vector, with coefficients depending continuously on the parameter and as small as wished:
the simplex is first shrunk into its interior, so that no condition over the boundary is left.

## Main results

* `CobordismGeneral.FramedFunctions.lieIter_eq_iteratedFDeriv`: derivatives along a constant field.
* `CobordismGeneral.FramedFunctions.exists_finiteOrder_closed`, `exists_finiteOrder_lieIter`:
  finite order on a compact set.
-/

open Set Filter Module Canon.Bordism
open CobordismLow.DimensionTwo (lieIter)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives along a constant field are the iterated derivatives on its vector. -/
theorem lieIter_eq_iteratedFDeriv {P : Type} [TopologicalSpace P] {f : E × P → ℝ}
    {U : Set (E × P)} (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) (v : E) (i : ℕ) {q : E × P}
    (hq : q ∈ U) :
    lieIter (fun _ ↦ v) f i q = iteratedFDeriv ℝ i (fun e ↦ f (e, q.2)) q.1 fun _ ↦ v := by
  have hline : Continuous fun u : ℝ ↦ (q.1 + u • v, q.2) := by fun_prop
  have hI : IsOpen ((fun u : ℝ ↦ (q.1 + u • v, q.2)) ⁻¹' U) := hU.preimage hline
  have h₁ := CobordismLow.DimensionTwo.iteratedDeriv_comp_eq_lieIter hf
    (HigherBord.isSmoothAlongFibres_const v) hU (V := fun _ ↦ v) (p := q.2)
    (γ := fun u : ℝ ↦ q.1 + u • v) hI
    (fun u hu ↦ hu) (fun u _ ↦ by simpa using ((hasDerivAt_id u).smul_const v).const_add q.1)
    0 i (show (0 : ℝ) ∈ _ by simpa using hq)
  have h₂ := iteratedDeriv_line v (g := fun e ↦ f (e, q.2))
    (hU.preimage (Continuous.prodMk_left q.2)) (fun y hy ↦ hf.1 (y, q.2) hy) i (x := q.1) (s := 0)
    (show q.1 + (0 : ℝ) • v ∈ _ by simpa using hq)
  simp only [zero_smul, add_zero, zero_add, lieIter] at h₁ h₂
  exact h₁.symm.trans h₂

/-- A polynomial in a coordinate with given coefficients. -/
def coordPolynomial {r : ℕ} (φ : E →L[ℝ] ℝ) (w : E × (Fin (r + 1) → ℝ)) : ℝ :=
  ∑ j, w.2 j * φ w.1 ^ (j : ℕ)

/-- Polynomials in a coordinate are smooth in the point and the coefficients. -/
theorem contDiff_coordPolynomial {r : ℕ} (φ : E →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (coordPolynomial (r := r) φ) :=
  ContDiff.sum fun j _ ↦ ((contDiff_apply ℝ ℝ j).comp contDiff_snd).mul
    ((φ.contDiff.comp contDiff_fst).pow _)

/-- A family with a polynomial in a coordinate added is smooth along fibres. -/
theorem isSmoothAlongFibres_add_coordPolynomial {P : Type} [TopologicalSpace P]
    {f : E × P → ℝ} {U : Set (E × P)} (hf : IsSmoothAlongFibres f U) {r : ℕ} (φ : E →L[ℝ] ℝ)
    {c : P → Fin (r + 1) → ℝ} (hc : Continuous c) :
    IsSmoothAlongFibres (fun q ↦ f q + coordPolynomial φ (q.1, c q.2)) U :=
  hf.add ((IsSmoothAlongFibres.of_contDiff_param (contDiff_coordPolynomial φ) hc univ).mono
    (subset_univ U))

variable {l : ℕ}

/-- **Finite order over the whole simplex.** A family smooth along the space gets, by adding a
polynomial in a coordinate of the vector with small coefficients, some derivative along the vector
different from zero at each point of a compact set, parameters on the boundary included: the
halved simplex lies in the interior and is a retract of the simplex. -/
theorem exists_finiteOrder_closed [FiniteDimensional ℝ E] {r : ℕ}
    {F : E × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    {U : Set (E × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U) (hF : IsSmoothAlongFibres F U)
    {C : Set (E × stdSimplex ℝ (Fin (l + 1)))} (hC : IsCompact C) (hCU : C ⊆ U) {v : E}
    {φ : E →L[ℝ] ℝ} (hφ : φ v = 1) (hr : finrank ℝ E + l < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : C(stdSimplex ℝ (Fin (l + 1)), Fin (r + 1) → ℝ), (∀ s, ‖c s‖ < ε) ∧
      ∀ q ∈ C, ∃ i ≤ r, iteratedFDeriv ℝ i
        (fun e ↦ F (e, q.2) + ∑ j, c q.2 j * φ e ^ (j : ℕ)) q.1 (fun _ ↦ v) ≠ 0 := by
  obtain ⟨π, hπ⟩ := CobordismLow.exists_retraction_stdSimplex l
  let T := stdSimplex ℝ (Fin (l + 1))
  let b : T := stdSimplex.barycenter
  let σ : C(T, T) := ⟨fun s ↦ ⟨(2 : ℝ)⁻¹ • s.1 + (2 : ℝ)⁻¹ • b.1,
    convex_stdSimplex ℝ _ s.2 b.2 (by norm_num) (by norm_num) (by norm_num)⟩, by fun_prop⟩
  let τ : C(T, T) := ⟨fun s ↦ π ((2 : ℝ) • s.1 - b.1), by fun_prop⟩
  have hτ : ∀ s, τ (σ s) = s := fun s ↦ (congrArg π (by
    change (2 : ℝ) • ((2 : ℝ)⁻¹ • s.1 + (2 : ℝ)⁻¹ • b.1) - b.1 = s.1
    module)).trans (hπ s)
  have hσ : ∀ s j, (σ s).1 j ≠ 0 := fun s j ↦ ne_of_gt <|
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (s.2.1 j))
      (mul_pos (by norm_num) (show 0 < b.1 j by simp [b]; positivity))
  have hF' := hF.pullback τ.continuous
  obtain ⟨c, -, hc, hcC⟩ := exists_finiteOrder (f := fun q : E × T ↦ F (q.1, τ q.2))
    (v := v) (φ := φ) (hU.preimage (continuous_fst.prodMk (τ.continuous.comp continuous_snd)))
    hF'.1 hF'.2 (hC.image (continuous_fst.prodMk (σ.continuous.comp continuous_snd))) (by
      rintro _ ⟨q, hq, rfl⟩
      change (q.1, τ (σ q.2)) ∈ U
      rw [hτ]
      exact hCU hq) hφ hr hε (by
      rintro _ ⟨q, -, rfl⟩ ⟨j, hj⟩
      exact absurd hj (hσ q.2 j))
  refine ⟨c.comp σ, fun s ↦ hc _, fun q hq ↦ ?_⟩
  obtain ⟨i, hi, hne⟩ := hcC (q.1, σ q.2) ⟨q, hq, rfl⟩
  simp only [hτ] at hne
  exact ⟨i, hi, hne⟩

/-- **Finite order along a constant field.** The same, read by the derivatives along the field of
the vector. -/
theorem exists_finiteOrder_lieIter [FiniteDimensional ℝ E]
    {f : E × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    {U : Set (E × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    {C : Set (E × stdSimplex ℝ (Fin (l + 1)))} (hC : IsCompact C) (hCU : C ⊆ U) {v : E}
    {φ : E →L[ℝ] ℝ} (hφ : φ v = 1) {r : ℕ} (hr : finrank ℝ E + l < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : C(stdSimplex ℝ (Fin (l + 1)), Fin (r + 1) → ℝ), (∀ s, ‖c s‖ < ε) ∧
      ∀ q ∈ C, ∃ i,
        lieIter (fun _ ↦ v) (fun q ↦ f q + coordPolynomial φ (q.1, c q.2)) i q ≠ 0 := by
  obtain ⟨c, hc, hgood⟩ := exists_finiteOrder_closed hU hf hC hCU hφ hr hε
  refine ⟨c, hc, fun q hq ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := hgood q hq
  refine ⟨i, ?_⟩
  rw [lieIter_eq_iteratedFDeriv hU (isSmoothAlongFibres_add_coordPolynomial hf φ c.continuous) v i
    (hCU hq)]
  exact hi

end CobordismGeneral.FramedFunctions
