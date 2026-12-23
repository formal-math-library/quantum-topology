/-
Charts moved along an additive one-parameter group.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ChartTransitionFields
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Basis

/-!
# Charts moved along an additive one-parameter group

If a map `γ : K' → K[T]` starts at a point where the matrices `C` are the identity and keeps the
charts, the ring of the locus where `C` keeps the charts maps to polynomials in `T` over the
charts. Its constant term is the section, and a derivation of `K'` going to `d/dT` takes the
coefficient of `T^(i + 1)` times `i + 1` to that of `T^i`.

## Main results

* `Grassmannian.exists_polynomialLift`: the lift to polynomials in `T`.
* `Grassmannian.exists_polynomialCoefficients`: the coefficients.
-/

universe u

noncomputable section

namespace Grassmannian

variable {α : Type} [Fintype α] {ι : α → Type u} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  {d : α → ℕ} {J : ∀ a, Fin (d a) → ι a} {K : Type u} [CommRing K] {K' : Type u} [CommRing K']
  [Algebra K K'] (C : ∀ a, Matrix (ι a) (ι a) K') (δ : Derivation K K' K')

open Polynomial

/-- **The lift along an additive group that keeps the charts.** The ring of the locus where `C`
keeps the charts maps to polynomials over the charts, the charts to constants, the constant term
being the section and `δ` becoming `d/dT`. -/
theorem exists_polynomialLift (hJ : ∀ a, Function.Injective (J a)) (γ : K' →ₐ[K] K[X])
    (hγ : ∀ c, derivative (γ c) = γ (δ c))
    (h₀ : ∀ a, (C a).map ((aeval (0 : K)).comp γ) = 1)
    (htri : ∀ a, ∀ i ∉ Set.range (J a), ∀ b, γ (C a i (J a b)) = 0)
    (hinv : ∀ a, IsUnit (((C a).map γ).submatrix (J a) (J a)).det) :
    ∃ L : SourceRing J C →+* (MvPolynomial (ProductVariables J) K)[X],
      (∀ r, L (projectionHom J K C r) = Polynomial.C r) ∧
      (∀ z, (L z).coeff 0 = sourceSection C hJ _ h₀ z) ∧
      ∀ z, L (sourceDerivation J C δ z) = derivative (L z) := by
  classical
  let R := MvPolynomial (ProductVariables J) K
  let γ' : K' →ₐ[K] R[X] := (Polynomial.mapAlgHom (Algebra.ofId K R)).comp γ
  let χ : R →ₐ[K] R[X] := IsScalarTower.toAlgHom K R _
  have hu : ∀ a, IsUnit (((productNormal J K a).map χ * (C a).map γ').submatrix id (J a)).det :=
    fun a => by
      have hCγ : (C a).map γ' = ((C a).map γ).map (Polynomial.mapRingHom (algebraMap K R)) := by
        rw [Matrix.map_map]; rfl
      rw [submatrix_mul_of_triangular (hJ a)
        (by rw [Matrix.submatrix_map, productNormal_submatrix hJ,
          Matrix.map_one _ (map_zero _) (map_one _)])
        (fun i hi b => by
          change γ' (C a i (J a b)) = 0
          rw [AlgHom.comp_apply, htri a i hi b, map_zero]),
        hCγ, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (hinv a).map _
  let L := sourceLift C hJ γ' χ hu
  let ev : R[X] →ₐ[R] R := aeval 0
  let D : Derivation K R[X] R[X] :=
    Derivation.mk' ((derivative (R := R)).restrictScalars K) fun f g => by
      simp [derivative_mul]; ring
  have hσ : ∀ z, ev (L z) = sourceSection C hJ _ h₀ z := by
    refine DFunLike.congr_fun (sourceHom_ext C (f := (ev.restrictScalars K).comp L)
      (f' := sourceSection C hJ _ h₀) (fun c => ?_) ?_)
    · change ev (L (algebraMap K' _ c)) = sourceSection C hJ _ h₀ (algebraMap K' _ c)
      rw [sourceLift_algebraMap, sourceSection, sourceLift_algebraMap]
      simp [ev, γ', aeval_def, Algebra.ofId_apply, coeff_zero_eq_eval_zero]
      rfl
    · rw [AlgHom.comp_assoc, sourceLift_comp_projectionHom, sourceSection_comp_projectionHom]
      exact AlgHom.ext fun r => (aeval_C _ r).trans rfl
  refine ⟨(L : _ →+* _), fun r => ?_, fun z => ?_, fun z => ?_⟩
  · exact DFunLike.congr_fun (sourceLift_comp_projectionHom C hJ γ' χ hu) r
  · change (L z).coeff 0 = _
    rw [← hσ, coeff_zero_eq_aeval_zero]
  · change L (sourceDerivation J C δ z) = _
    rw [← sourceLift_sourceDerivation C δ hJ γ' χ hu D (fun c => ?_) (fun p => ?_) z]
    · rfl
    · change derivative (γ' c) = γ' (δ c)
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hγ]
      exact derivative_map _ _
    · exact derivative_C

/-- **The coefficients along an additive group that keeps the charts.** -/
theorem exists_polynomialCoefficients (hJ : ∀ a, Function.Injective (J a)) (γ : K' →ₐ[K] K[X])
    (hγ : ∀ c, derivative (γ c) = γ (δ c))
    (h₀ : ∀ a, (C a).map ((aeval (0 : K)).comp γ) = 1)
    (htri : ∀ a, ∀ i ∉ Set.range (J a), ∀ b, γ (C a i (J a b)) = 0)
    (hinv : ∀ a, IsUnit (((C a).map γ).submatrix (J a) (J a)).det) :
    ∃ θ : SourceRing J C →+ ℕ →₀ MvPolynomial (ProductVariables J) K,
      (∀ r z i, θ (projectionHom J K C r * z) i = r * θ z i) ∧
      (∀ z, θ z 0 = sourceSection C hJ _ h₀ z) ∧
      ∀ z i, θ (sourceDerivation J C δ z) i =
        ((i : MvPolynomial (ProductVariables J) K) + 1) * θ z (i + 1) := by
  obtain ⟨L, hL, hL₀, hLδ⟩ := exists_polynomialLift C δ hJ γ hγ h₀ htri hinv
  refine ⟨AddMonoidHom.mk' (fun z => (Polynomial.basisMonomials _).repr (L z))
    fun a b => by simp, fun r z i => ?_, hL₀, fun z i => ?_⟩
  · change (L (projectionHom J K C r * z)).coeff i = r * (L z).coeff i
    rw [map_mul, hL, coeff_C_mul]
  · change (L (sourceDerivation J C δ z)).coeff i = _ * (L z).coeff (i + 1)
    rw [hLδ]
    exact (coeff_derivative _ i).trans (mul_comm _ _)

end Grassmannian

end
