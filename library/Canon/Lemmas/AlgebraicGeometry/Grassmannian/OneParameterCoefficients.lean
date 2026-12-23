import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ChartTransitionFields
import Canon.Lemmas.LaurentPolynomial.LogDeRham

/-!
# Charts moved along a one-parameter group

If a map `γ : K' → K[T,T⁻¹]` makes the matrices `C` diagonal with exponents `w`, the ring of the
locus where `C` keeps the charts maps to Laurent polynomials over the charts. The coefficients
expand a function over those of the projection; a derivation of `K'` going to `T d/dT` multiplies
the coefficient of `T^i` by `i`.

## Main results

* `Grassmannian.exists_oneParameterCoefficients`: the coefficients.
-/

universe u

noncomputable section

open MvPolynomial

namespace LaurentPolynomial

variable {R : Type u} [CommRing R]

/-- The Leibniz rule of `T d/dT`. -/
theorem logDeriv_mul (f g : LaurentPolynomial R) :
    logDeriv R (f * g) = f * logDeriv R g + g * logDeriv R f := by
  simp only [logDeriv, LinearMap.comp_apply, LinearMap.mulLeft_apply, derivative_mul]
  ring

/-- The coefficients of `T d/dT`. -/
theorem coeff_logDeriv (f : LaurentPolynomial R) (i : ℤ) :
    (logDeriv R f).coeff i = (i : R) * f.coeff i := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single n r =>
    rw [logDeriv_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h <;> simp [h]

end LaurentPolynomial

namespace Grassmannian

open LaurentPolynomial (T logDeriv)

variable {α : Type} [Fintype α] {ι : α → Type u} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  {d : α → ℕ} {J : ∀ a, Fin (d a) → ι a} {K : Type u} [CommRing K] {K' : Type u} [CommRing K']
  [Algebra K K'] (C : ∀ a, Matrix (ι a) (ι a) K') (δ : Derivation K K' K')

/-- **The coefficients along a one-parameter group.** -/
theorem exists_oneParameterCoefficients (hJ : ∀ a, Function.Injective (J a))
    (γ : K' →ₐ[K] LaurentPolynomial K) (hγ : ∀ c, γ (δ c) = logDeriv K (γ c))
    {w : ∀ a, ι a → ℤ} (hT : ∀ a, (C a).map γ = Matrix.diagonal fun s => T (w a s)) :
    ∃ (ε : K' →ₐ[K] K) (hε : ∀ a, (C a).map ε = 1)
      (θ : SourceRing J C →+ ℤ →₀ MvPolynomial (ProductVariables J) K),
      (∀ r z i, θ (projectionHom J K C r * z) i = r * θ z i) ∧
      (∀ z, ((θ z).sum fun _ r => r) = sourceSection C hJ ε hε z) ∧
      ∀ z i, θ (sourceDerivation J C δ z) i =
        (i : MvPolynomial (ProductVariables J) K) * θ z i := by
  classical
  let R := MvPolynomial (ProductVariables J) K
  let γ' : K' →ₐ[K] LaurentPolynomial R :=
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K R)).comp γ
  let χ : R →ₐ[K] LaurentPolynomial R := IsScalarTower.toAlgHom K R _
  have hCγ : ∀ a, (C a).map γ' = Matrix.diagonal fun s => T (w a s) := fun a => by
    rw [AlgHom.coe_comp, ← Matrix.map_map, hT, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext s
    exact (AddMonoidAlgebra.mapAlgHom_single _ _ _).trans
      (congrArg (AddMonoidAlgebra.single _) (map_one _))
  have hu : ∀ a, IsUnit (((productNormal J K a).map χ * (C a).map γ').submatrix id (J a)).det :=
    fun a => by
      have hsub : ∀ (A : Matrix (Fin (d a)) (ι a) (LaurentPolynomial R))
          (x : ι a → LaurentPolynomial R), (A * Matrix.diagonal x).submatrix id (J a) =
            A.submatrix id (J a) * Matrix.diagonal (x ∘ J a) :=
        fun A x => Matrix.ext fun i b => by simp [Matrix.mul_diagonal]
      rw [hCγ, hsub, Matrix.submatrix_map, productNormal_submatrix hJ,
        Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.det_diagonal]
      exact IsUnit.prod_univ_iff.2 fun b => LaurentPolynomial.isUnit_T _
  let L := sourceLift C hJ γ' χ hu
  let ev : LaurentPolynomial R →ₐ[R] R := AddMonoidAlgebra.lift R R ℤ 1
  let ev₀ : LaurentPolynomial K →ₐ[K] K := AddMonoidAlgebra.lift K K ℤ 1
  have hev : ∀ i r, ev (AddMonoidAlgebra.single i r) = r := fun i r => by
    simp [ev, AddMonoidAlgebra.lift_single, -LaurentPolynomial.single_eq_C_mul_T]
  have hev₀ : ∀ i r, ev₀ (AddMonoidAlgebra.single i r) = r := fun i r => by
    simp [ev₀, AddMonoidAlgebra.lift_single, -LaurentPolynomial.single_eq_C_mul_T]
  have hε : ∀ a, (C a).map (ev₀.comp γ) = 1 := fun a => by
    rw [AlgHom.coe_comp, ← Matrix.map_map, hT, Matrix.diagonal_map (map_zero _)]
    simp only [LaurentPolynomial.T, hev₀]
    exact Matrix.diagonal_one
  have hσ : ∀ z, ev (L z) = sourceSection C hJ (ev₀.comp γ) hε z := by
    refine DFunLike.congr_fun (sourceHom_ext C (f := (ev.restrictScalars K).comp L)
      (f' := sourceSection C hJ (ev₀.comp γ) hε) (fun c => ?_) ?_)
    · change ev (L (algebraMap K' _ c)) = sourceSection C hJ (ev₀.comp γ) hε (algebraMap K' _ c)
      rw [sourceLift_algebraMap, sourceSection, sourceLift_algebraMap]
      change ((ev.restrictScalars K).comp (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K R)))
        (γ c) = ((Algebra.ofId K R).comp ev₀) (γ c)
      generalize γ c = f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero]
      | add f g hf hg => rw [map_add, map_add, hf, hg]
      | single i r =>
        rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AddMonoidAlgebra.mapAlgHom_single,
          hev, AlgHom.comp_apply, hev₀]
    · rw [AlgHom.comp_assoc, sourceLift_comp_projectionHom, sourceSection_comp_projectionHom]
      exact AlgHom.ext fun r => hev 0 r
  let D : Derivation K (LaurentPolynomial R) (LaurentPolynomial R) :=
    Derivation.mk' ((logDeriv R).restrictScalars K) fun f g => LaurentPolynomial.logDeriv_mul f g
  refine ⟨ev₀.comp γ, hε, AddMonoidHom.mk' (fun z => (L z).coeff) fun a b => by simp,
    fun r z i => ?_, fun z => ?_, fun z i => ?_⟩
  · change (L (projectionHom J K C r * z)).coeff i = r * (L z).coeff i
    rw [map_mul, show L (projectionHom J K C r) = AddMonoidAlgebra.single 0 r from
      DFunLike.congr_fun (sourceLift_comp_projectionHom C hJ γ' χ hu) r,
      AddMonoidAlgebra.coeff_single_zero_mul]
  · change (L z).coeff.sum (fun _ r => r) = _
    rw [← hσ]
    generalize L z = x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index (fun _ _ => rfl) fun _ _ _ _ => rfl,
        hx, hy, map_add]
    | single i r => rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl, hev]
  · change (L (sourceDerivation J C δ z)).coeff i = _ * (L z).coeff i
    rw [← sourceLift_sourceDerivation C δ hJ γ' χ hu D (fun c => ?_) (fun p => ?_) z]
    · exact LaurentPolynomial.coeff_logDeriv _ i
    · change logDeriv R (γ' c) = γ' (δ c)
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hγ]
      generalize γ c = f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [map_add, hf, hg]
      | single i r =>
        rw [AddMonoidAlgebra.mapAlgHom_single, LaurentPolynomial.logDeriv_single,
          LaurentPolynomial.logDeriv_single, AddMonoidAlgebra.mapAlgHom_single, map_mul,
          map_intCast]
    · change logDeriv R (AddMonoidAlgebra.single 0 (MvPolynomial.X p)) = 0
      simp [-LaurentPolynomial.single_eq_C_mul_T]

end Grassmannian
