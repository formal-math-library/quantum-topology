import Canon.AlgebraicGeometry.WeilConjectures.Zeta
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

universe u

open CategoryTheory Limits Polynomial

noncomputable section

namespace LinearMap

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- `det(1 - φT)` may be computed in any basis. -/
private theorem charpolyRev_eq_toMatrix_charpolyRev {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K M) (f : Module.End K M) :
    f.charpolyRev = (toMatrix b b f).charpolyRev := by
  rw [charpolyRev, ← Matrix.reverse_charpoly, charpoly_toMatrix]

/-- On `Kⁿ`, `det(1 - φT)` of the map `x ↦ A x` is Mathlib's `Matrix.charpolyRev A`. -/
theorem charpolyRev_toLin' {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (Matrix.toLin' A).charpolyRev = A.charpolyRev := by
  rw [charpolyRev_eq_toMatrix_charpolyRev (Pi.basisFun K (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

/-- For the scalar `c`, `det(1 - cT) = (1 - cT)^{dim M}`. -/
theorem charpolyRev_smul_id (c : K) :
    (c • LinearMap.id : Module.End K M).charpolyRev =
      (1 - C c * X) ^ Module.finrank K M := by
  rw [charpolyRev_eq_toMatrix_charpolyRev (Module.Free.chooseBasis K M), map_smul, toMatrix_id,
    Matrix.charpolyRev, Module.finrank_eq_card_chooseBasisIndex]
  have h : (1 : Matrix (Module.Free.ChooseBasisIndex K M) (Module.Free.ChooseBasisIndex K M) K[X])
      - (X : K[X]) • (c • (1 : Matrix _ _ K)).map C = Matrix.diagonal fun _ => 1 - C c * X := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, mul_one, Matrix.diagonal_apply_eq]
      ring_nf
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne h, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, mul_zero, map_zero, sub_self, coeff_zero, ne_eq, h, not_false_eq_true,
        Matrix.diagonal_apply_ne]
  rw [h, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]

/-- On the zero space, `det(1 - φT) = 1`. -/
theorem charpolyRev_of_finrank_eq_zero (h : Module.finrank K M = 0) (f : Module.End K M) :
    f.charpolyRev = 1 := by
  have : IsEmpty (Module.Free.ChooseBasisIndex K M) := by
    rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_chooseBasisIndex]
    exact h
  rw [charpolyRev_eq_toMatrix_charpolyRev (Module.Free.chooseBasis K M), Matrix.charpolyRev,
    Matrix.det_isEmpty]

end LinearMap

namespace PowerSeries

variable {K : Type*} [Field K]

/-- The `T`-coefficient of a product of series with constant term `1`. -/
private theorem coeff_one_mul_of_constantCoeff {f g : PowerSeries K}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    coeff 1 (f * g) = coeff 1 f + coeff 1 g := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]
  simp only [coeff_zero_eq_constantCoeff_apply, hf, hg, one_mul, mul_one, add_comm]

/-- The `T`-coefficient of the inverse of a series with constant term `1`. -/
private theorem coeff_one_inv_of_constantCoeff {f : PowerSeries K} (hf : constantCoeff f = 1) :
    coeff 1 f⁻¹ = -coeff 1 f := by
  have h1 : constantCoeff f⁻¹ = 1 := by rw [constantCoeff_inv, hf, inv_one]
  have h := coeff_one_mul_of_constantCoeff hf h1
  rw [PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero), coeff_one] at h
  simp only [one_ne_zero, if_false] at h
  linear_combination -h

end PowerSeries

namespace Module.End

variable (K : Type) [Field K]

/-- The dimensions of `Hⁱ` of a point. -/
def pointDim : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

/-- The dimensions of `Hⁱ` of a curve of genus one. -/
def curveDim : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ + 3 => 0

/-- The Frobenius of a curve of genus one over `𝔽_q`: `1` on `H⁰`, `M` on `H¹`, `q` on
`H²`. -/
def curveEnd (q : K) (M : Matrix (Fin 2) (Fin 2) K) :
    (i : ℕ) → Module.End K (Fin (curveDim i) → K)
  | 0 => (1 : K) • LinearMap.id
  | 1 => Matrix.toLin' M
  | 2 => q • LinearMap.id
  | _ + 3 => 0

/-- The zeta function of a point (`H⁰ = K`, Frobenius `1`) is `1/(1 - T)`: every coefficient is
`1`, the number of points of `Spec 𝔽_q` over each `𝔽_{qⁿ}`. -/
theorem coeff_lefschetzZeta_point (n : ℕ) :
    PowerSeries.coeff n (lefschetzZeta (K := K) (H := fun i => Fin (pointDim i) → K)
      fun _ => (1 : K) • LinearMap.id) = 1 := by
  have hP (i : ℕ) : ((1 : K) • LinearMap.id : Module.End K (Fin (pointDim i) → K)).charpolyRev
      = (1 - X) ^ pointDim i := by
    rw [LinearMap.charpolyRev_smul_id, Module.finrank_fin_fun, map_one, one_mul]
  have hsupp : Function.mulSupport (fun i => if Even i then
      (((1 - X) ^ pointDim i : K[X]) : PowerSeries K)⁻¹ else (((1 - X) ^ pointDim i : K[X]) :
        PowerSeries K)) ⊆ ↑(Finset.range 1) := by
    intro i hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact hi (by simp only [pointDim, pow_zero, Polynomial.coe_one, inv_one, ite_self])
  have he0 : Even 0 := ⟨0, rfl⟩
  rw [lefschetzZeta]
  simp only [hP]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_range_one]
  simp only [he0, ↓reduceIte, pointDim, pow_one, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X]
  rw [(PowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 (PowerSeries.mk_one_mul_one_sub_eq_one K),
    PowerSeries.coeff_mk, Pi.one_apply]

/-- For a curve of genus one over `𝔽_q` (Frobenius `1` on `H⁰`, `M` on `H¹`, `q` on `H²`), the
`T`-coefficient of `ζ(T) = det(1 - MT) / ((1 - T)(1 - qT))` is `#E(𝔽_q) = 1 + q - tr M`. -/
theorem coeff_one_lefschetzZeta_curve (q : K) (M : Matrix (Fin 2) (Fin 2) K) :
    PowerSeries.coeff 1 (lefschetzZeta (curveEnd K q M)) = 1 + q - M.trace := by
  have hsupp : Function.mulSupport (fun i => if Even i then
      ((curveEnd K q M i).charpolyRev : PowerSeries K)⁻¹ else
        ((curveEnd K q M i).charpolyRev : PowerSeries K)) ⊆ ↑(Finset.range 3) := by
    intro i hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
    have h1 : (curveEnd K q M (m + 3)).charpolyRev = 1 :=
      LinearMap.charpolyRev_of_finrank_eq_zero (Module.finrank_fin_fun K) _
    exact hi (by simp only [h1, Polynomial.coe_one, inv_one, ite_self])
  have h0 : (curveEnd K q M 0).charpolyRev = 1 - X := by
    rw [curveEnd, LinearMap.charpolyRev_smul_id, Module.finrank_fin_fun, map_one, one_mul,
      curveDim, pow_one]
  have h2 : (curveEnd K q M 2).charpolyRev = 1 - C q * X := by
    rw [curveEnd, LinearMap.charpolyRev_smul_id, Module.finrank_fin_fun, curveDim, pow_one]
  have h1 : (curveEnd K q M 1).charpolyRev = M.charpolyRev := LinearMap.charpolyRev_toLin' M
  have hc (p : K[X]) (hp : p.coeff 0 = 1) : PowerSeries.constantCoeff (p : PowerSeries K) = 1 := by
    rw [Polynomial.constantCoeff_coe, hp]
  have hci (p : K[X]) (hp : p.coeff 0 = 1) :
      PowerSeries.constantCoeff (p : PowerSeries K)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, hc p hp, inv_one]
  have hM : M.charpolyRev.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  have hA : (1 - X : K[X]).coeff 0 = 1 := by
    simp only [coeff_sub, coeff_one_zero, coeff_X_zero, sub_zero]
  have hB : (1 - C q * X : K[X]).coeff 0 = 1 := by
    simp only [coeff_sub, coeff_one_zero, mul_coeff_zero, coeff_C_zero, coeff_X_zero, mul_zero,
      sub_zero]
  have he0 : Even 0 := ⟨0, rfl⟩
  have he2 : Even 2 := ⟨1, rfl⟩
  have ho1 : ¬Even 1 := by decide
  rw [lefschetzZeta, finprod_eq_prod_of_mulSupport_subset _ hsupp]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, he0, he2, ho1,
    ↓reduceIte, h0, h1, h2]
  rw [PowerSeries.coeff_one_mul_of_constantCoeff
      (by rw [map_mul, hci _ hA, hc _ hM, one_mul]) (hci _ hB),
    PowerSeries.coeff_one_mul_of_constantCoeff (hci _ hA) (hc _ hM),
    PowerSeries.coeff_one_inv_of_constantCoeff (hc _ hA),
    PowerSeries.coeff_one_inv_of_constantCoeff (hc _ hB), Polynomial.coeff_coe,
    Polynomial.coeff_coe, Polynomial.coeff_coe, Matrix.coeff_charpolyRev_eq_neg_trace]
  simp only [coeff_sub, Polynomial.coeff_one, coeff_X_one, coeff_C_mul_X, ↓reduceIte,
    if_neg Nat.one_ne_zero]
  ring

end Module.End

namespace AlgebraicGeometry.Scheme

variable (Y : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

/-- The identity system induces the identity on `Hⁱ(Y, ℚ_ℓ)`. -/
theorem etaleCohomologyEllAdicRatMap_id :
    Y.etaleCohomologyEllAdicRatMap ℓ i (𝟙 _) = LinearMap.id := by
  have h : limMap (𝟙 (Y.etaleCohomologyZModPowModule ℓ i)) = 𝟙 _ := by
    apply limit.hom_ext
    intro j
    simp only [limMap_π, NatTrans.id_app, Category.comp_id, Category.id_comp]
  rw [etaleCohomologyEllAdicRatMap, h, ModuleCat.hom_id, LinearMap.baseChange_id]
  rfl

/-- The zero system induces the zero map on `Hⁱ(Y, ℚ_ℓ)`. -/
theorem etaleCohomologyEllAdicRatMap_zero :
    Y.etaleCohomologyEllAdicRatMap ℓ i 0 = 0 := by
  have h : limMap (0 : Y.etaleCohomologyZModPowModule ℓ i ⟶
      Y.etaleCohomologyZModPowModule ℓ i) = 0 := by
    apply limit.hom_ext
    intro j
    simp only [limMap_π, zero_app, Limits.comp_zero, Limits.zero_comp]
  rw [etaleCohomologyEllAdicRatMap, h, ModuleCat.hom_zero, LinearMap.baseChange_zero]
  rfl

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) {ℓ}
  [∀ i, FiniteDimensional ℚ_[ℓ] ((geometricBaseChange f).etaleCohomologyEllAdicRat ℓ i)]

/-- If the system acts by the identity, `Pᵢ(X, T) = (1 - T)^{bᵢ(X̄)}`, `bᵢ` the `i`th ℓ-adic
Betti number of `X̄`. -/
theorem frobeniusCharpolyRev_id :
    frobeniusCharpolyRev f ℓ (fun _ => 𝟙 _) i =
      (1 - Polynomial.X) ^ (geometricBaseChange f).ellAdicBettiNumber ℓ i := by
  have h := LinearMap.charpolyRev_smul_id
    (M := (geometricBaseChange f).etaleCohomologyEllAdicRat ℓ i) (1 : ℚ_[ℓ])
  rw [one_smul, map_one, one_mul] at h
  rw [frobeniusCharpolyRev, etaleCohomologyEllAdicRatMap_id, h]
  rfl

/-- If the system acts by zero, `Pᵢ(X, T) = 1`. -/
theorem frobeniusCharpolyRev_zero : frobeniusCharpolyRev f ℓ (fun _ => 0) i = 1 := by
  have h := LinearMap.charpolyRev_smul_id
    (M := (geometricBaseChange f).etaleCohomologyEllAdicRat ℓ i) (0 : ℚ_[ℓ])
  rw [zero_smul, map_zero, zero_mul, sub_zero, one_pow] at h
  rw [frobeniusCharpolyRev, etaleCohomologyEllAdicRatMap_zero, h]

/-- The `T`-coefficient of `Pᵢ(X, T) = det(1 - φᵢ T)` is `-tr φᵢ`. -/
theorem coeff_one_frobeniusCharpolyRev
    (α : ∀ i, (geometricBaseChange f).etaleCohomologyZModPowModule ℓ i ⟶
      (geometricBaseChange f).etaleCohomologyZModPowModule ℓ i) :
    (frobeniusCharpolyRev f ℓ α i).coeff 1 = -LinearMap.trace ℚ_[ℓ] _
      ((geometricBaseChange f).etaleCohomologyEllAdicRatMap ℓ i (α i)) := by
  rw [frobeniusCharpolyRev, LinearMap.charpolyRev_eq_toMatrix_charpolyRev
      (Module.Free.chooseBasis ℚ_[ℓ] _), Matrix.coeff_charpolyRev_eq_neg_trace,
    LinearMap.trace_eq_matrix_trace ℚ_[ℓ] (Module.Free.chooseBasis ℚ_[ℓ] _)]

/-- If the system acts by the identity, `ζ(X, T) = ∏ᵢ (1 - T)^{(-1)^{i+1} bᵢ(X̄)}`. -/
theorem weilZetaFunction_id :
    weilZetaFunction f ℓ (fun _ => 𝟙 _) = ∏ᶠ i, if Even i then
      (((1 - Polynomial.X) ^ (geometricBaseChange f).ellAdicBettiNumber ℓ i : ℚ_[ℓ][X]) :
        PowerSeries ℚ_[ℓ])⁻¹ else
      (((1 - Polynomial.X) ^ (geometricBaseChange f).ellAdicBettiNumber ℓ i : ℚ_[ℓ][X]) :
        PowerSeries ℚ_[ℓ]) := by
  rw [weilZetaFunction, Module.End.lefschetzZeta]
  refine finprod_congr fun i => ?_
  rw [show ((geometricBaseChange f).etaleCohomologyEllAdicRatMap ℓ i (𝟙 _)).charpolyRev =
    frobeniusCharpolyRev f ℓ (fun _ => 𝟙 _) i from rfl, frobeniusCharpolyRev_id]

/-- If the system acts by zero, `ζ(X, T) = 1`. -/
theorem weilZetaFunction_zero : weilZetaFunction f ℓ (fun _ => 0) = 1 := by
  rw [weilZetaFunction, Module.End.lefschetzZeta]
  have h (i : ℕ) :
      ((geometricBaseChange f).etaleCohomologyEllAdicRatMap ℓ i 0).charpolyRev = 1 :=
    frobeniusCharpolyRev_zero (f := f) (i := i)
  simp only [h, Polynomial.coe_one, inv_one, ite_self, finprod_one]

end AlgebraicGeometry.Scheme
