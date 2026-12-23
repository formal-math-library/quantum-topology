/-
The coordinate ring of the special linear group of rank two: a geometrically reduced domain of
finite type.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-!
# The coordinate ring of `SL₂`

* `AlgebraicGroup.SL2.CoordRing K`: the ring `K[x_ij] / (det - 1)`; its algebra maps are the
  matrices of determinant one (`AlgebraicGroup.SL2.points`).
* `AlgebraicGroup.SL2.toAway K`, `ofAway K`: this ring is a retract of the ring `K[x_ij][1/det]`
  of `GL₂`, through the comorphisms of the inclusion of `SL₂` in `GL₂` and of the retraction
  `g ↦ g · diag(det g⁻¹, 1)`; hence it is a domain and is geometrically reduced.
-/

universe u

open TensorProduct

noncomputable section

namespace AlgebraicGroup.SL2

variable (K : Type u) [Field K]

/-- The polynomial ring `K[x₀₀, x₀₁, x₁₀, x₁₁]` in the entries of a `2 × 2` matrix. -/
abbrev EntryPoly : Type u := MvPolynomial (Fin 2 × Fin 2) K

/-- The determinant `x₀₀ x₁₁ - x₀₁ x₁₀` of the generic matrix. -/
def detPoly : EntryPoly K :=
  Matrix.det (Matrix.of fun i j => (MvPolynomial.X (i, j) : EntryPoly K))

/-- The coordinate ring `K[x_ij] / (det - 1)` of `SL₂`. -/
abbrev CoordRing : Type u := EntryPoly K ⧸ Ideal.span {detPoly K - 1}

/-- An algebra map sends the determinant of the generic matrix to the determinant of the matrix
of its values at the coordinate functions. -/
theorem map_detPoly {Y : Type*} [CommRing Y] [Algebra K Y] (f : EntryPoly K →ₐ[K] Y) :
    f (detPoly K) = (Matrix.of fun i j => f (MvPolynomial.X (i, j))).det := by
  rw [detPoly, AlgHom.map_det]
  rfl

/-- The determinant of the generic matrix is `1` in the coordinate ring of `SL₂`. -/
theorem mk_detPoly :
    Ideal.Quotient.mk (Ideal.span {detPoly K - 1}) (detPoly K) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {detPoly K - 1})), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The evaluation of the functions on `SL₂` at a matrix of determinant one. -/
def evalHom {Y : Type u} [CommRing Y] [Algebra K Y] (g : Matrix.SpecialLinearGroup (Fin 2) Y) :
    CoordRing K →ₐ[K] Y :=
  Ideal.Quotient.liftₐ (Ideal.span {detPoly K - 1})
    (MvPolynomial.aeval fun ij : Fin 2 × Fin 2 => g ij.1 ij.2) (by
      intro a ha
      rw [← RingHom.mem_ker]
      refine (Ideal.span_singleton_le_iff_mem _).2 ?_ ha
      rw [RingHom.mem_ker, map_sub, map_one, map_detPoly, sub_eq_zero]
      refine Eq.trans (congrArg Matrix.det ?_) g.det_coe
      ext i j
      exact MvPolynomial.aeval_X _ _)

/-- The evaluation at `g` sends the coordinate function `x_ij` to the entry `g i j`. -/
theorem evalHom_mk_X {Y : Type u} [CommRing Y] [Algebra K Y]
    (g : Matrix.SpecialLinearGroup (Fin 2) Y) (i j : Fin 2) :
    evalHom K g (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))) = g i j :=
  MvPolynomial.aeval_X _ _

/-- The matrix of the values of an algebra map at the four coordinate functions. -/
def matrixOfHom {Y : Type u} [CommRing Y] [Algebra K Y] (f : CoordRing K →ₐ[K] Y) :
    Matrix.SpecialLinearGroup (Fin 2) Y :=
  ⟨Matrix.of fun i j => f (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))), by
    have h := map_detPoly K (f.comp (Ideal.Quotient.mkₐ K (Ideal.span {detPoly K - 1})))
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, mk_detPoly, map_one] at h
    exact h.symm⟩

/-- The entries of the matrix of an algebra map are its values at the coordinate functions. -/
theorem matrixOfHom_apply {Y : Type u} [CommRing Y] [Algebra K Y] (f : CoordRing K →ₐ[K] Y)
    (i j : Fin 2) :
    matrixOfHom K f i j = f (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))) :=
  rfl

/-- The algebra maps from the coordinate ring to `Y` are the `2 × 2` matrices over `Y` of
determinant one: a map goes to the image of the generic matrix. -/
def points (Y : Type u) [CommRing Y] [Algebra K Y] :
    (CoordRing K →ₐ[K] Y) ≃ Matrix.SpecialLinearGroup (Fin 2) Y where
  toFun := matrixOfHom K
  invFun := evalHom K
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro ij
    exact (evalHom_mk_X K (matrixOfHom K f) ij.1 ij.2).trans (matrixOfHom_apply K f ij.1 ij.2)
  right_inv g := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact (matrixOfHom_apply K (evalHom K g) i j).trans (evalHom_mk_X K g i j)

/-- The coordinate ring `K[x_ij][1/det]` of `GL₂`. -/
abbrev AwayRing : Type u := Localization.Away (detPoly K)

/-- The matrix `g · diag(det g⁻¹, 1)` of determinant one, for the generic invertible matrix
`g`, whose entries are the coordinate functions of `GL₂`. -/
def retractionMatrix : Matrix.SpecialLinearGroup (Fin 2) (AwayRing K) :=
  ⟨Matrix.of fun i j => algebraMap (EntryPoly K) (AwayRing K) (MvPolynomial.X (i, j)) *
      if j = 0 then IsLocalization.Away.invSelf (detPoly K) else 1, by
    have h := map_detPoly K (IsScalarTower.toAlgHom K (EntryPoly K) (AwayRing K))
    rw [Matrix.det_fin_two] at h
    simp only [IsScalarTower.coe_toAlgHom', Matrix.of_apply] at h
    have h1 := IsLocalization.Away.mul_invSelf (S := AwayRing K) (detPoly K)
    rw [h] at h1
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, if_true, one_ne_zero, if_false, mul_one]
    linear_combination h1⟩

/-- The comorphism of the retraction `g ↦ g · diag(det g⁻¹, 1)` of `GL₂` onto `SL₂`. -/
def toAway : CoordRing K →ₐ[K] AwayRing K :=
  evalHom K (retractionMatrix K)

/-- The restriction of functions from `GL₂` to `SL₂`. -/
def ofAway : AwayRing K →ₐ[K] CoordRing K :=
  IsLocalization.Away.liftAlgHom (detPoly K)
    (f := Ideal.Quotient.mkₐ K (Ideal.span {detPoly K - 1})) (by
      rw [Ideal.Quotient.mkₐ_eq_mk, mk_detPoly]
      exact isUnit_one)

/-- The restriction of a polynomial in the entries is its class modulo `det - 1`. -/
theorem ofAway_algebraMap (p : EntryPoly K) :
    ofAway K (algebraMap (EntryPoly K) (AwayRing K) p) = Ideal.Quotient.mk _ p :=
  IsLocalization.lift_eq _ _

/-- The inverse of the determinant restricts to `1` on `SL₂`. -/
theorem ofAway_invSelf : ofAway K (IsLocalization.Away.invSelf (detPoly K)) = 1 := by
  have h := congrArg (ofAway K) (IsLocalization.Away.mul_invSelf (S := AwayRing K) (detPoly K))
  rwa [map_mul, ofAway_algebraMap, mk_detPoly, one_mul, map_one] at h

/-- The retraction `g ↦ g · diag(det g⁻¹, 1)` of `GL₂` onto `SL₂` is the identity on `SL₂`. -/
theorem ofAway_comp_toAway : (ofAway K).comp (toAway K) = AlgHom.id K (CoordRing K) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  change ofAway K (evalHom K (retractionMatrix K) (Ideal.Quotient.mk _ (MvPolynomial.X (i, j)))) =
    Ideal.Quotient.mk _ (MvPolynomial.X (i, j))
  rw [evalHom_mk_X]
  change ofAway K (algebraMap (EntryPoly K) (AwayRing K) (MvPolynomial.X (i, j)) *
      if j = 0 then IsLocalization.Away.invSelf (detPoly K) else 1) = _
  rw [map_mul, ofAway_algebraMap]
  split_ifs
  · rw [ofAway_invSelf, mul_one]
  · rw [map_one, mul_one]

/-- The comorphism of the retraction of `GL₂` onto `SL₂` is injective. -/
theorem injective_toAway : Function.Injective (toAway K) :=
  Function.LeftInverse.injective (g := ofAway K) fun x =>
    congrArg (fun f : CoordRing K →ₐ[K] CoordRing K => f x) (ofAway_comp_toAway K)

/-- The determinant of the generic matrix is not the zero polynomial. -/
theorem detPoly_ne_zero : detPoly K ≠ 0 := fun h => by
  have h1 := congrArg (MvPolynomial.aeval (R := K) fun ij : Fin 2 × Fin 2 =>
    (1 : Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) h
  rw [map_detPoly, map_zero] at h1
  simp [Matrix.det_fin_two] at h1

/-- The ring `K[x_ij][1/det]` is a domain. -/
instance : IsDomain (AwayRing K) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (detPoly_ne_zero K))

/-- The coordinate ring of `SL₂` is a domain: a subring of the ring of `GL₂`. -/
instance : IsDomain (CoordRing K) :=
  (injective_toAway K).isDomain (toAway K).toRingHom

/-- The coordinate ring of `SL₂` is a `K`-algebra of finite type. -/
instance : Algebra.FiniteType K (CoordRing K) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (Ideal.span {detPoly K - 1}))
    (Ideal.Quotient.mkₐ_surjective K _)

/-- The localization of a polynomial ring over a field at the powers of a polynomial is
geometrically reduced: its base change to an algebraic closure is a localization of a polynomial
ring over the algebraic closure. -/
theorem isGeometricallyReduced_localizationAway {σ : Type*} (p : MvPolynomial σ K) :
    Algebra.IsGeometricallyReduced K (Localization.Away p) := by
  refine (Algebra.isGeometricallyReduced_field_iff _ _).mpr ?_
  let φ : AlgebraicClosure K ⊗[K] MvPolynomial σ K →ₐ[AlgebraicClosure K]
      AlgebraicClosure K ⊗[K] Localization.Away p :=
    Algebra.TensorProduct.map (AlgHom.id _ _)
      (IsScalarTower.toAlgHom K (MvPolynomial σ K) (Localization.Away p))
  let _ : Algebra (AlgebraicClosure K ⊗[K] MvPolynomial σ K)
      (AlgebraicClosure K ⊗[K] Localization.Away p) :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] MvPolynomial σ K)
      (AlgebraicClosure K ⊗[K] Localization.Away p) :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have := IsLocalization.tensorProduct_tensorProduct_right K (AlgebraicClosure K)
    (Submonoid.powers p) (Localization.Away p)
    (RingHom.ext fun x => Algebra.TensorProduct.map_tmul _ _ _ _)
  have : IsReduced (AlgebraicClosure K ⊗[K] MvPolynomial σ K) :=
    isReduced_of_injective (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K))
      (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K)).injective
  exact isReduced_localizationPreserves
    ((Submonoid.powers p).map (Algebra.TensorProduct.includeRight (R := K)
      (A := AlgebraicClosure K))) (AlgebraicClosure K ⊗[K] Localization.Away p) ‹_›

/-- The coordinate ring of `SL₂` is geometrically reduced: a subring of the ring of `GL₂`. -/
instance : Algebra.IsGeometricallyReduced K (CoordRing K) :=
  have := isGeometricallyReduced_localizationAway K (detPoly K)
  Algebra.IsGeometricallyReduced.of_injective (toAway K) (injective_toAway K)

end AlgebraicGroup.SL2
