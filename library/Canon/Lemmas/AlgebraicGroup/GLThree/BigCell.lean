/-
The big cell of `GL₃` is a dense basic open subscheme.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.BigCellFormula

/-!
# The big cell of `GL₃` is a dense basic open subscheme

The product map `U⁻ × T × U⁺ → GL₃` of the big cell is an open immersion onto the basic open set
where the leading principal minors `x₀₀` and `x₀₀ x₁₁ - x₀₁ x₁₀` do not vanish, and this set is
dense (`HopfAlgebra.IsDenseBasicOpenImmersion`): a matrix with invertible leading principal
minors has a unique decomposition `L D U`.
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples

namespace HopfAlgebra.GLThree

variable (k : Type) [CommRing k]

/-- `k[x_{ij}]`. -/
abbrev P3 := MvPolynomial (Fin 3 × Fin 3) k

/-- The leading principal minor `x₀₀ x₁₁ - x₀₁ x₁₀` of the generic matrix. -/
def minor : P3 k :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- The product `x₀₀ (x₀₀ x₁₁ - x₀₁ x₁₀) det` of the leading principal minors. -/
def fP : P3 k := MvPolynomial.X (0, 0) * minor k * det k

/-- `k[x_{ij}]` with the leading principal minors inverted: the coordinate ring of the matrices
that have a decomposition `L D U`. -/
abbrev QG := Localization.Away (fP k)

variable {k}

/-- `x_{ij} ∈ QG`. -/
abbrev q (i j : Fin 3) : QG k := algebraMap (P3 k) (QG k) (MvPolynomial.X (i, j))

/-- The minor `x₀₀ x₁₁ - x₀₁ x₁₀` in `QG`. -/
def qM : QG k := q 0 0 * q 1 1 - q 0 1 * q 1 0

/-- The determinant in `QG`. -/
def qD : QG k := det3 (q (k := k))

/-- `(x₀₀ (x₀₀ x₁₁ - x₀₁ x₁₀) det)⁻¹ ∈ QG`. -/
abbrev qv : QG k := IsLocalization.Away.invSelf (fP k)

/-- In the localisation `QG` the product of `x₀₀`, of the minor `qM`, of the determinant `qD` and of
the inverse `qv` of the product of the three is `1`. -/
lemma hqv : q 0 0 * qM * qD * (qv : QG k) = 1 := by
  have := IsLocalization.Away.mul_invSelf (S := QG k) (fP k)
  simp only [fP, minor, det, map_mul, map_sub, map_add] at this
  simp only [qM, qD, det3]
  exact this

/-- The inverse of `x₀₀` in `QG`. -/
def i0 : QG k := qM * qD * qv

/-- The inverse of the minor `x₀₀ x₁₁ - x₀₁ x₁₀` in `QG`. -/
def iM : QG k := q 0 0 * qD * qv

/-- The inverse of the determinant in `QG`. -/
def iD : QG k := q 0 0 * qM * qv

/-- The element `i0` is an inverse of `x₀₀` in `QG`. -/
lemma h0 : q 0 0 * (i0 : QG k) = 1 := by
  rw [i0]; linear_combination hqv (k := k)

/-- The element `iM` is an inverse of the minor `qM` in `QG`. -/
lemma hM : qM * (iM : QG k) = 1 := by
  rw [iM]; linear_combination hqv (k := k)

/-- The element `iD` is an inverse of the determinant `qD` in `QG`. -/
lemma hD : qD * (iD : QG k) = 1 := by
  rw [iD]; linear_combination hqv (k := k)

/-- `x₀₀` as a unit of `QG`. -/
def u0 : (QG k)ˣ :=
  ⟨q 0 0, i0, h0, by linear_combination h0 (k := k)⟩

/-- `(x₀₀ x₁₁ - x₀₁ x₁₀) / x₀₀` as a unit of `QG`. -/
def u1 : (QG k)ˣ :=
  ⟨qM * i0, q 0 0 * iM, by linear_combination (qM * iM) * h0 (k := k) + hM (k := k),
    by linear_combination (qM * iM) * h0 (k := k) + hM (k := k)⟩

/-- `det / (x₀₀ x₁₁ - x₀₁ x₁₀)` as a unit of `QG`. -/
def u2 : (QG k)ˣ :=
  ⟨qD * iM, qM * iD, by linear_combination (qD * iD) * hM (k := k) + hD (k := k),
    by linear_combination (qD * iD) * hM (k := k) + hD (k := k)⟩

/-- `χ ↦ u₀^{χ₁} u₁^{χ₂} u₂^{χ₃}`: the character `χ` on the diagonal part `D` of `L D U`. -/
def ψ : Multiplicative XG →* (QG k)ˣ where
  toFun χ := u0 ^ (Multiplicative.toAdd χ).1 * u1 ^ (Multiplicative.toAdd χ).2.1 *
    u2 ^ (Multiplicative.toAdd χ).2.2
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    rw [mul_mul_mul_comm (u0 ^ _) (u0 ^ _) (u1 ^ _) (u1 ^ _), mul_mul_mul_comm]

variable (k) in
/-- `k[ℤ³] → QG`. -/
def ρA : AddMonoidAlgebra k XG →ₐ[k] QG k :=
  AddMonoidAlgebra.lift k (QG k) XG ((Units.coeHom (QG k)).comp ψ)

/-- The root coordinates of the factors `L` and `U` of the generic matrix. -/
def yv : Fin 6 → QG k :=
  ![q 0 1 * i0, (q 0 0 * q 1 2 - q 1 0 * q 0 2) * iM,
    q 0 2 * i0 - q 0 1 * i0 * ((q 0 0 * q 1 2 - q 1 0 * q 0 2) * iM),
    q 1 0 * i0, (q 0 0 * q 2 1 - q 2 0 * q 0 1) * iM, q 2 0 * i0]

variable (k) in
/-- `k[ℤ³][y_r] → QG`: the decomposition `L D U` of the generic matrix. -/
def ρ : LG k →ₐ[k] QG k :=
  { MvPolynomial.eval₂Hom (ρA k).toRingHom yv with
    commutes' := fun c => by
      show MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap k _ c)) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact (ρA k).commutes c }

/-- The map `ρ` sends the variable `y_r` to the root coordinate `yv r`. -/
lemma ρ_X (r : Fin 6) : ρ k (MvPolynomial.X r) = yv r := by
  simp [ρ]

/-- The map `ρ` sends the character `χ`, as a function on the big cell, to the unit `ψ χ` of `QG`.
-/
lemma ρ_cs (χ : XG) :
    ρ k (cs k χ) = ((ψ (Multiplicative.ofAdd χ) : (QG k)ˣ) : QG k) := by
  simp [ρ, ρA, AddMonoidAlgebra.lift_single]

/-- The map `ρ` sends the first basis character to `x₀₀`. -/
lemma ρ_cs_e0 : ρ k (cs k (e 0)) = q 0 0 := by
  rw [ρ_cs]; simp [ψ, u0, e]

/-- The map `ρ` sends the second basis character to the quotient of the minor `qM` by `x₀₀`. -/
lemma ρ_cs_e1 : ρ k (cs k (e 1)) = qM * i0 := by
  rw [ρ_cs]; simp [ψ, u1, e]

/-- The map `ρ` sends the third basis character to the quotient of the determinant `qD` by the minor
`qM`. -/
lemma ρ_cs_e2 : ρ k (cs k (e 2)) = qD * iM := by
  rw [ρ_cs]; simp [ψ, u2, e]

/-- The comorphism of the big cell followed by `ρ` sends the coordinate function `x i j` of `GL₃` to
the entry `q i j` of the generic matrix in `QG`. -/
lemma ρ_bigCell_x (i j : Fin 3) : ρ k (bigCell k (x i j)) = q i j := by
  have hM' : (q 0 0 * q 1 1 - q 0 1 * q 1 0) * (iM : QG k) = 1 := hM
  rw [bigCell_x]
  fin_cases i <;> fin_cases j <;>
    simp [bigCellMatrix, ρ_X, ρ_cs_e0, ρ_cs_e1, ρ_cs_e2, yv, qM, qD, det3]
  · linear_combination (q 0 1 : QG k) * h0 (k := k)
  · linear_combination (q 0 2 : QG k) * h0 (k := k)
  · linear_combination (q 1 0 : QG k) * h0 (k := k)
  · linear_combination (q 1 0 * q 0 1 * i0 + q 1 1 : QG k) * h0 (k := k)
  · linear_combination (i0 * (q 0 0 * q 1 2 - q 1 0 * q 0 2) : QG k) * hM' +
      (q 1 2 + q 1 0 * q 0 2 * i0 : QG k) * h0 (k := k)
  · linear_combination (q 2 0 : QG k) * h0 (k := k)
  · linear_combination (i0 * (q 0 0 * q 2 1 - q 2 0 * q 0 1) : QG k) * hM' +
      (q 2 1 + q 2 0 * q 0 1 * i0 : QG k) * h0 (k := k)
  · linear_combination
      (q 2 0 * q 0 2 * i0 + (q 0 0 * q 1 1 - q 0 1 * q 1 0) * iM *
        (q 2 2 - (q 0 0 * (q 1 1 * q 2 2 - q 1 2 * q 2 1) -
          q 0 1 * (q 1 0 * q 2 2 - q 1 2 * q 2 0) +
          q 0 2 * (q 1 0 * q 2 1 - q 1 1 * q 2 0)) * iM) : QG k) * h0 (k := k) +
      (q 2 2 - q 2 0 * q 0 2 * i0 -
        (q 0 0 * (q 1 1 * q 2 2 - q 1 2 * q 2 1) - q 0 1 * (q 1 0 * q 2 2 - q 1 2 * q 2 0) +
          q 0 2 * (q 1 0 * q 2 1 - q 1 1 * q 2 0)) * iM +
        i0 * iM * (q 0 0 * q 2 1 - q 2 0 * q 0 1) * (q 0 0 * q 1 2 - q 1 0 * q 0 2) +
        q 0 0 * i0 * (q 0 0 * (q 1 1 * q 2 2 - q 1 2 * q 2 1) -
          q 0 1 * (q 1 0 * q 2 2 - q 1 2 * q 2 0) +
          q 0 2 * (q 1 0 * q 2 1 - q 1 1 * q 2 0)) * iM : QG k) * hM'

/-- The comorphism of the big cell followed by `ρ` agrees, on polynomials in the matrix entries,
with the canonical map to the localisation `QG`. -/
lemma ρ_bigCell (p : P3 k) :
    ρ k (bigCell k (algebraMap (P3 k) (GL3 k) p)) = algebraMap (P3 k) (QG k) p := by
  have : (ρ k).comp ((bigCell k).comp (IsScalarTower.toAlgHom k (P3 k) (GL3 k))) =
      IsScalarTower.toAlgHom k (P3 k) (QG k) := by
    refine MvPolynomial.algHom_ext fun ij => ?_
    obtain ⟨i, j⟩ := ij
    exact ρ_bigCell_x i j
  exact congrArg (fun f => f p) this

/-- The canonical map from the polynomials in the matrix entries to the coordinate ring of `GL₃`
sends the variable `X (i, j)` to the coordinate function `x i j`. -/
lemma algebraMap_X (i j : Fin 3) :
    algebraMap (P3 k) (GL3 k) (MvPolynomial.X (i, j)) = x i j := rfl

/-- The comorphism of the big cell sends the minor `x₀₀ x₁₁ - x₀₁ x₁₀` to the product of the first
two basis characters. -/
lemma bigCell_minor :
    bigCell k (algebraMap (P3 k) (GL3 k) (minor k)) = cs k (e 0) * cs k (e 1) := by
  simp only [minor, map_mul, map_sub, algebraMap_X, bigCell_x]
  simp [bigCellMatrix]
  ring

/-- The comorphism of the big cell sends the determinant to the product of the three basis
characters. -/
lemma bigCell_det :
    bigCell k (algebraMap (P3 k) (GL3 k) (det k)) = cs k (e 0) * cs k (e 1) * cs k (e 2) := by
  simp only [det, map_mul, map_sub, map_add, algebraMap_X, bigCell_x]
  simp [bigCellMatrix]
  ring

/-- The comorphism of the big cell sends the product `fP` of the leading principal minors to the
product of the images of `x₀₀`, of the minor and of the determinant. -/
lemma bigCell_fP : bigCell k (algebraMap (P3 k) (GL3 k) (fP k)) =
    cs k (e 0) * (cs k (e 0) * cs k (e 1)) * (cs k (e 0) * cs k (e 1) * cs k (e 2)) := by
  rw [fP, map_mul, map_mul, map_mul, map_mul, bigCell_minor, bigCell_det, algebraMap_X, bigCell_x]
  rfl

/-- Every character is a unit of the coordinate ring `k[ℤ³][y_r]` of the big cell. -/
lemma isUnit_cs (χ : XG) : IsUnit (cs k χ) :=
  IsUnit.of_mul_eq_one _ (cs_mul_neg χ)

/-- The image of the product `fP` of the leading principal minors under the comorphism of the big
cell is a unit. -/
lemma isUnit_bigCell_fP : IsUnit (bigCell k (algebraMap (P3 k) (GL3 k) (fP k))) := by
  rw [bigCell_fP]
  exact ((isUnit_cs _).mul ((isUnit_cs _).mul (isUnit_cs _))).mul
    (((isUnit_cs _).mul (isUnit_cs _)).mul (isUnit_cs _))

variable (k) in
/-- The inverse `QG → k[ℤ³][y_r]` of `ρ`: the generic matrix goes to `L D U`. -/
def ρinv : QG k →ₐ[k] LG k :=
  IsLocalization.Away.liftAlgHom (fP k)
    (f := (bigCell k).comp (IsScalarTower.toAlgHom k (P3 k) (GL3 k))) isUnit_bigCell_fP

/-- On the image of a polynomial in the matrix entries, the map `ρinv` agrees with the comorphism of
the big cell. -/
lemma ρinv_algebraMap (p : P3 k) :
    ρinv k (algebraMap (P3 k) (QG k) p) = bigCell k (algebraMap (P3 k) (GL3 k) p) :=
  IsLocalization.Away.lift_eq (S := QG k) (fP k) isUnit_bigCell_fP p

/-- The map `ρinv` sends the entry `q i j` of the generic matrix to the corresponding entry of the
matrix `L D U` of the big cell. -/
lemma ρinv_q (i j : Fin 3) : ρinv k (q i j) = bigCellMatrix k i j :=
  (ρinv_algebraMap _).trans (bigCell_x i j)

/-- The map `ρinv` sends the minor `qM` to the product of the first two basis characters. -/
lemma ρinv_qM : ρinv k qM = cs k (e 0) * cs k (e 1) := by
  have h : (qM : QG k) = algebraMap (P3 k) (QG k) (minor k) := by
    simp only [qM, minor, map_mul, map_sub]
  rw [h, ρinv_algebraMap, bigCell_minor]

/-- The map `ρinv` sends the determinant `qD` to the product of the three basis characters. -/
lemma ρinv_qD : ρinv k qD = cs k (e 0) * cs k (e 1) * cs k (e 2) := by
  have h : (qD : QG k) = algebraMap (P3 k) (QG k) (det k) := by
    simp only [qD, det3, det, map_mul, map_sub, map_add]
  rw [h, ρinv_algebraMap, bigCell_det]

/-- The map `ρinv` sends the inverse `i0` of `x₀₀` to the character `-e 0`. -/
lemma ρinv_i0 : ρinv k i0 = cs k (-e 0) := by
  have h := congrArg (ρinv k) (h0 (k := k))
  rw [map_mul, map_one, ρinv_q] at h
  have h' : cs k (e 0) * ρinv k i0 = 1 := h
  linear_combination (cs k (-e 0)) * h' - (ρinv k i0) * cs_mul_neg (k := k) (e 0)

/-- The map `ρinv` sends the inverse `iM` of the minor to the product of the characters `-e 0` and
`-e 1`. -/
lemma ρinv_iM : ρinv k iM = cs k (-e 0) * cs k (-e 1) := by
  have h := congrArg (ρinv k) (hM (k := k))
  rw [map_mul, map_one, ρinv_qM] at h
  linear_combination (cs k (-e 0) * cs k (-e 1)) * h -
    (ρinv k iM) * (cs k (e 1) * cs k (-e 1)) * cs_mul_neg (k := k) (e 0) -
    (ρinv k iM) * cs_mul_neg (k := k) (e 1)

/-- `χ ↦ e_χ`, as a unit of `k[ℤ³][y_r]`. -/
def φ : Multiplicative XG →* (LG k)ˣ :=
  (Units.map (MvPolynomial.C : AddMonoidAlgebra k XG →+* LG k).toMonoidHom).comp
    (MonoidHom.toHomUnits (AddMonoidAlgebra.of k XG))

/-- The map `ρinv` is a left inverse of `ρ`: the composite `ρinv ∘ ρ` is the identity of
`k[ℤ³][y_r]`. -/
lemma ρinv_ρ : (ρinv k).comp (ρ k) = AlgHom.id k (LG k) := by
  have hc0 := cs_mul_neg (k := k) (e 0)
  have hc1 := cs_mul_neg (k := k) (e 1)
  have hs0 : Units.map (ρinv k).toMonoidHom u0 = φ (Multiplicative.ofAdd (e 0)) := Units.ext (by
    simp only [Units.coe_map, u0]
    change ρinv k (q 0 0) = _
    rw [ρinv_q]; rfl)
  have hs1 : Units.map (ρinv k).toMonoidHom u1 = φ (Multiplicative.ofAdd (e 1)) := Units.ext (by
    simp only [Units.coe_map, u1]
    change ρinv k (qM * i0) = cs k (e 1)
    rw [map_mul, ρinv_qM, ρinv_i0]
    linear_combination (cs k (e 1)) * hc0)
  have hs2 : Units.map (ρinv k).toMonoidHom u2 = φ (Multiplicative.ofAdd (e 2)) := Units.ext (by
    simp only [Units.coe_map, u2]
    change ρinv k (qD * iM) = cs k (e 2)
    rw [map_mul, ρinv_qD, ρinv_iM]
    linear_combination (cs k (e 2) * (cs k (e 1) * cs k (-e 1))) * hc0 + (cs k (e 2)) * hc1)
  refine MvPolynomial.algHom_ext'
    (AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)) fun r => ?_
  · simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, AlgHom.id_apply]
    rw [show algebraMap (AddMonoidAlgebra k XG) (LG k) (AddMonoidAlgebra.single χ 1) = cs k χ
      from rfl, ρ_cs]
    change ((Units.map (ρinv k).toMonoidHom (ψ (Multiplicative.ofAdd χ)) : (LG k)ˣ) : LG k) = _
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, hs0, hs1, hs2, ← map_zpow φ,
      ← map_zpow φ, ← map_zpow φ, ← map_mul φ, ← map_mul φ, ← ofAdd_zsmul, ← ofAdd_zsmul,
      ← ofAdd_zsmul, ← ofAdd_add, ← ofAdd_add]
    have : χ.1 • e 0 + χ.2.1 • e 1 + χ.2.2 • e 2 = χ := by
      obtain ⟨a, b, c⟩ := χ
      simp [e]
    rw [this]; rfl
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ρ_X]
    fin_cases r <;> simp [yv, ρinv_q, ρinv_i0, ρinv_iM, bigCellMatrix]
    · linear_combination (MvPolynomial.X 0 : LG k) * hc0
    · linear_combination (MvPolynomial.X 1 * (cs k (e 1) * cs k (-e 1)) : LG k) * hc0 +
        (MvPolynomial.X 1 : LG k) * hc1
    · linear_combination
        (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 * (cs k (e 0) * cs k (-e 0)) *
          (cs k (e 1) * cs k (-e 1)) : LG k) * hc0 -
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (cs k (e 0) * cs k (-e 0)) : LG k) * hc1
    · linear_combination (MvPolynomial.X 3 : LG k) * hc0
    · linear_combination (MvPolynomial.X 4 * (cs k (e 1) * cs k (-e 1)) : LG k) * hc0 +
        (MvPolynomial.X 4 : LG k) * hc1
    · linear_combination (MvPolynomial.X 5 : LG k) * hc0

variable [IsDomain k]

/-- Over a domain the product `fP` of the leading principal minors is a nonzero polynomial. -/
lemma fP_ne_zero : fP k ≠ 0 := by
  intro h
  have := congrArg
    (MvPolynomial.eval fun ij : Fin 3 × Fin 3 => if ij.1 = ij.2 then (1 : k) else 0) h
  simp [fP, minor, det] at this

/-- Over a domain the canonical map from the polynomial ring in the matrix entries to its
localisation `QG` is injective. -/
lemma algebraMap_QG_injective : Function.Injective (algebraMap (P3 k) (QG k)) :=
  IsLocalization.injective (QG k) (M := Submonoid.powers (fP k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors fP_ne_zero)

/-- Over a domain the comorphism of the big cell of `GL₃` is injective. -/
lemma bigCell_injective : Function.Injective (bigCell k) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (det k)) z
  have hp : algebraMap (P3 k) (QG k) p = 0 := by
    rw [← ρ_bigCell, ← hps, map_mul, hz, zero_mul, map_zero]
  have : p = 0 := algebraMap_QG_injective (hp.trans (map_zero _).symm)
  rw [this, map_zero] at hps
  exact (IsLocalization.map_units (GL3 k) s).mul_left_eq_zero.mp hps

/-- The comorphism of the big cell of `GL₃` over a domain is injective and becomes an isomorphism
after inverting the leading principal minors. -/
theorem bigCell_isDense : IsDenseBasicOpenImmersion (bigCell k) := by
  refine ⟨bigCell_injective, algebraMap (P3 k) (GL3 k) (fP k), isUnit_bigCell_fP, fun ℓ => ?_⟩
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (fP k)) (ρ k ℓ)
  obtain ⟨n, hn⟩ := s.prop
  refine ⟨algebraMap (P3 k) (GL3 k) p, n, ?_⟩
  have := congrArg (ρinv k) hps
  rw [map_mul, ← AlgHom.comp_apply, ρinv_ρ, AlgHom.id_apply] at this
  rw [ρinv_algebraMap, ρinv_algebraMap, ← hn, map_pow, map_pow] at this
  simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, map_pow] using this

end HopfAlgebra.GLThree
