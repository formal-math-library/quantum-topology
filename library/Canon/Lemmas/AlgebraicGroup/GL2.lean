/-
The general linear group of rank two as an affine group scheme: its coordinate ring, its points,
and its normal subgroups of unipotent matrices.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The group scheme `GL₂`

The group functor `GL₂ = Module.generalLinearGroupFunctor K (Fin 2 → K)` over a field `K` sends a
commutative `K`-algebra `R` to the group of automorphisms of `R ⊗ K²`.

* `AlgebraicGroup.GL2.matEquiv K R`: these automorphisms are the invertible `2 × 2` matrices over
  `R`, compatibly with base change (`matEquiv_map`).
* `AlgebraicGroup.GL2.corep K`: the functor is corepresented by the ring `K[x_ij][1/det]`, which
  is of finite type and geometrically reduced (`finiteType_coreprX`,
  `isGeometricallyReduced_coreprX`); every localization of a polynomial ring at one element is
  geometrically reduced (`isGeometricallyReduced_away`).
* `AlgebraicGroup.GL2.eq_bot_of_normal_of_isNilpotent`: over a field, a normal subgroup of the
  group of invertible `2 × 2` matrices all of whose elements `u` have `u - 1` nilpotent is trivial.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGroup.GL2

section Points

variable (K : Type) [Field K]

/-- The module `R ⊗ K²` is the module `R²` of pairs. -/
def stdEquiv (R : Type) [CommRing R] [Algebra K R] : R ⊗[K] (Fin 2 → K) ≃ₗ[R] (Fin 2 → R) :=
  TensorProduct.piScalarRight K R R (Fin 2)

/-- The automorphisms of `R ⊗ K²` are the invertible `2 × 2` matrices over `R`: an automorphism
goes to its matrix in the standard basis. -/
def matEquiv (R : Type) [CommRing R] [Algebra K R] :
    (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ ≃* (Matrix (Fin 2) (Fin 2) R)ˣ :=
  Units.mapEquiv (((stdEquiv K R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin 2)).toRingEquiv).toMulEquiv

theorem matEquiv_apply (R : Type) [CommRing R] [Algebra K R]
    (g : (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ) (i j : Fin 2) :
    ((matEquiv K R g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) i j =
      stdEquiv K R ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp [matEquiv, LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjRingEquiv, stdEquiv]

theorem stdEquiv_rTensor {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (w : R ⊗[K] (Fin 2 → K)) (i : Fin 2) :
    stdEquiv K S (φ.toLinearMap.rTensor _ w) i = φ (stdEquiv K R w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [stdEquiv, TensorProduct.piScalarRightHom_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Base change of automorphisms of `R ⊗ K²` along `φ : R → S` applies `φ` to the entries of
the matrix. -/
theorem matEquiv_map {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (g : (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ) :
    matEquiv K S (Units.map (Module.End.baseChangeAlgHom φ) g) =
      Units.map (φ.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom
        (matEquiv K R g) := by
  apply Units.ext
  ext i j
  rw [matEquiv_apply]
  change _ = φ (((matEquiv K R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    Matrix (Fin 2) (Fin 2) R) i j)
  rw [matEquiv_apply, ← stdEquiv_rTensor]
  simp [Module.End.baseChangeAlgHom]

/-- The matrix of `g - 1` is the matrix of `g` minus the identity matrix, so `g - 1` is
nilpotent exactly when the matrix of `g` minus the identity is. -/
theorem isNilpotent_sub_one_iff (R : Type) [CommRing R] [Algebra K R]
    (g : (Module.End R (R ⊗[K] (Fin 2 → K)))ˣ) :
    IsNilpotent ((g : Module.End R (R ⊗[K] (Fin 2 → K))) - 1) ↔
      IsNilpotent (((matEquiv K R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) - 1) := by
  let e : Module.End R (R ⊗[K] (Fin 2 → K)) ≃+* Matrix (Fin 2) (Fin 2) R :=
    ((stdEquiv K R).conjRingEquiv).trans
      (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin 2)).toRingEquiv
  have h : ((matEquiv K R g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) - 1 =
      e ((g : Module.End R (R ⊗[K] (Fin 2 → K))) - 1) := by
    have h' := e.map_sub (g : Module.End R (R ⊗[K] (Fin 2 → K))) 1
    rw [e.map_one] at h'
    exact h'.symm
  rw [h]
  exact (IsNilpotent.map_iff e.injective).symm

end Points

section CoordinateRing

variable (K : Type) [Field K]

/-- The polynomial ring `K[x₀₀, x₀₁, x₁₀, x₁₁]` in the entries of a `2 × 2` matrix. -/
abbrev EntryPoly : Type := MvPolynomial (Fin 2 × Fin 2) K

/-- The determinant `x₀₀ x₁₁ - x₀₁ x₁₀` of the generic matrix. -/
def detPoly : EntryPoly K :=
  Matrix.det (Matrix.of fun i j => (MvPolynomial.X (i, j) : EntryPoly K))

/-- The coordinate ring `K[x_ij][1/det]` of `GL₂`. -/
abbrev CoordRing : Type := Localization.Away (detPoly K)

/-- The generic matrix, with entries in the coordinate ring. -/
def genericMatrix : Matrix (Fin 2) (Fin 2) (CoordRing K) :=
  Matrix.of fun i j => algebraMap (EntryPoly K) (CoordRing K) (MvPolynomial.X (i, j))

theorem det_map_aeval {Y : Type} [CommRing Y] [Algebra K Y] (f : EntryPoly K →ₐ[K] Y) :
    f (detPoly K) = (Matrix.of fun i j => f (MvPolynomial.X (i, j))).det := by
  rw [detPoly, AlgHom.map_det]
  rfl

theorem det_genericMatrix :
    (genericMatrix K).det = algebraMap (EntryPoly K) (CoordRing K) (detPoly K) := by
  simp only [detPoly, RingHom.map_det]
  rfl

theorem isUnit_det_genericMatrix : IsUnit (genericMatrix K).det := by
  rw [det_genericMatrix]
  exact IsLocalization.Away.algebraMap_isUnit (detPoly K)

theorem isUnit_det_map {Y : Type} [CommRing Y] [Algebra K Y] (f : CoordRing K →ₐ[K] Y) :
    IsUnit (f.toRingHom.mapMatrix (genericMatrix K)).det := by
  rw [← RingHom.map_det]
  exact (isUnit_det_genericMatrix K).map _

/-- The algebra maps from the coordinate ring to `Y` are the invertible `2 × 2` matrices over
`Y`: a map goes to the image of the generic matrix. -/
def points (Y : Type) [CommRing Y] [Algebra K Y] :
    (CoordRing K →ₐ[K] Y) ≃ (Matrix (Fin 2) (Fin 2) Y)ˣ where
  toFun f := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_map K f)).unit
  invFun g := IsLocalization.Away.liftAlgHom (detPoly K)
    (f := MvPolynomial.aeval fun ij => (g : Matrix (Fin 2) (Fin 2) Y) ij.1 ij.2) (by
      rw [det_map_aeval]
      convert (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
      ext i j
      simp)
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (detPoly K))
    apply MvPolynomial.algHom_ext
    intro ij
    change IsLocalization.lift _ (algebraMap _ _ _) = _
    rw [IsLocalization.lift_eq]
    simp [genericMatrix]
    rfl
  right_inv g := by
    apply Units.ext
    ext i j
    change IsLocalization.lift _
      (algebraMap (EntryPoly K) (CoordRing K) (MvPolynomial.X (i, j))) = _
    rw [IsLocalization.lift_eq]
    simp

theorem detPoly_ne_zero : detPoly K ≠ 0 := fun h => by
  have h1 := congrArg (MvPolynomial.aeval (R := K) fun ij : Fin 2 × Fin 2 =>
    (1 : Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) h
  rw [det_map_aeval, map_zero] at h1
  simp [Matrix.det_fin_two] at h1

instance : IsDomain (CoordRing K) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (detPoly_ne_zero K))

instance : Algebra.FiniteType K (CoordRing K) :=
  Algebra.FiniteType.trans (S := EntryPoly K) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (detPoly K)) (CoordRing K))

/-- The localization of a polynomial ring over a field at the powers of a polynomial is
geometrically reduced: its base change to an algebraic closure is a localization of a polynomial
ring over the algebraic closure. -/
theorem isGeometricallyReduced_away {σ : Type} (p : MvPolynomial σ K) :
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

/-- The group functor `GL₂` is corepresented by the ring `K[x_ij][1/det]`. -/
def corep : (Module.generalLinearGroupFunctor K (Fin 2 → K) ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of K (CoordRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => (matEquiv K Y).symm (points K Y f.hom)
      invFun := fun g => CommAlgCat.ofHom ((points K Y).symm (matEquiv K Y g))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp
      right_inv := fun g => by
        change (matEquiv K Y).symm ((points K Y) ((points K Y).symm (matEquiv K Y g))) = g
        rw [Equiv.apply_symm_apply]
        exact (matEquiv K Y).symm_apply_apply (g : (Module.End Y (Y ⊗[K] (Fin 2 → K)))ˣ) }
  homEquiv_comp {Y Y'} f g := by
    apply (matEquiv K Y').injective
    change matEquiv K Y' ((matEquiv K Y').symm _) =
      matEquiv K Y' (Units.map (Module.End.baseChangeAlgHom f.hom) ((matEquiv K Y).symm _))
    rw [matEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

instance isCorepresentable :
    (Module.generalLinearGroupFunctor K (Fin 2 → K) ⋙ forget GrpCat).IsCorepresentable :=
  (corep K).isCorepresentable

/-- The coordinate ring of `GL₂`, however it is chosen, is of finite type. -/
theorem finiteType_coreprX
    [(Module.generalLinearGroupFunctor K (Fin 2 → K) ⋙ forget GrpCat).IsCorepresentable] :
    Algebra.FiniteType K
      (Module.generalLinearGroupFunctor K (Fin 2 → K) ⋙ forget GrpCat).coreprX :=
  Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (CoordRing K)))
    (CommAlgCat.algEquivOfIso (corep K).isoCoreprX)

/-- The coordinate ring of `GL₂`, however it is chosen, is geometrically reduced. -/
theorem isGeometricallyReduced_coreprX
    [(Module.generalLinearGroupFunctor K (Fin 2 → K) ⋙ forget GrpCat).IsCorepresentable] :
    Algebra.IsGeometricallyReduced K
      (Module.generalLinearGroupFunctor K (Fin 2 → K) ⋙ forget GrpCat).coreprX := by
  have : Algebra.IsGeometricallyReduced K (CoordRing K) := isGeometricallyReduced_away K _
  exact Algebra.IsGeometricallyReduced.of_injective
    (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.toAlgHom
    (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.injective

end CoordinateRing

section Normal

variable {F : Type*} [Field F]

/-- The swap of the two coordinates, as an invertible matrix. -/
def swapMatrix : (Matrix (Fin 2) (Fin 2) F)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The elementary upper triangular matrix with off-diagonal entry `1`. -/
def shearMatrix : (Matrix (Fin 2) (Fin 2) F)ˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- A nilpotent `2 × 2` matrix over a field has trace zero. -/
theorem trace_eq_zero_of_isNilpotent {n : Matrix (Fin 2) (Fin 2) F} (h : IsNilpotent n) :
    n.trace = 0 :=
  (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero

/-- A nilpotent `2 × 2` matrix over a field has determinant zero. -/
theorem det_eq_zero_of_isNilpotent {n : Matrix (Fin 2) (Fin 2) F} (h : IsNilpotent n) :
    n.det = 0 := by
  obtain ⟨k, hk⟩ := h
  have h' : n.det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_zero]
  exact eq_zero_of_pow_eq_zero h'

/-- Over a field, a normal subgroup of the group of invertible `2 × 2` matrices all of whose
elements `u` are unipotent (`u - 1` is nilpotent) is trivial.  For `u = 1 + n` in the subgroup and
a conjugate `u' = 1 + n'` of `u`, the product `u u'` is unipotent, so `tr (n n') = 0`; the
conjugates by the swap and by the elementary shear give that the lower left entry and the sum of
the off-diagonal entries of `n` vanish, and then `n = 0`. -/
theorem eq_bot_of_normal_of_isNilpotent (S : Subgroup (Matrix (Fin 2) (Fin 2) F)ˣ)
    (hS : S.Normal)
    (hu : ∀ u ∈ S, IsNilpotent ((u : Matrix (Fin 2) (Fin 2) F) - 1)) : S = ⊥ := by
  rw [eq_bot_iff]
  intro u huS
  rw [Subgroup.mem_bot]
  -- the trace identity for a conjugate
  have key : ∀ g : (Matrix (Fin 2) (Fin 2) F)ˣ,
      (((u : Matrix (Fin 2) (Fin 2) F) - 1) *
        ((g : Matrix (Fin 2) (Fin 2) F) * ((u : Matrix (Fin 2) (Fin 2) F) - 1) *
          ((g⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F))).trace = 0 := by
    intro g
    have hc : g * u * g⁻¹ ∈ S := hS.conj_mem u huS g
    have h1 := trace_eq_zero_of_isNilpotent (hu u huS)
    have h2 := trace_eq_zero_of_isNilpotent (hu _ hc)
    have h3 := trace_eq_zero_of_isNilpotent (hu _ (S.mul_mem huS hc))
    have hconj : ((g * u * g⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) - 1 =
        (g : Matrix (Fin 2) (Fin 2) F) * ((u : Matrix (Fin 2) (Fin 2) F) - 1) *
          ((g⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    have hprod : ((u * (g * u * g⁻¹) : (Matrix (Fin 2) (Fin 2) F)ˣ) :
        Matrix (Fin 2) (Fin 2) F) - 1 =
        ((u : Matrix (Fin 2) (Fin 2) F) - 1) +
          (((g * u * g⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) - 1) +
          ((u : Matrix (Fin 2) (Fin 2) F) - 1) *
            (((g * u * g⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) - 1) := by
      rw [Units.val_mul u]
      noncomm_ring
    rw [hprod, Matrix.trace_add, Matrix.trace_add, h1, h2, zero_add, zero_add, hconj] at h3
    exact h3
  have ht := trace_eq_zero_of_isNilpotent (hu u huS)
  have hd := det_eq_zero_of_isNilpotent (hu u huS)
  have k1 := key swapMatrix
  have k2 := key shearMatrix
  set a := (u : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 with ha
  set b := (u : Matrix (Fin 2) (Fin 2) F) 0 1 with hb
  set c := (u : Matrix (Fin 2) (Fin 2) F) 1 0 with hc
  set d := (u : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 with hd'
  have hn : (u : Matrix (Fin 2) (Fin 2) F) - 1 = !![a, b; c, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd']
  rw [hn] at ht hd k1 k2
  simp only [Matrix.trace_fin_two_of] at ht
  simp only [Matrix.det_fin_two_of] at hd
  have hda : d = -a := by linear_combination ht
  have e1 : (b + c) ^ 2 = 0 := by
    simp [swapMatrix, Matrix.trace_fin_two] at k1
    linear_combination k1 - 2 * hd
  have hbc : b + c = 0 := by simpa using e1
  have e2 : c ^ 2 = 0 := by
    simp [shearMatrix, Matrix.trace_fin_two] at k2
    linear_combination -k2 + (a + d) * ht - 2 * hd
  have hc0 : c = 0 := by simpa using e2
  have hb0 : b = 0 := by rw [hc0, add_zero] at hbc; exact hbc
  have ha0 : a = 0 := by
    have : a * d - b * c = 0 := hd
    rw [hda, hb0, hc0] at this
    have h' : a ^ 2 = 0 := by linear_combination -this
    simpa using h'
  apply Units.ext
  have : (u : Matrix (Fin 2) (Fin 2) F) - 1 = 0 := by
    rw [hn, hda, ha0, hb0, hc0]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Units.val_one]
  exact sub_eq_zero.mp this

end Normal

end AlgebraicGroup.GL2
