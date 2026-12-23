/-
The right translation action of a matrix group on the coordinate ring of `GL_n`, and an
invariant functional on that ring.
-/
import Canon.Lemmas.AffineGroup.Cohomological.FischerPairing
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Right translations on the coordinate ring of `GL_n`

A matrix of coefficients `c` over a commutative Hopf algebra `H` gives a coaction of `H` on
`k[x_ij][1/det]` by `x ↦ x c`.  In characteristic zero this ring has a functional with value
one at one that is invariant for this coaction: `p / det^r` goes to the normalised Fischer
pairing of `p` with `det^r`.  Hence the unit `k → k[x_ij][1/det]` is a split map of comodules.

## Main results

* `AffineGroup.coordComodule`: the comodule algebra.
* `AffineGroup.exists_invariant_functional`: the invariant functional.
-/

noncomputable section

open TensorProduct Coalgebra MvPolynomial

namespace AffineGroup

variable (d : ℕ) (k : Type*) [Field k]

/-- The coordinate ring of `GL_d`. -/
abbrev GLCoord : Type _ := Localization.Away (Matrix.genDet (Fin d) k)

/-- The inclusion of the polynomials in the matrix entries. -/
def toGLCoord : MvPolynomial (Fin d × Fin d) k →ₐ[k] GLCoord d k :=
  IsScalarTower.toAlgHom k _ _

/-- The entry functions. -/
def entry (p : Fin d × Fin d) : GLCoord d k := toGLCoord d k (X p)

variable {d k}

/-- The inclusion of the polynomials is the structure map. -/
theorem toGLCoord_apply (q : MvPolynomial (Fin d × Fin d) k) :
    toGLCoord d k q = algebraMap _ (GLCoord d k) q :=
  rfl

/-- The determinant is invertible. -/
theorem isUnit_toGLCoord_genDet : IsUnit (toGLCoord d k (Matrix.genDet (Fin d) k)) :=
  IsLocalization.Away.algebraMap_isUnit (S := GLCoord d k) _

/-- An algebra map out of the coordinate ring is determined by the entries. -/
theorem glCoord_algHom_ext {B : Type*} [CommRing B] [Algebra k B] {f g : GLCoord d k →ₐ[k] B}
    (h : ∀ i j, f (entry d k (i, j)) = g (entry d k (i, j))) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (Matrix.genDet (Fin d) k))
  exact MvPolynomial.algHom_ext fun p ↦ h p.1 p.2

/-- The generic determinant of the entries. -/
theorem toGLCoord_genDet :
    toGLCoord d k (Matrix.genDet (Fin d) k) = (Matrix.of fun i j ↦ entry d k (i, j)).det := by
  refine (AlgHom.map_det (toGLCoord d k) (Matrix.mvPolynomialX _ _ k)).trans
    (congrArg Matrix.det ?_)
  ext i j
  rfl

section Substitution

variable {H : Type*} [CommRing H] [Algebra k H]

variable (k) in
/-- The substitution `x ↦ x c` on polynomials. -/
def polyCoact (c : Fin d → Fin d → H) :
    MvPolynomial (Fin d × Fin d) k →ₐ[k] MvPolynomial (Fin d × Fin d) k ⊗[k] H :=
  aeval fun p ↦ ∑ l, X (p.1, l) ⊗ₜ[k] c l p.2

variable (c : Fin d → Fin d → H)

/-- The determinant is semi-invariant with weight the determinant of `c`. -/
theorem polyCoact_genDet : polyCoact k c (Matrix.genDet (Fin d) k) =
    Matrix.genDet (Fin d) k ⊗ₜ[k] (Matrix.of c).det := by
  have h1 : Matrix.genDet (Fin d) k ⊗ₜ[k] (Matrix.of c).det =
      (Algebra.TensorProduct.includeLeft : MvPolynomial (Fin d × Fin d) k →ₐ[k] _)
          (Matrix.genDet (Fin d) k) *
        (Algebra.TensorProduct.includeRight : H →ₐ[k] _) (Matrix.of c).det := by simp
  rw [h1, show Matrix.genDet (Fin d) k = (Matrix.mvPolynomialX (Fin d) (Fin d) k).det from rfl,
    AlgHom.map_det, AlgHom.map_det, AlgHom.map_det, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [polyCoact, Matrix.mul_apply]

end Substitution

variable {H : Type*} [CommRing H] [HopfAlgebra k H] {c : Fin d → Fin d → H}
  (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- The determinant of a matrix of coefficients is invertible. -/
theorem isUnit_det_comatrix : IsUnit (Matrix.of c).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp <| IsUnit.of_mul_eq_one
    (Matrix.of fun i j ↦ HopfAlgebra.antipode k (c i j)) <| by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, hc.sum_mul_antipode]

/-- The coaction `x ↦ x c` on the coordinate ring. -/
def coordCoact : GLCoord d k →ₐ[k] GLCoord d k ⊗[k] H :=
  IsLocalization.Away.liftAlgHom (Matrix.genDet (Fin d) k)
    (f := (Algebra.TensorProduct.map (toGLCoord d k) (AlgHom.id k H)).comp (polyCoact k c)) <| by
    rw [AlgHom.comp_apply, polyCoact_genDet, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    simpa using ((isUnit_toGLCoord_genDet (d := d) (k := k)).map
      (Algebra.TensorProduct.includeLeft : GLCoord d k →ₐ[k] GLCoord d k ⊗[k] H)).mul
      ((isUnit_det_comatrix hc).map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] GLCoord d k ⊗[k] H))

/-- The coaction on polynomials. -/
theorem coordCoact_toGLCoord (q : MvPolynomial (Fin d × Fin d) k) :
    coordCoact hc (toGLCoord d k q) =
      Algebra.TensorProduct.map (toGLCoord d k) (AlgHom.id k H) (polyCoact k c q) := by
  rw [coordCoact, IsLocalization.Away.liftAlgHom_apply, toGLCoord_apply,
    IsLocalization.Away.lift_eq]
  rfl

/-- The coaction on an entry. -/
theorem coordCoact_entry (i j : Fin d) :
    coordCoact hc (entry d k (i, j)) = ∑ l, entry d k (i, l) ⊗ₜ[k] c l j := by
  simp [entry, coordCoact_toGLCoord, polyCoact]

/-- The coordinate ring as a comodule algebra. -/
def coordComodule : RightComodule k H (GLCoord d k) :=
  RightComodule.ofAlgHom (coordCoact hc)
    (by
      have : (Algebra.TensorProduct.assoc k k k (GLCoord d k) H H).toAlgHom.comp
          ((Algebra.TensorProduct.map (coordCoact hc) (AlgHom.id k H)).comp (coordCoact hc)) =
          (Algebra.TensorProduct.map (AlgHom.id k (GLCoord d k))
            (Bialgebra.comulAlgHom k H)).comp (coordCoact hc) := by
        apply glCoord_algHom_ext
        intro i j
        simp only [AlgHom.comp_apply, coordCoact_entry, map_sum, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, TensorProduct.sum_tmul, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.assoc_tmul, Bialgebra.comulAlgHom_apply, hc.1,
          TensorProduct.tmul_sum]
        exact Finset.sum_comm
      exact congrArg AlgHom.toLinearMap this)
    (by
      have : (Algebra.TensorProduct.rid k k (GLCoord d k)).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k (GLCoord d k))
            (Bialgebra.counitAlgHom k H)).comp (coordCoact hc)) =
          AlgHom.id k (GLCoord d k) := by
        apply glCoord_algHom_ext
        intro i j
        simp [coordCoact_entry, hc.2]
      exact congrArg AlgHom.toLinearMap this)

/-- The coaction of the coordinate ring is an algebra map. -/
theorem isAlgebraCoaction_coordComodule : (coordComodule hc).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- The coaction of the coordinate ring. -/
@[simp]
theorem coordComodule_coact (a : GLCoord d k) :
    (coordComodule hc).coact a = coordCoact hc a :=
  rfl

omit hc in
/-- Contracting the substitution with the functional of a power of the determinant. -/
theorem contract_polyCoact (c : Fin d → Fin d → H) (r : ℕ)
    (q : MvPolynomial (Fin d × Fin d) k) :
    TensorProduct.lid k H
        ((fischerPairing.flip (Matrix.genDet (Fin d) k ^ r)).rTensor H (polyCoact k c q)) =
      fischerPairing q (Matrix.genDet (Fin d) k ^ r) • (Matrix.of c).det ^ r := by
  let Φ : MvPolynomial (Fin d × Fin d) k ⊗[k] H →ₐ[k] MvPolynomial (Fin d × Fin d) H :=
    Algebra.TensorProduct.lift (MvPolynomial.mapAlgHom (Algebra.ofId k H))
      (IsScalarTower.toAlgHom k H _) fun _ _ ↦ Commute.all _ _
  have hΦ : Φ.comp (polyCoact k c) = ((Matrix.rightSubst (Matrix.of c)).restrictScalars k).comp
      (MvPolynomial.mapAlgHom (Algebra.ofId k H)) := by
    refine MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_
    simp [Φ, polyCoact, MvPolynomial.algebraMap_eq]
  have hcon : ∀ z : MvPolynomial (Fin d × Fin d) k ⊗[k] H,
      TensorProduct.lid k H ((fischerPairing.flip (Matrix.genDet (Fin d) k ^ r)).rTensor H z) =
        fischerPairing (Φ z) (Matrix.genDet (Fin d) H ^ r) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p h =>
      rw [← Matrix.map_genDet (algebraMap k H), ← map_pow]
      have : Φ (p ⊗ₜ h) = h • MvPolynomial.map (algebraMap k H) p := by
        simp [Φ, MvPolynomial.smul_eq_C_mul, mul_comm, MvPolynomial.algebraMap_eq]
      rw [this, map_smul, LinearMap.smul_apply, fischerPairing_map]
      simp [Algebra.smul_def, mul_comm]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [hcon, ← AlgHom.comp_apply, hΦ, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Matrix.fischerPairing_rightSubst_genDet_pow, Algebra.smul_def, mul_comm]
  congr 1
  rw [← Matrix.map_genDet (algebraMap k H), ← map_pow]
  exact fischerPairing_map _ _ _

variable [CharZero k]

include hc in
/-- An invariant functional with value one at one. -/
theorem exists_invariant_functional :
    ∃ φ : GLCoord d k →ₗ[k] k, φ 1 = 1 ∧
      ∀ a, TensorProduct.lid k H (φ.rTensor H (coordCoact hc a)) = φ a • (1 : H) := by
  set D := Matrix.genDet (Fin d) k with hD
  have hne := Matrix.fischerPairing_genDet_pow_self_ne_zero (Fin d) k
  rw [← hD] at hne
  let ψ : ℕ → MvPolynomial (Fin d × Fin d) k →ₗ[k] k := fun r ↦
    (fischerPairing (D ^ r) (D ^ r))⁻¹ • fischerPairing.flip (D ^ r)
  have hψ : ∀ r s q, ψ (r + s) (q * D ^ s) = ψ r q := by
    intro r s
    induction s with
    | zero => intro q; simp
    | succ s ih =>
      intro q
      obtain ⟨c₀, hc₀⟩ := Matrix.exists_fischerPairing_genDet_mul (Fin d) k (r + s)
      rw [← ih q]
      rw [← hD] at hc₀
      have h1 := hc₀ (D ^ (r + s))
      rw [← pow_succ'] at h1
      simp only [ψ, ← Nat.add_assoc, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
      rw [pow_succ D s, ← mul_assoc, mul_comm _ D, hc₀, h1]
      have hc₀0 : c₀ ≠ 0 := fun h ↦ hne (r + s + 1) (by rw [h1, h, zero_mul])
      have := hne (r + s)
      field_simp
  have hsurj : ∀ a : GLCoord d k, ∃ r q, a * toGLCoord d k D ^ r = toGLCoord d k q :=
    fun a ↦ IsLocalization.Away.surj D a
  have hinj : Function.Injective (toGLCoord d k) :=
    IsLocalization.injective (GLCoord d k)
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show Matrix.genDet (Fin d) k ≠ 0 from Matrix.det_mvPolynomialX_ne_zero _ _))
  choose R Q hRQ using hsurj
  have heq : ∀ a r q, a * toGLCoord d k D ^ r = toGLCoord d k q → ψ (R a) (Q a) = ψ r q := by
    intro a r q h
    have h' : Q a * D ^ r = q * D ^ R a := hinj <| by
      simp only [map_mul, map_pow, ← hRQ a, ← h]
      ring
    rw [← hψ (R a) r, h', add_comm, hψ]
  let φ : GLCoord d k →ₗ[k] k :=
    { toFun := fun a ↦ ψ (R a) (Q a)
      map_add' := fun a b ↦ by
        rw [heq (a + b) (R a + R b) (Q a * D ^ R b + Q b * D ^ R a) (by
          simp only [map_add, map_mul, map_pow, ← hRQ]
          ring), map_add, hψ, add_comm (R a), hψ]
      map_smul' := fun t a ↦ by
        rw [heq (t • a) (R a) (t • Q a) (by rw [map_smul, smul_mul_assoc, hRQ]), map_smul,
          RingHom.id_apply] }
  refine ⟨φ, ?_, fun a ↦ ?_⟩
  · change ψ (R 1) (Q 1) = 1
    rw [heq 1 0 1 (by simp)]
    simp [ψ, fischerPairing_one]
  · set u := (Matrix.of c).det
    have hu : IsUnit (u ^ R a) := (isUnit_det_comatrix hc).pow _
    refine hu.mul_left_cancel ?_
    have hkey : ∀ z : GLCoord d k ⊗[k] H, ∀ w : MvPolynomial (Fin d × Fin d) k ⊗[k] H,
        z * ((toGLCoord d k D ^ R a) ⊗ₜ[k] (u ^ R a)) =
          Algebra.TensorProduct.map (toGLCoord d k) (AlgHom.id k H) w →
        u ^ R a * TensorProduct.lid k H (φ.rTensor H z) =
          TensorProduct.lid k H ((ψ (R a)).rTensor H w) := by
      intro z w hzw
      have h1 : ∀ z : GLCoord d k ⊗[k] H, u ^ R a * TensorProduct.lid k H (φ.rTensor H z) =
          TensorProduct.lid k H ((φ ∘ₗ LinearMap.mulRight k (((isUnit_toGLCoord_genDet
            (d := d) (k := k)).pow (R a)).unit⁻¹ : (GLCoord d k)ˣ).val).rTensor H
            (z * ((toGLCoord d k D ^ R a) ⊗ₜ[k] (u ^ R a)))) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul b h =>
          simp [mul_assoc, mul_comm h]
        | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]
      rw [h1, hzw]
      clear hzw
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul q h =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply]
        congr 1
        exact heq _ (R a) q (by rw [mul_assoc, IsUnit.val_inv_mul, mul_one])
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hkey (coordCoact hc a) (polyCoact k c (Q a)) (by
      rw [← coordCoact_toGLCoord hc, ← hRQ a, map_mul, map_pow, coordCoact_toGLCoord hc,
        polyCoact_genDet, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_pow])]
    simp only [ψ, φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.rTensor_smul,
      LinearMap.smul_apply, map_smul, LinearMap.flip_apply]
    rw [hD, contract_polyCoact c, ← hD]
    rw [smul_smul, mul_smul_comm, mul_one, smul_eq_mul]

end AffineGroup
