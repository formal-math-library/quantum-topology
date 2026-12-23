import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.ComplexTensor
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.Families
import Mathlib.LinearAlgebra.TensorProduct.Opposite

/-!
# The unitary similitude group of an algebra with involution

For a rational algebra `A` over `F₀` with an involution `★`: the group functor
`R ↦ {x ∈ (A ⊗ R)ˣ : x x★ ∈ (F₀ ⊗ R)ˣ}` and, for `J ∈ A ⊗ ℝ` with `J² = -1` and `J★ = -J`, the
homomorphism `h : 𝕊 → G_ℝ` with `h(a + b i) = a + b J` on the part cut out by an idempotent of
`F₀ ⊗ ℝ` and `h = 1` on the other part.
-/

open TensorProduct CategoryTheory ShimuraDatum

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

section Star

variable (A : Type) [Ring A] [StarRing A] [Algebra ℚ A]

/-- The involution `a ⊗ r ↦ a★ ⊗ r` of `A ⊗ R`. -/
def tensorStar {R : Type} [CommRing R] [Algebra ℚ R] (x : A ⊗[ℚ] R) : A ⊗[ℚ] R :=
  (Algebra.TensorProduct.opAlgEquiv ℚ ℚ A R (Algebra.TensorProduct.map
    (starRingEquiv : A ≃+* Aᵐᵒᵖ).toRingHom.toRatAlgHom (AlgEquiv.toOpposite ℚ R).toAlgHom x)).unop

variable {A} {R : Type} [CommRing R] [Algebra ℚ R]

/-- `tensorStar` on a pure tensor. -/
@[simp]
theorem tensorStar_tmul (a : A) (r : R) : tensorStar A (a ⊗ₜ[ℚ] r) = star a ⊗ₜ r := by
  simp [tensorStar]

/-- `tensorStar` is additive. -/
theorem tensorStar_add (x y : A ⊗[ℚ] R) :
    tensorStar A (x + y) = tensorStar A x + tensorStar A y := by
  simp [tensorStar]

/-- `tensorStar` reverses products. -/
theorem tensorStar_mul (x y : A ⊗[ℚ] R) :
    tensorStar A (x * y) = tensorStar A y * tensorStar A x := by
  simp [tensorStar]

/-- `tensorStar` preserves `0`. -/
theorem tensorStar_zero : tensorStar A (0 : A ⊗[ℚ] R) = 0 := by
  simp [tensorStar]

/-- `tensorStar` preserves `1`. -/
theorem tensorStar_one : tensorStar A (1 : A ⊗[ℚ] R) = 1 := by
  simp [tensorStar]

/-- `tensorStar` is natural in `R`. -/
theorem tensorStar_map {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (x : A ⊗[ℚ] R) :
    tensorStar A ((AlgebraFamily.tensor A).map f x) =
      (AlgebraFamily.tensor A).map f (tensorStar A x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, tensorStar_zero, tensorStar_zero, map_zero]
  | tmul a r => simp
  | add x y hx hy => rw [map_add, tensorStar_add, hx, hy, tensorStar_add, map_add]

end Star

section Similitudes

variable (F₀ A : Type) [Field F₀] [CharZero F₀] [Ring A] [StarRing A] [Algebra F₀ A] [Algebra ℚ A]

/-- The map `F₀ ⊗ R → A ⊗ R`. -/
def baseTensor (R : Type) [CommRing R] [Algebra ℚ R] : F₀ ⊗[ℚ] R →ₐ[ℚ] A ⊗[ℚ] R :=
  Algebra.TensorProduct.map (algebraMap F₀ A).toRatAlgHom (AlgHom.id ℚ R)

variable {F₀ A}

omit [StarRing A] in
/-- `baseTensor` on a pure tensor. -/
@[simp]
theorem baseTensor_tmul {R : Type} [CommRing R] [Algebra ℚ R] (x : F₀) (r : R) :
    baseTensor F₀ A R (x ⊗ₜ r) = algebraMap F₀ A x ⊗ₜ r :=
  Algebra.TensorProduct.map_tmul _ _ _ _

omit [StarRing A] in
/-- `F₀ ⊗ R` is central in `A ⊗ R`. -/
theorem baseTensor_commute {R : Type} [CommRing R] [Algebra ℚ R] (c : F₀ ⊗[ℚ] R) (x : A ⊗[ℚ] R) :
    Commute (baseTensor F₀ A R c) x := by
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left x
  | tmul f r =>
    induction x using TensorProduct.induction_on with
    | zero => exact Commute.zero_right _
    | tmul a s =>
      rw [baseTensor_tmul, Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.commutes, mul_comm r]
    | add y z hy hz => exact hy.add_right hz
  | add c d hc hd => rw [map_add]; exact hc.add_left hd

omit [StarRing A] in
/-- `baseTensor` is natural in `R`. -/
theorem baseTensor_map {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (c : F₀ ⊗[ℚ] R) :
    baseTensor F₀ A S ((AlgebraFamily.tensor F₀).map f c) =
      (AlgebraFamily.tensor A).map f (baseTensor F₀ A R c) := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The involution fixes `F₀ ⊗ R` when it fixes `F₀`. -/
theorem tensorStar_baseTensor (hF : ∀ x, star (algebraMap F₀ A x) = algebraMap F₀ A x) {R : Type}
    [CommRing R] [Algebra ℚ R] (c : F₀ ⊗[ℚ] R) :
    tensorStar A (baseTensor F₀ A R c) = baseTensor F₀ A R c := by
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero, tensorStar_zero]
  | tmul x r => simp [hF]
  | add x y hx hy => rw [map_add, tensorStar_add, hx, hy]

variable (F₀ A) in
/-- The unitary similitudes: the units `x` of `A ⊗ R` with `x x★` a unit of `F₀ ⊗ R`. -/
def similitudes (R : Type) [CommRing R] [Algebra ℚ R] : Submonoid (A ⊗[ℚ] R) where
  carrier := {x | IsUnit x ∧ ∃ c : (F₀ ⊗[ℚ] R)ˣ, x * tensorStar A x = baseTensor F₀ A R c}
  mul_mem' {x y} hx hy := by
    obtain ⟨hx, c, hc⟩ := hx
    obtain ⟨hy, d, hd⟩ := hy
    refine ⟨hx.mul hy, d * c, ?_⟩
    rw [tensorStar_mul, ← mul_assoc, mul_assoc x y, hd, ← (baseTensor_commute _ x).eq, mul_assoc,
      hc, Units.val_mul, map_mul]
  one_mem' := ⟨isUnit_one, 1, by rw [tensorStar_one, one_mul, Units.val_one, map_one]⟩

variable (F₀ A)

/-- Maps of algebras preserve unitary similitudes. -/
theorem map_mem_similitudes {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) :
    ∀ x ∈ similitudes F₀ A R, (AlgebraFamily.tensor A).map f x ∈ similitudes F₀ A S := by
  rintro x ⟨hu, c, hc⟩
  refine ⟨hu.map _, Units.map ((AlgebraFamily.tensor F₀).map f : F₀ ⊗[ℚ] R →* _) c, ?_⟩
  rw [tensorStar_map, ← map_mul, hc, ← baseTensor_map]
  rfl

/-- The inverse of a unitary similitude is one. -/
theorem similitudes_inv (R : CommAlgCat.{0} ℚ) : ∀ x ∈ similitudes F₀ A R,
    ∃ y ∈ similitudes F₀ A R, x * y = 1 ∧ y * x = 1 := by
  rintro _ ⟨⟨u, rfl⟩, c, hc⟩
  refine ⟨_, ⟨u⁻¹.isUnit, c⁻¹, ?_⟩, u.mul_inv, u.inv_mul⟩
  have h1 : (u⁻¹ : (A ⊗[ℚ] R)ˣ) * baseTensor F₀ A R c = tensorStar A (u : A ⊗[ℚ] R) := by
    rw [← hc, ← mul_assoc, Units.inv_mul, one_mul]
  have h2 : baseTensor F₀ A R c * baseTensor F₀ A R (c⁻¹ : (F₀ ⊗[ℚ] R)ˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h3 : tensorStar A (u : A ⊗[ℚ] R) * tensorStar A ((u⁻¹ : (A ⊗[ℚ] R)ˣ) : A ⊗[ℚ] R) = 1 := by
    rw [← tensorStar_mul, Units.inv_mul, tensorStar_one]
  rw [← h1, mul_assoc, (baseTensor_commute _ _).eq, ← mul_assoc] at h3
  have h4 := congrArg (· * baseTensor F₀ A R (c⁻¹ : (F₀ ⊗[ℚ] R)ˣ)) h3
  simpa only [mul_assoc, h2, mul_one, one_mul] using h4

/-- The unitary similitude group of `A` over `F₀`: `R ↦ {x ∈ (A ⊗ R)ˣ : x x★ ∈ (F₀ ⊗ R)ˣ}`. -/
def unitaryGroup : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (AlgebraFamily.tensor A).groupFunctor (fun R => similitudes F₀ A R)
    (map_mem_similitudes F₀ A)

/-- The points of `unitaryGroup`. -/
def unitaryGroupPoints (R : CommAlgCat.{0} ℚ) :
    (unitaryGroup F₀ A).obj R ≃* similitudes F₀ A R :=
  (AlgebraFamily.tensor A).groupFunctorPoints (map_mem_similitudes F₀ A)
    (similitudes_inv F₀ A) R

variable {F₀ A} {J : A ⊗[ℚ] ℝ} (hJ : J * J = -1) (hJs : tensorStar A J = -J) {e : F₀ ⊗[ℚ] ℝ}
  (he : e * e = e)

omit [StarRing A] in
include he in
/-- The image in `A ⊗ ℝ` of an idempotent of `F₀ ⊗ ℝ` is an idempotent. -/
theorem baseTensor_idempotent :
    baseTensor F₀ A ℝ e * baseTensor F₀ A ℝ e = baseTensor F₀ A ℝ e := by
  rw [← map_mul, he]

include hJs in
/-- The involution is complex conjugation on `a + b J`. -/
theorem tensorStar_complexHom (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℝ R] (w : ℂ ⊗[ℝ] R) :
    tensorStar A ((AlgebraFamily.tensor A).complexHom R J hJ w : A ⊗[ℚ] R) =
      (AlgebraFamily.tensor A).complexHom R J hJ (conjTensor R w) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; exact tensorStar_zero
  | tmul z r =>
    have h1 : ∀ t : R, tensorStar A ((AlgebraFamily.tensor A).scalar (.of ℚ R) t : A ⊗[ℚ] R) =
        (AlgebraFamily.tensor A).scalar (.of ℚ R) t := fun t =>
      (tensorStar_tmul (A := A) 1 t).trans (by rw [star_one]; rfl)
    have h2 : tensorStar A ((AlgebraFamily.tensor A).map (AlgebraFamily.realMap R) J : A ⊗[ℚ] R) =
        -(AlgebraFamily.tensor A).map (AlgebraFamily.realMap R) J :=
      (tensorStar_map (AlgebraFamily.realMap R) J).trans (by rw [hJs, map_neg])
    rw [conjTensor_tmul, AlgebraFamily.complexHom_tmul, AlgebraFamily.complexHom_tmul]
    refine (tensorStar_add _ _).trans ?_
    rw [h1]
    refine congrArg _ ((tensorStar_mul _ _).trans ?_)
    rw [h1, h2, Complex.conj_im, map_neg, neg_mul, map_neg, mul_neg, mul_neg,
      AlgebraFamily.scalar_comm]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, ← hx, ← hy]
    exact tensorStar_add _ _

include hJs in
/-- The homomorphism `a + b i ↦ a + b J`, on the part cut out by an idempotent of `F₀ ⊗ ℝ`, has
values in the unitary similitudes. -/
theorem torusHom_mem_similitudes
    (hF : ∀ x, star (algebraMap F₀ A x) = algebraMap F₀ A x) (R : Type) [CommRing R] [Algebra ℚ R]
    [Algebra ℝ R] (u : (ℂ ⊗[ℝ] R)ˣ) :
    (AlgebraFamily.tensor A).torusHom R J hJ (baseTensor F₀ A ℝ e) (baseTensor_idempotent he)
      (baseTensor_commute e J).eq u ∈ similitudes F₀ A R := by
  refine ⟨(Group.isUnit u).map _, ?_⟩
  obtain ⟨a, b, r, hu, hr⟩ := exists_re_im_unit u
  set e₀ : F₀ ⊗[ℚ] R := (AlgebraFamily.tensor F₀).map (AlgebraFamily.realMap R) e with he₀
  have he1 : e₀ * e₀ = e₀ := by rw [he₀, ← map_mul, he]
  set E : A ⊗[ℚ] R := baseTensor F₀ A R e₀ with hE
  have hE1 : E * E = E := by rw [hE, ← map_mul, he1]
  set C : ℂ ⊗[ℝ] R →+* A ⊗[ℚ] R := (AlgebraFamily.tensor A).complexHom R J hJ with hC
  have h1 : (AlgebraFamily.tensor A).torusHom R J hJ (baseTensor F₀ A ℝ e)
      (baseTensor_idempotent he) (baseTensor_commute e J).eq u = C u * E + (1 - E) := by
    have h3 : E = (AlgebraFamily.tensor A).map (AlgebraFamily.realMap R) (baseTensor F₀ A ℝ e) :=
      baseTensor_map (AlgebraFamily.realMap R) e
    rw [h3]
    rfl
  have h2 : tensorStar A (C u * E + (1 - E)) = E * C (conjTensor R u) + (1 - E) := by
    have h3 : tensorStar A (1 - E) = 1 - E := by
      rw [hE, ← map_one (baseTensor F₀ A R), ← map_sub, tensorStar_baseTensor hF]
    rw [tensorStar_add, h3, tensorStar_mul, hE, tensorStar_baseTensor hF,
      tensorStar_complexHom hJ hJs]
  have h4 : C u * C (conjTensor R u) = baseTensor F₀ A R (1 ⊗ₜ (r : R)) := by
    rw [← map_mul, hu, mul_conjTensor, hr, hC, AlgebraFamily.complexHom_tmul, baseTensor_tmul,
      map_one]
    simp only [Complex.one_re, Complex.one_im, map_one, map_zero, zero_mul, mul_zero, add_zero,
      one_mul]
    rfl
  refine ⟨partUnit (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] F₀ ⊗[ℚ] R) r) e₀ he1,
    ?_⟩
  change _ = baseTensor F₀ A R (1 ⊗ₜ (r : R) * e₀ + (1 - e₀))
  rw [map_add, map_mul, map_sub, map_one, ← hE, ← h4]
  refine (congrArg₂ (fun x y => x * tensorStar A y) h1 h1).trans ?_
  have h5 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE1, sub_self]
  have h6 : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE1, sub_self]
  have h7 : (1 - E) * (1 - E) = 1 - E := by rw [mul_sub, mul_one, h6, sub_zero]
  have h8 : C u * E * (E * C (conjTensor R u)) = C u * C (conjTensor R u) * E := by
    rw [mul_assoc, ← mul_assoc E, hE1, hE, (baseTensor_commute _ _).eq, mul_assoc]
  rw [h2, add_mul, mul_add, mul_add, h8, mul_assoc (C u) E, h5, mul_zero, add_zero,
    ← mul_assoc (1 - E), h6, zero_mul, zero_add, h7]

/-- The homomorphism `h : 𝕊 → G_ℝ` into the unitary similitude group with `h(a + b i) = a + b J` on
the part cut out by the idempotent `e` of `F₀ ⊗ ℝ`, and `h = 1` on the other part. -/
def unitaryHom (hF : ∀ x, star (algebraMap F₀ A x) = algebraMap F₀ A x) :
    DeligneHom (unitaryGroup F₀ A) :=
  (AlgebraFamily.tensor A).deligneHom J hJ (baseTensor F₀ A ℝ e) (baseTensor_idempotent he)
    (baseTensor_commute e J).eq (map_mem_similitudes F₀ A)
    (torusHom_mem_similitudes hJ hJs he hF)

/-- `unitaryHom` on real points. -/
theorem unitaryGroupPoints_unitaryHom (hF : ∀ x, star (algebraMap F₀ A x) = algebraMap F₀ A x)
    (z : ℂˣ) :
    (unitaryGroupPoints F₀ A (.of ℚ ℝ) ((unitaryHom hJ hJs he hF).toFun z) : A ⊗[ℚ] ℝ) =
      (1 ⊗ₜ (z : ℂ).re + J * 1 ⊗ₜ (z : ℂ).im) * baseTensor F₀ A ℝ e +
        (1 - baseTensor F₀ A ℝ e) :=
  (AlgebraFamily.tensor A).coe_deligneHom_toFun J hJ (baseTensor F₀ A ℝ e)
    (baseTensor_idempotent he) (baseTensor_commute e J).eq (map_mem_similitudes F₀ A)
    (torusHom_mem_similitudes hJ hJs he hF) z

end Similitudes

end ComplementaryLemmas.ShimuraClassical
