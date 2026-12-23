import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# A unipotent Galois representation with the Frobenius polynomials of the trivial one

Let `F` be a number field, `i` a square root of `-1` in its algebraic closure and `k` a field of
characteristic two. The absolute Galois group of `F` acts on `k²` by `σ ↦ [[1, a(σ)], [0, 1]]`,
where `a(σ)` is `0` or `1` as `σ` fixes `i` or not. This representation is unramified outside `2`,
and every element of the group has the same characteristic polynomial as the identity. If `-1` is
not a square in `F`, the representation is not trivial: it is a non-split extension of the trivial
character by itself.
-/

noncomputable section

open Polynomial NumberField IsDedekindDomain

namespace ComplementaryLemmas.UnipotentGaloisRep

section Field

variable (F : Type*) [Field F]

/-- A square root `i` of `-1` in the algebraic closure of `F`. -/
def imaginaryUnit : AlgebraicClosure F :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure F) two_pos).choose

theorem imaginaryUnit_sq : imaginaryUnit F ^ 2 = -1 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure F) two_pos).choose_spec

/-- `i` as an algebraic integer. -/
def imaginaryUnitInt : integralClosure ℤ (AlgebraicClosure F) :=
  ⟨imaginaryUnit F, X ^ 2 + 1, by monicity!, by simp [imaginaryUnit_sq]⟩

theorem neg_imaginaryUnit_ne [CharZero F] : -imaginaryUnit F ≠ imaginaryUnit F := by
  intro h
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap
    (algebraMap F (AlgebraicClosure F)).injective
  have h2 : (2 : AlgebraicClosure F) * imaginaryUnit F = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact two_ne_zero h0
  · have := imaginaryUnit_sq F
    rw [h0] at this
    norm_num at this

variable {F}

/-- An automorphism fixes `i` or changes its sign. -/
theorem apply_imaginaryUnit (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (imaginaryUnit F) = imaginaryUnit F ∨ σ (imaginaryUnit F) = -imaginaryUnit F :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, imaginaryUnit_sq, map_neg, map_one])

/-- If `-1` is not a square in `F`, then some automorphism moves `i`. -/
theorem exists_apply_imaginaryUnit_ne [CharZero F] (hF : ¬ IsSquare (-1 : F)) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (imaginaryUnit F) ≠ imaginaryUnit F := by
  by_contra! h
  obtain ⟨q, hq⟩ := (IntermediateField.mem_bot (F := F)).1
    ((InfiniteGalois.mem_bot_iff_fixed (k := F) (imaginaryUnit F)).2 h)
  have h1 : algebraMap F (AlgebraicClosure F) (q ^ 2) = algebraMap F (AlgebraicClosure F) (-1) := by
    rw [map_pow, hq, imaginaryUnit_sq, map_neg, map_one]
  exact hF ⟨q, by rw [← sq, (algebraMap F (AlgebraicClosure F)).injective h1]⟩

variable (k : Type*) [Field k] [CharP k 2]

/-- The unipotent matrix `[[1, 1], [0, 1]]`, of order two in characteristic two. -/
def shear : GL (Fin 2) k where
  val := !![1, 1; 0, 1]
  inv := !![1, 1; 0, 1]
  val_inv := by
    have h2 : (1 : k) + 1 = 0 := CharTwo.add_self_eq_zero 1
    simp [Matrix.one_fin_two, h2]
  inv_val := by
    have h2 : (1 : k) + 1 = 0 := CharTwo.add_self_eq_zero 1
    simp [Matrix.one_fin_two, h2]

theorem shear_mul_self : shear k * shear k = 1 := by
  have h2 : (1 : k) + 1 = 0 := CharTwo.add_self_eq_zero 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, h2]

theorem shear_ne_one : shear k ≠ 1 := fun h => by
  have h01 := congrArg (fun g : GL (Fin 2) k => (g : Matrix (Fin 2) (Fin 2) k) 0 1) h
  simp [shear] at h01

variable [CharZero F]

open Classical in
variable (F) in
/-- `σ ↦ [[1, a(σ)], [0, 1]]`, with `a(σ) = 0` if `σ` fixes `i` and `a(σ) = 1` if it does not. -/
def rep : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) k where
  toFun σ := if σ (imaginaryUnit F) = imaginaryUnit F then 1 else shear k
  map_one' := if_pos rfl
  map_mul' σ τ := by
    have hne := neg_imaginaryUnit_ne F
    rcases apply_imaginaryUnit σ with h1 | h1 <;> rcases apply_imaginaryUnit τ with h2 | h2 <;>
      simp [AlgEquiv.mul_apply, h1, h2, hne, shear_mul_self]

variable {k} {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F}

theorem rep_of_eq (h : σ (imaginaryUnit F) = imaginaryUnit F) : rep F k σ = 1 :=
  if_pos h

theorem rep_of_ne (h : σ (imaginaryUnit F) ≠ imaginaryUnit F) : rep F k σ = shear k :=
  if_neg h

variable (k) in
/-- The representation is not trivial if `-1` is not a square in `F`. -/
theorem exists_rep_eq_shear (hF : ¬ IsSquare (-1 : F)) : ∃ σ, rep F k σ = shear k :=
  (exists_apply_imaginaryUnit_ne hF).imp fun _ h => rep_of_ne h

variable (k) (σ) in
/-- The values are upper unitriangular. -/
theorem rep_apply_eq : ∃ a : k, (rep F k σ : Matrix (Fin 2) (Fin 2) k) = !![1, a; 0, 1] := by
  by_cases h : σ (imaginaryUnit F) = imaginaryUnit F
  · exact ⟨0, by rw [rep_of_eq h, Units.val_one, Matrix.one_fin_two]⟩
  · exact ⟨1, by rw [rep_of_ne h]; rfl⟩

variable (k σ) in
/-- Every element has the characteristic polynomial `(X - 1)²`. -/
theorem charpoly_rep : (rep F k σ : Matrix (Fin 2) (Fin 2) k).charpoly = (X - 1) ^ 2 := by
  obtain ⟨a, ha⟩ := rep_apply_eq (k := k) (σ := σ)
  rw [ha, Matrix.charpoly, Matrix.det_fin_two]
  simp [sq]

variable (F k) in
/-- The representation is continuous: it is trivial on the automorphisms fixing `F(i)`. -/
theorem isOpen_ker_rep :
    IsOpen ((rep F k).ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
  have hint : IsIntegral F (imaginaryUnit F) := IsIntegral.tower_top (imaginaryUnitInt F).2
  have : FiniteDimensional F (IntermediateField.adjoin F {imaginaryUnit F}) :=
    IntermediateField.adjoin.finiteDimensional hint
  exact Subgroup.isOpen_mono (fun σ hσ => rep_of_eq
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ (imaginaryUnit F)
      (IntermediateField.mem_adjoin_simple_self F (imaginaryUnit F))))
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin F {imaginaryUnit F}))

/-- The representation is unramified at the primes that do not contain `2`: there `i` and `-i`
have different residues. -/
theorem rep_eq_one_of_mem_inertia {Q : Ideal (integralClosure ℤ (AlgebraicClosure F))}
    (h2 : (2 : integralClosure ℤ (AlgebraicClosure F)) ∉ Q)
    (hσ : ∀ x y : integralClosure ℤ (AlgebraicClosure F), σ x = y → y - x ∈ Q) :
    rep F k σ = 1 := by
  refine rep_of_eq ((apply_imaginaryUnit σ).resolve_right fun h => ?_)
  have hmem := hσ (imaginaryUnitInt F) (-imaginaryUnitInt F) h
  have hsq : imaginaryUnitInt F ^ 2 = -1 := Subtype.ext (imaginaryUnit_sq F)
  refine h2 ?_
  convert Q.mul_mem_left (imaginaryUnitInt F) hmem using 1
  linear_combination 2 * hsq

end Field

section NumberField

variable (F : Type*) [Field F] [NumberField F]

/-- The places of `F` above `2`. -/
def placesAboveTwo : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {(2 : 𝓞 F)})
    fun h => two_ne_zero (Ideal.span_singleton_eq_bot.mp h)).toFinset

variable {F} {v : HeightOneSpectrum (𝓞 F)}

theorem two_notMem_asIdeal (hv : v ∉ placesAboveTwo F) : (2 : 𝓞 F) ∉ v.asIdeal := fun h =>
  hv (by simpa [placesAboveTwo] using Ideal.dvd_span_singleton.mpr h)

/-- A prime of the integral closure of `ℤ` above a place of `F` that is not above `2` does not
contain `2`. -/
theorem two_notMem_of_lies_over (hv : v ∉ placesAboveTwo F)
    {Q : Ideal (integralClosure ℤ (AlgebraicClosure F))}
    (hQv : ∀ (a : 𝓞 F) (y : integralClosure ℤ (AlgebraicClosure F)),
      (y : AlgebraicClosure F) = algebraMap F _ a → (y ∈ Q ↔ a ∈ v.asIdeal)) :
    (2 : integralClosure ℤ (AlgebraicClosure F)) ∉ Q := fun h =>
  two_notMem_asIdeal hv ((hQv 2 2 (by
    rw [show ((2 : 𝓞 F) : F) = 2 from map_ofNat (algebraMap (𝓞 F) F) 2, map_ofNat]
    exact map_ofNat (integralClosure ℤ (AlgebraicClosure F)).val 2)).mp h)

variable (k : Type*) [Field k] [CharP k 2] in
/-- The norm of a place of `F` that is not above `2` is odd. -/
theorem natCast_card_eq_one (hv : v ∉ placesAboveTwo F) :
    (Nat.card (𝓞 F ⧸ v.asIdeal) : k) = 1 := by
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  rw [CharTwo.natCast_eq_ite, if_neg]
  intro heven
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 heven.two_dvd
  have hprime := v.isPrime
  have h2x : (2 : 𝓞 F ⧸ v.asIdeal) * x = 0 := by
    rw [← Nat.cast_two, ← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  rcases mul_eq_zero.1 h2x with h0 | h0
  · exact two_notMem_asIdeal hv (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  · rw [h0, addOrderOf_zero] at hx
    exact absurd hx (by decide)

end NumberField

end ComplementaryLemmas.UnipotentGaloisRep
