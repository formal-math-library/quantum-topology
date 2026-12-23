/-
The points of a commutative Frobenius algebra are its characters.
-/
import Canon.Frobenius.OpenClosed.BoundaryTheory
import Canon.Lemmas.RepresentationTheory.PrimitiveIdempotentSum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# The points of a commutative Frobenius algebra

Over an algebraically closed field the primitive idempotents of a commutative Frobenius algebra
correspond to its characters, whether or not the algebra is semisimple.

## Main statements

* `Checks.FrobeniusPoints.exists_isIdempotentElem_of_ne`
* `Checks.FrobeniusPoints.exists_algHom_eq_one`
* `Checks.FrobeniusPoints.exists_points_equiv_algHom`
-/

namespace Checks.FrobeniusPoints

variable {k : Type*} [Field k]

/-- Two characters of a finite-dimensional commutative algebra that differ are told apart by an
idempotent. -/
theorem exists_isIdempotentElem_of_ne {A : Type*} [CommRing A] [Algebra k A] [Module.Finite k A]
    {χ ψ : A →ₐ[k] k} (h : χ ≠ ψ) : ∃ f : A, IsIdempotentElem f ∧ χ f = 1 ∧ ψ f = 0 := by
  have : IsArtinianRing A := .of_finite k A
  let x : PrimeSpectrum A := ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩
  let y : PrimeSpectrum A := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  have hxy : y ≠ x := fun hyx => h <| AlgHom.ext fun a => by
    have ha : a - algebraMap k A (ψ a) ∈ RingHom.ker ψ := by simp [RingHom.mem_ker]
    have hk : RingHom.ker ψ = RingHom.ker χ := congrArg PrimeSpectrum.asIdeal hyx
    rw [hk, RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at ha
    exact ha
  obtain ⟨f, hf, hfx⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (isClopen_discrete {x})
  have h1 : χ f ≠ 0 := fun h0 =>
    (hfx ▸ Set.mem_singleton x : x ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A))) h0
  refine ⟨f, hf, (IsIdempotentElem.iff_eq_zero_or_one.1 (hf.map χ)).resolve_left h1, ?_⟩
  by_contra h0
  exact hxy (hfx.symm ▸ h0 : y ∈ ({x} : Set (PrimeSpectrum A)))

/-- Two characters that do not vanish on the same primitive idempotent are equal. -/
theorem eq_of_isPrimitiveIdempotentElem {A : Type*} [CommRing A] [Algebra k A] [Module.Finite k A]
    {e : A} (he : IsPrimitiveIdempotentElem e) {χ ψ : A →ₐ[k] k} (hχ : χ e = 1) (hψ : ψ e = 1) :
    χ = ψ := by
  by_contra h
  obtain ⟨f, hf, h1, h0⟩ := exists_isIdempotentElem_of_ne h
  rcases he.eq_zero_or_eq_zero (e * f) (e * (1 - f)) (he.isIdempotentElem.mul hf)
    (he.isIdempotentElem.mul hf.one_sub)
    (by linear_combination -(e * e) * hf.eq) (by linear_combination -(e * e) * hf.eq)
    (by ring) with h2 | h2
  · simpa [hχ, h1] using congrArg χ h2
  · simpa [hψ, h0] using congrArg ψ h2

/-- Over an algebraically closed field some character is `1` on a given idempotent other than
zero. -/
theorem exists_algHom_eq_one [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A]
    [Module.Finite k A] {e : A} (he : IsIdempotentElem e) (h0 : e ≠ 0) :
    ∃ χ : A →ₐ[k] k, χ e = 1 := by
  have hu : ¬IsUnit (1 - e) := fun hu => h0 <| hu.mul_left_cancel <| by
    rw [mul_zero, sub_mul, one_mul, he.eq, sub_self]
  obtain ⟨m, hm, hem⟩ := exists_max_ideal_of_mem_nonunits hu
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  refine ⟨(IsAlgClosed.lift : A ⧸ m →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m), ?_⟩
  have h1 : Ideal.Quotient.mkₐ k m e = 1 := by
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← map_one (Ideal.Quotient.mkₐ k m), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hem
  rw [AlgHom.comp_apply, h1, map_one]

/-- The primitive idempotents correspond to the characters: each character is `1` on its own
idempotent and `0` on the others. -/
theorem exists_points_equiv_algHom [IsAlgClosed k] (C : CommFrobeniusAlgebra k) :
    ∃ p : C.Points ≃ (C →ₐ[k] k), (∀ e, p e (e : C) = 1) ∧
      ∀ e f, e ≠ f → p e (f : C) = 0 := by
  have := C.isFrobeniusForm.finite
  choose p hp using fun e : C.Points =>
    exists_algHom_eq_one (k := k) e.2.isIdempotentElem e.2.ne_zero
  have horth (e f : C.Points) (h : e ≠ f) : p e (f : C) = 0 := by
    simpa [hp] using congrArg (p e) (CommFrobeniusAlgebra.Points.mul_eq_zero h)
  refine ⟨Equiv.ofBijective p ⟨fun e f h => ?_, fun χ => ?_⟩, hp, horth⟩
  · by_contra hne
    exact one_ne_zero ((hp f).symm.trans (h ▸ horth e f hne))
  · obtain ⟨_, hsum⟩ := IsPrimitiveIdempotentElem.exists_fintype_sum_eq_one k
      (fun a b : C => mul_comm a b)
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := fun e : C.Points => χ (e : C))
      (by rw [← map_sum, hsum, map_one]; exact one_ne_zero)
    exact ⟨e, eq_of_isPrimitiveIdempotentElem e.2 (hp e)
      ((IsIdempotentElem.iff_eq_zero_or_one.1 (e.2.isIdempotentElem.map χ)).resolve_left he)⟩

end Checks.FrobeniusPoints
