/-
The functions on the complement of a hyperplane section.
-/
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Dehomogenisation

For an element `f` of degree one of a graded ring `A` the fractions of degree zero with powers of
`f` as denominators are the quotient of `A` by `f - 1`.

## Main definitions

* `ComplementaryLemmas.ProjectiveScheme.awayEquiv`.
-/

open DirectSum HomogeneousLocalization

noncomputable section

namespace ComplementaryLemmas.ProjectiveScheme

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] {f : A} (hf : f ∈ 𝒜 1)

theorem mk_eq_one (f : A) : Ideal.Quotient.mk (Ideal.span {f - 1}) f = 1 := by
  rw [(Ideal.Quotient.mk_eq_mk_iff_sub_mem f 1).2 (Ideal.mem_span_singleton_self _), map_one]

/-- A fraction of degree zero goes to the class of its numerator. -/
def awayToQuotient (f : A) : Away 𝒜 f →+* A ⧸ Ideal.span {f - 1} :=
  (IsLocalization.Away.lift (S := Localization.Away f) f (g := Ideal.Quotient.mk _)
    ((mk_eq_one f).symm ▸ isUnit_one)).comp (algebraMap (Away 𝒜 f) (Localization.Away f))

theorem awayToQuotient_mk (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • 1)) :
    awayToQuotient 𝒜 f (Away.mk 𝒜 hf n a ha) = Ideal.Quotient.mk _ a := by
  have h : (Away.mk 𝒜 hf n a ha).val * algebraMap A _ (f ^ n) = algebraMap A _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_spec]
  have h1 := congrArg (IsLocalization.Away.lift (S := Localization.Away f) f
    (g := Ideal.Quotient.mk (Ideal.span {f - 1})) ((mk_eq_one f).symm ▸ isUnit_one)) h
  have h2 : Ideal.Quotient.mk (Ideal.span {f - 1}) (f ^ n) = 1 := by
    rw [map_pow, mk_eq_one, one_pow]
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, h2, mul_one] at h1
  exact h1

/-- A sum of homogeneous elements `aₙ` goes to the sum of the fractions `aₙ / fⁿ`. -/
def dehomogenise : A →+ Away 𝒜 f :=
  (DirectSum.toAddMonoid (β := fun n => 𝒜 n)
    fun n => AddMonoidHom.mk' (fun a => Away.mk 𝒜 hf n a.1 (by simp)) fun a b => by
      refine HomogeneousLocalization.val_injective _ ?_
      rw [HomogeneousLocalization.val_add]
      simp [Localization.add_mk_self]).comp
    (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

theorem dehomogenise_of_mem {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    dehomogenise 𝒜 hf a = Away.mk 𝒜 hf n a (by simpa using ha) := by
  simp [dehomogenise, DirectSum.decompose_of_mem 𝒜 ha]

/-- It does not distinguish `f` from `1`. -/
theorem dehomogenise_mul (a : A) : dehomogenise 𝒜 hf ((f - 1) * a) = 0 := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [mul_zero, map_zero]
  | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | @homogeneous n a =>
    have h : f * a ∈ 𝒜 (n + 1) := add_comm 1 n ▸ SetLike.mul_mem_graded hf a.2
    rw [sub_mul, one_mul, map_sub, dehomogenise_of_mem 𝒜 hf h, dehomogenise_of_mem 𝒜 hf a.2,
      sub_eq_zero]
    refine HomogeneousLocalization.val_injective _ ?_
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩

include hf in
/-- **Dehomogenisation is an isomorphism.** -/
theorem bijective_awayToQuotient : Function.Bijective (awayToQuotient 𝒜 f) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf x
    rw [awayToQuotient_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨b, hb⟩ := hx
    have ha' : a ∈ 𝒜 n := by simpa using ha
    rw [← dehomogenise_of_mem 𝒜 hf ha', hb, dehomogenise_mul]
  · intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
    | @homogeneous n a => exact ⟨Away.mk 𝒜 hf n a.1 (by simp), awayToQuotient_mk 𝒜 hf n a.1 _⟩

/-- The functions on the complement of the hyperplane section `f = 0`. -/
def awayEquiv : Away 𝒜 f ≃+* A ⧸ Ideal.span {f - 1} :=
  RingEquiv.ofBijective _ (bijective_awayToQuotient 𝒜 hf)

end ComplementaryLemmas.ProjectiveScheme
