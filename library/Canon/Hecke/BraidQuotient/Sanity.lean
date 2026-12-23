import Canon.Hecke.BraidQuotient
import Canon.Lemmas.Hecke.SkeinBridge
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Lemmas.Homfly.BraidQuot
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.ExponentSum
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Tests for the Hecke algebra as a quotient of the algebra of braids

The relation of the source at a generator and at a crossing inside a braid; the universal
property, which says that nothing else is divided out; spanning by braids; the quadratic
relation `(σ_i - A) (σ_i + A⁻³) = 0` and the isomorphism with the Iwahori–Hecke algebra of
parameter `q = A⁴`; the dimension `n !`; the one-dimensional representations; the group algebra
of the symmetric group at `A = 1`; the cases of at most one strand and of `A = 0`; the comparison
with the library's older presentation of the same algebra.
-/

namespace Hecke.BraidQuotientSanity

open Braid.BraidGroup

/-- The relation of the source holds for the classes of each Artin generator and its inverse. -/
theorem skein (A : ℂ) {n : ℕ} (i : Fin (n - 1)) :
    A • BraidQuotient.ofBraid A (σ i) - A⁻¹ • BraidQuotient.ofBraid A (σ i)⁻¹ =
      (A ^ 2 - A⁻¹ ^ 2) • (1 : BraidQuotient A n) :=
  Homfly.SkeinAlgebra.ofBraid_skein A (A ^ 2 - A⁻¹ ^ 2) i

/-- The relation holds at every crossing inside every braid: the braids `β σ_i γ`, `β σ_i⁻¹ γ`
and `β γ` are related as positive crossing, reversed crossing and uncrossed strands. -/
theorem skein_at_crossing (A : ℂ) {n : ℕ} (β γ : Braid.BraidGroup n) (i : Fin (n - 1)) :
    A • BraidQuotient.ofBraid A (β * σ i * γ) -
        A⁻¹ • BraidQuotient.ofBraid A (β * (σ i)⁻¹ * γ) =
      (A ^ 2 - A⁻¹ ^ 2) • BraidQuotient.ofBraid A (β * γ) :=
  Homfly.braidClass_skein_mul A (A ^ 2 - A⁻¹ ^ 2) (Homfly.skeinRel ℂ A (A ^ 2 - A⁻¹ ^ 2) n)
    (Homfly.SkeinAlgebra.skeinRel_σ A (A ^ 2 - A⁻¹ ^ 2)) β γ i

/-- The classes of braids span the algebra. -/
theorem span_braids (A : ℂ) (n : ℕ) :
    Submodule.span ℂ (Set.range (BraidQuotient.ofBraid A :
      Braid.BraidGroup n → BraidQuotient A n)) = ⊤ :=
  Homfly.span_range_braidClass (Homfly.skeinRel ℂ A (A ^ 2 - A⁻¹ ^ 2) n)

/-- The universal property of the quotient: a homomorphism from the braid group to the
multiplicative monoid of a complex algebra whose values on the Artin generators satisfy the
relation of the source extends in exactly one way to an algebra map. -/
theorem existsUnique_lift (A : ℂ) {n : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (f : Braid.BraidGroup n →* R)
    (hf : ∀ i : Fin (n - 1), A • f (σ i) - A⁻¹ • f (σ i)⁻¹ = (A ^ 2 - A⁻¹ ^ 2) • (1 : R)) :
    ∃! F : BraidQuotient A n →ₐ[ℂ] R, ∀ β, F (BraidQuotient.ofBraid A β) = f β :=
  ⟨Homfly.SkeinAlgebra.lift A (A ^ 2 - A⁻¹ ^ 2) f hf,
    fun β => Homfly.SkeinAlgebra.lift_ofBraid A (A ^ 2 - A⁻¹ ^ 2) f hf β,
    fun _ hG => Homfly.SkeinAlgebra.algHom_ext A (A ^ 2 - A⁻¹ ^ 2) fun i =>
      (hG (σ i)).trans (Homfly.SkeinAlgebra.lift_ofBraid A (A ^ 2 - A⁻¹ ^ 2) f hf (σ i)).symm⟩

/-- The relation in the universal property is needed: every algebra map out of the algebra
sends the classes of the generators to elements that satisfy it. -/
theorem skein_of_algHom (A : ℂ) {n : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (F : BraidQuotient A n →ₐ[ℂ] R) (i : Fin (n - 1)) :
    A • F (BraidQuotient.ofBraid A (σ i)) - A⁻¹ • F (BraidQuotient.ofBraid A (σ i)⁻¹) =
      (A ^ 2 - A⁻¹ ^ 2) • (1 : R) := by
  have h := congrArg F (skein A i)
  rwa [map_sub, map_smul, map_smul, map_smul, map_one] at h

/-- For `A ≠ 0` the class of a generator satisfies the quadratic relation
`(σ_i - A) (σ_i + A⁻³) = 0`. -/
theorem generator_quadratic (A : ℂ) (hA : A ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    (BraidQuotient.ofBraid A (σ i) - A • (1 : BraidQuotient A n)) *
      (BraidQuotient.ofBraid A (σ i) + A⁻¹ ^ 3 • (1 : BraidQuotient A n)) = 0 := by
  have h : BraidQuotient.ofBraid A (σ i) * BraidQuotient.ofBraid A (σ i) =
      ((A ^ 2 - A⁻¹ ^ 2) * A⁻¹) • BraidQuotient.ofBraid A (σ i) +
        (A⁻¹ * A⁻¹) • (1 : BraidQuotient A n) :=
    Homfly.SkeinAlgebra.ofBraid_σ_mul_self A (A ^ 2 - A⁻¹ ^ 2) hA i
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  match_scalars <;> field_simp <;> ring

/-- For `A ≠ 0` the class of the inverse of a generator is `A² σ_i - (A³ - A⁻¹)`. -/
theorem generator_inv (A : ℂ) (hA : A ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    BraidQuotient.ofBraid A (σ i)⁻¹ =
      A ^ 2 • BraidQuotient.ofBraid A (σ i) - (A ^ 3 - A⁻¹) • (1 : BraidQuotient A n) := by
  have h := congrArg (fun y => A • y) (skein A i)
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ hA, one_smul] at h
  have h2 : BraidQuotient.ofBraid A (σ i)⁻¹ = (A * A) • BraidQuotient.ofBraid A (σ i) -
      (A * (A ^ 2 - A⁻¹ ^ 2)) • (1 : BraidQuotient A n) := by
    rw [← h]
    abel
  rw [h2]
  match_scalars <;> field_simp

/-- For `A ≠ 0` the algebra on `n` strands has dimension `n !`. -/
theorem finrank_eq_factorial (A : ℂ) (hA : A ≠ 0) (n : ℕ) :
    Module.finrank ℂ (BraidQuotient A n) = n.factorial :=
  Homfly.SkeinAlgebra.finrank_eq_factorial A (A ^ 2 - A⁻¹ ^ 2) hA n

/-- For `A ≠ 0` the algebra is the Iwahori–Hecke algebra of parameter `q = A⁴`, whose
generators satisfy `T_i² = (q - 1) T_i + q`; the generator `T_i` is `A³` times the class of
`σ_i`. -/
theorem exists_algEquiv_iwahoriHecke (A : ℂ) (hA : A ≠ 0) (n : ℕ) :
    ∃ e : HeckeAlgebraB ℂ (A ^ 4 - 1) (A ^ 4) n ≃ₐ[ℂ] BraidQuotient A n,
      ∀ i : Fin (n - 1), e (HeckeAlgebraB.T (A ^ 4 - 1) (A ^ 4) i) =
        A ^ 3 • BraidQuotient.ofBraid A (σ i) :=
  ⟨Homfly.SkeinAlgebra.heckeEquiv A (A ^ 2 - A⁻¹ ^ 2) hA (A ^ 3) (pow_ne_zero 3 hA)
      (A ^ 4 - 1) (A ^ 4) (by field_simp) (by ring) n,
    fun i => Homfly.SkeinAlgebra.heckeEquiv_T A (A ^ 2 - A⁻¹ ^ 2) hA (A ^ 3) (pow_ne_zero 3 hA)
      (A ^ 4 - 1) (A ^ 4) (by field_simp) (by ring) i⟩

/-- For `A ≠ 0` there is a one-dimensional representation in which every generator acts by
`A`. -/
theorem exists_character (A : ℂ) (hA : A ≠ 0) (n : ℕ) :
    ∃ χ : BraidQuotient A n →ₐ[ℂ] ℂ, ∀ i : Fin (n - 1),
      χ (BraidQuotient.ofBraid A (σ i)) = A := by
  refine ⟨Homfly.SkeinAlgebra.lift A (A ^ 2 - A⁻¹ ^ 2) (Homfly.scalarHom n A hA) fun i => ?_,
    fun i => ?_⟩
  · rw [Homfly.scalarHom_σ, Homfly.scalarHom_σ_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  · exact (Homfly.SkeinAlgebra.lift_ofBraid A (A ^ 2 - A⁻¹ ^ 2) _ _ (σ i)).trans
      (Homfly.scalarHom_σ A hA i)

/-- For `A ≠ 0` there is a one-dimensional representation in which every generator acts by
`-A⁻³`. -/
theorem exists_character_neg (A : ℂ) (hA : A ≠ 0) (n : ℕ) :
    ∃ χ : BraidQuotient A n →ₐ[ℂ] ℂ, ∀ i : Fin (n - 1),
      χ (BraidQuotient.ofBraid A (σ i)) = -A⁻¹ ^ 3 := by
  have h0 : -A⁻¹ ^ 3 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 3 (inv_ne_zero hA))
  refine ⟨Homfly.SkeinAlgebra.lift A (A ^ 2 - A⁻¹ ^ 2) (Homfly.scalarHom n (-A⁻¹ ^ 3) h0)
    fun i => ?_, fun i => ?_⟩
  · rw [Homfly.scalarHom_σ, Homfly.scalarHom_σ_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · exact (Homfly.SkeinAlgebra.lift_ofBraid A (A ^ 2 - A⁻¹ ^ 2) _ _ (σ i)).trans
      (Homfly.scalarHom_σ (-A⁻¹ ^ 3) h0 i)

/-- For `A ≠ 0` a generator acts in a one-dimensional representation by `A` or by `-A⁻³`. -/
theorem character_value (A : ℂ) (hA : A ≠ 0) {n : ℕ} (χ : BraidQuotient A n →ₐ[ℂ] ℂ)
    (i : Fin (n - 1)) :
    χ (BraidQuotient.ofBraid A (σ i)) = A ∨ χ (BraidQuotient.ofBraid A (σ i)) = -A⁻¹ ^ 3 := by
  have h := congrArg χ (generator_quadratic A hA i)
  rw [map_mul, map_sub, map_add, map_smul, map_smul, map_one, map_zero, smul_eq_mul, mul_one,
    smul_eq_mul, mul_one, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h
  exact h

/-- For `A = 2` no one-dimensional representation sends a generator to `1`. -/
theorem not_exists_character_one :
    ¬ ∃ χ : BraidQuotient 2 2 →ₐ[ℂ] ℂ,
      χ (BraidQuotient.ofBraid 2 (σ (0 : Fin (2 - 1)))) = 1 := by
  rintro ⟨χ, hχ⟩
  rcases character_value 2 two_ne_zero χ 0 with h | h <;> rw [hχ] at h <;> norm_num at h

/-- For `A ≠ 0` with `A⁴ ≠ -1` the class of a generator is not a scalar: its two
one-dimensional representations take different values on it. -/
theorem generator_ne_scalar (A : ℂ) (hA : A ≠ 0) (hA4 : A ^ 4 ≠ -1) (c : ℂ) :
    BraidQuotient.ofBraid A (σ (0 : Fin (2 - 1))) ≠ algebraMap ℂ (BraidQuotient A 2) c := by
  intro h
  obtain ⟨χ, hχ⟩ := exists_character A hA 2
  obtain ⟨χ', hχ'⟩ := exists_character_neg A hA 2
  have h1 := congrArg χ h
  have h2 := congrArg χ' h
  rw [hχ 0, AlgHom.commutes] at h1
  rw [hχ' 0, AlgHom.commutes] at h2
  apply hA4
  have h3 : A = -A⁻¹ ^ 3 := h1.trans h2.symm
  field_simp at h3
  linear_combination h3

/-- For `A ≠ 0` the two Artin generators on three strands have different classes. -/
theorem generator_zero_ne_generator_one (A : ℂ) (hA : A ≠ 0) :
    BraidQuotient.ofBraid A (σ (0 : Fin (3 - 1))) ≠
      (BraidQuotient.ofBraid A (σ (1 : Fin (3 - 1))) : BraidQuotient A 3) :=
  Homfly.SkeinAlgebra.ofBraid_σ_zero_ne_σ_one A (A ^ 2 - A⁻¹ ^ 2) hA

/-- On at most one strand the algebra is the field of complex numbers. -/
theorem bijective_algebraMap_of_le_one (A : ℂ) {n : ℕ} (hn : n ≤ 1) :
    Function.Bijective (algebraMap ℂ (BraidQuotient A n)) := by
  have hsub : Subsingleton (Braid.BraidGroup n) := subsingleton_of_le_one hn
  obtain ⟨χ, hχ, -⟩ := existsUnique_lift A (1 : Braid.BraidGroup n →* ℂ)
    fun i => absurd i.isLt (by omega)
  constructor
  · intro a b hab
    have := congrArg χ hab
    simpa using this
  · intro y
    have hy : y ∈ Submodule.span ℂ (Set.range (BraidQuotient.ofBraid A :
        Braid.BraidGroup n → BraidQuotient A n)) := by
      rw [span_braids]
      exact Submodule.mem_top
    have hrange : Set.range (BraidQuotient.ofBraid A :
        Braid.BraidGroup n → BraidQuotient A n) = {1} := by
      ext z
      constructor
      · rintro ⟨β, rfl⟩
        rw [Subsingleton.elim β 1, map_one]
        rfl
      · rintro rfl
        exact ⟨1, map_one _⟩
    rw [hrange, Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]⟩

/-- For `A = 1` the relation reads `σ_i = σ_i⁻¹` and the algebra is the group algebra of the
symmetric group: the class of a braid corresponds to its permutation. -/
theorem exists_algEquiv_perm (n : ℕ) :
    ∃ e : BraidQuotient 1 n ≃ₐ[ℂ] MonoidAlgebra ℂ (Equiv.Perm (Fin n)),
      ∀ β : Braid.BraidGroup n, e (BraidQuotient.ofBraid 1 β) =
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (toPerm n β) := by
  obtain ⟨F, hF, -⟩ := existsUnique_lift 1
    ((MonoidAlgebra.of ℂ (Equiv.Perm (Fin n))).comp (toPerm n)) fun i => by
      have hinv : toPerm n (σ i)⁻¹ = toPerm n (σ i) := by
        rw [map_inv, toPerm_σ, adjSwap, Equiv.swap_inv]
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hinv]
      simp
  have hsurj : Function.Surjective F := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of g =>
      obtain ⟨β, rfl⟩ := toPerm_surjective n g
      exact ⟨BraidQuotient.ofBraid 1 β, hF β⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add F a' b'⟩
    | smul c a ha =>
      obtain ⟨a', rfl⟩ := ha
      exact ⟨c • a', map_smul F c a'⟩
  have hrank : Module.finrank ℂ (BraidQuotient 1 n) =
      Module.finrank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) := by
    rw [finrank_eq_factorial 1 one_ne_zero n,
      Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℂ),
      Fintype.card_perm, Fintype.card_fin]
  have hfin : Module.Finite ℂ (BraidQuotient 1 n) :=
    Module.finite_of_finrank_pos (by
      rw [finrank_eq_factorial 1 one_ne_zero n]
      exact Nat.factorial_pos n)
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) hrank).2 hsurj
  exact ⟨AlgEquiv.ofBijective F ⟨hinj, hsurj⟩, hF⟩

/-- For `A = 1` the two generators on three strands do not commute. -/
theorem not_commute_three_strands :
    BraidQuotient.ofBraid 1 (σ (0 : Fin (3 - 1))) *
        BraidQuotient.ofBraid 1 (σ (1 : Fin (3 - 1))) ≠
      (BraidQuotient.ofBraid 1 (σ (1 : Fin (3 - 1))) *
        BraidQuotient.ofBraid 1 (σ (0 : Fin (3 - 1))) : BraidQuotient 1 3) := by
  intro h
  obtain ⟨e, he⟩ := exists_algEquiv_perm 3
  rw [← map_mul, ← map_mul] at h
  have h1 := congrArg e h
  rw [he, he] at h1
  have h2 := MonoidAlgebra.of_injective h1
  rw [map_mul, map_mul, toPerm_σ, toPerm_σ] at h2
  revert h2
  unfold adjSwap
  decide

/-- For `A = 0`, outside the range of the source, no relation is imposed and the algebra has the
universal property of the group algebra of the braid group. -/
theorem existsUnique_lift_zero {n : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (f : Braid.BraidGroup n →* R) :
    ∃! F : BraidQuotient 0 n →ₐ[ℂ] R, ∀ β, F (BraidQuotient.ofBraid 0 β) = f β :=
  existsUnique_lift 0 f fun i => by simp

/-- For `A ≠ 0` the algebra is the library's two-parameter algebra `HeckeAlgebra` at `x = A⁻¹`
and `z = A² - A⁻²`, presented with the braid group of the Coxeter matrix: the generators `T i`
correspond to the classes of the Artin generators. -/
theorem exists_algEquiv_heckeAlgebra (A : ℂ) (hA : A ≠ 0) (n : ℕ) :
    ∃ e : HeckeAlgebra ℂ (Units.mk0 A hA)⁻¹ (A ^ 2 - A⁻¹ ^ 2) n ≃ₐ[ℂ] BraidQuotient A n,
      ∀ i : Fin (n - 1), e (HeckeAlgebra.T i) = BraidQuotient.ofBraid A (σ i) :=
  HeckeAlgebra.exists_algEquiv_skeinAlgebra (Units.mk0 A hA)⁻¹ (A ^ 2 - A⁻¹ ^ 2) n A
    (mul_inv_cancel₀ hA)

end Hecke.BraidQuotientSanity
