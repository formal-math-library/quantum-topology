import Canon.Algebra.Central.Semisimple
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleRing.Basic

namespace Given_d6da8c40

namespace GivenExample

def target : Prop :=
    (∃ (A : Type)
      (inst1 : Ring.{0} A),
      Nontrivial.{0} A ∧
      IsDivisionRing.{0} A) ∧
    (∃ (A : Type)
      (inst1 : Ring.{0} A),
      Nontrivial.{0} A ∧
      ¬ (IsDivisionRing.{0} A))

end GivenExample

namespace GivenExample

theorem solution : GivenExample.target := by
  refine ⟨⟨ℚ, inferInstance, inferInstance, ⟨⟨0, 1, zero_ne_one⟩, fun h => IsUnit.mk0 _ h⟩⟩,
    ⟨ℤ, inferInstance, inferInstance, fun h => ?_⟩⟩
  have h2 : IsUnit (2 : ℤ) := h.isUnit_of_ne_zero (by norm_num)
  rw [Int.isUnit_iff] at h2
  omega

end GivenExample

/-- `ℚ` is a division ring, with an explicit proof term: `0 ≠ 1`, and every nonzero rational is a
unit. -/
theorem example_IsDivisionRing : IsDivisionRing ℚ :=
  { exists_pair_ne := Exists.intro 0 (Exists.intro 1 zero_ne_one), isUnit_of_ne_zero := fun {a} h => IsUnit.mk0 a h }

end Given_d6da8c40

open Quaternion

namespace SemisimpleSanity

section DivisionAlgebra

/-- Test (Milne, *CFT* IV): a division algebra is a simple ring; in particular it is nonzero.
Catalogue: nt-def-division-algebra. -/
theorem isSimpleRing_of_isDivisionRing {A : Type*} [Ring A] (h : IsDivisionRing A) :
    IsSimpleRing A := by
  have : Nontrivial A := ⟨h.exists_pair_ne⟩
  let : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun ha => Or.inl (h.isUnit_of_ne_zero ha)
  exact DivisionRing.isSimpleRing A

/-- A finite-dimensional division algebra `D` over an algebraically closed field `F` is
`F` itself: every element of `D` is a scalar.
Catalogue: nt-def-division-algebra. -/
theorem algebraMap_surjective_of_isAlgClosed (F D : Type*) [Field F] [IsAlgClosed F] [Ring D]
    [Algebra F D] [FiniteDimensional F D] (h : IsDivisionRing D) :
    Function.Surjective (algebraMap F D) := by
  have : Nontrivial D := ⟨h.exists_pair_ne⟩
  intro x
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional F x
  refine ⟨μ, ?_⟩
  by_contra hne
  exact spectrum.mem_iff.1 hμ (h.isUnit_of_ne_zero (sub_ne_zero.2 hne))

/-- Agreement: the rational quaternions `ℍ[ℚ]` form a division algebra over `ℚ` that is not
commutative (`i j ≠ j i`), so a division algebra need not be a field.
Catalogue: nt-def-division-algebra. -/
theorem isDivisionRing_quaternion :
    IsDivisionRing ℍ[ℚ] ∧ ¬ ∀ a b : ℍ[ℚ], a * b = b * a := by
  refine ⟨⟨⟨0, 1, zero_ne_one⟩, fun ha => ha.isUnit⟩, fun h => ?_⟩
  have h1 := Quaternion.imK_mul (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) ⟨0, 0, 1, 0⟩
  have h2 := Quaternion.imK_mul (⟨0, 0, 1, 0⟩ : ℍ[ℚ]) ⟨0, 1, 0, 0⟩
  have h3 : ((⟨0, 1, 0, 0⟩ : ℍ[ℚ]) * ⟨0, 0, 1, 0⟩).imK =
      ((⟨0, 0, 1, 0⟩ : ℍ[ℚ]) * ⟨0, 1, 0, 0⟩).imK :=
    congrArg (fun q : ℍ[ℚ] => q.imK) (h _ _)
  have h4 := h1.symm.trans (h3.trans h2)
  norm_num at h4

/-- Non-instance: the integers are a domain but not a division ring (`2` has no inverse).
Catalogue: nt-def-division-algebra. -/
theorem not_isDivisionRing_int : ¬ IsDivisionRing ℤ := fun h => by
  rcases Int.isUnit_iff.1 (h.isUnit_of_ne_zero (a := (2 : ℤ)) (by norm_num)) with h2 | h2 <;>
    norm_num at h2

/-- Agreement with Mathlib: every `DivisionRing` (inverse as data) satisfies `IsDivisionRing`.
Catalogue: nt-def-division-algebra. -/
theorem isDivisionRing_of_divisionRing (D : Type*) [DivisionRing D] : IsDivisionRing D :=
  ⟨exists_pair_ne D, fun ha => ha.isUnit⟩

end DivisionAlgebra

/-- Test (Maschke): the complex group algebra `ℂ[G]` of a finite group `G` is semisimple.
Catalogue: nt-def-semisimple-algebra. -/
theorem isSemisimpleRing_complex_groupAlgebra (G : Type*) [Group G] [Finite G] :
    IsSemisimpleRing (MonoidAlgebra ℂ G) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  infer_instance

/-- Degenerate case: the zero algebra is semisimple (the empty product of simple algebras).
Catalogue: nt-def-semisimple-algebra. -/
theorem isSemisimpleRing_punit : IsSemisimpleRing PUnit := inferInstance

/-- A division algebra is semisimple.
Catalogue: nt-def-semisimple-algebra. -/
theorem isSemisimpleRing_of_isDivisionRing {A : Type*} [Ring A] (h : IsDivisionRing A) :
    IsSemisimpleRing A := by
  have : Nontrivial A := ⟨h.exists_pair_ne⟩
  let : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun ha => Or.inl (h.isUnit_of_ne_zero ha)
  infer_instance

/-- In `M_n(k)` the centralizer of the scalar matrices `k · I_n` is all of `M_n(k)`.
Catalogue: nt-def-centralizer-of-a-subalgebra. -/
theorem centralizer_scalars_matrix (k : Type*) [Field k] (n : ℕ) :
    Subalgebra.centralizer k
      ((⊥ : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k)) = ⊤ := by
  rw [Subalgebra.centralizer_eq_top_iff_subset, Algebra.coe_bot]
  rintro _ ⟨r, rfl⟩
  exact Subalgebra.algebraMap_mem _ r

/-- Degenerate case: the centralizer of the whole algebra `B` is its centre `Z(B)`.
Catalogue: nt-def-centralizer-of-a-subalgebra. -/
theorem centralizer_univ_eq_center (k B : Type*) [Field k] [Ring B] [Algebra k B] :
    Subalgebra.centralizer k (Set.univ : Set B) = Subalgebra.center k B :=
  Subalgebra.centralizer_univ ..

end SemisimpleSanity

