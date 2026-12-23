import Canon.Algebra.Ring.Elementary
import Canon.Aliases.AlgebraI
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Data.ZMod.Defs

namespace TrivialRingAgreement

/-- For a ring `R`, Mathlib's `Subsingleton R` is Shoup's ⸢`R` is trivial⸣ in each of these
forms (the set, `PUnit` and `Nontrivial` forms are ours): the set of elements of `R` is `{0_R}`;
`R` consists of a single element; every
element is `0_R`; `1_R = 0_R`; `R` is isomorphic, as a ring, to the one-element ring `PUnit`
(whose only sum and product are `0 + 0 = 0` and `0 · 0 = 0`); and `R` is not `Nontrivial`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered,
p. 168, pdf p. 186.
Catalogue: nt-def-trivial-ring. -/
theorem subsingleton_iff_trivial (R : Type*) [Ring R] :
    (Subsingleton R ↔ (Set.univ : Set R) = {0}) ∧
      (Subsingleton R ↔ ∃ z : R, ∀ a : R, a = z) ∧
      (Subsingleton R ↔ ∀ a : R, a = 0) ∧
      (Subsingleton R ↔ (1 : R) = 0) ∧
      (Subsingleton R ↔ Nonempty (R ≃+* PUnit.{1})) ∧
      (Subsingleton R ↔ ¬ Nontrivial R) := by
  have h0 := (Aliases.AlgebraI.subsingleton_iff_trivial_ring R).1
  refine ⟨⟨fun h => ?_, fun h => h0.2 fun a => ?_⟩,
    ⟨fun h => ⟨0, h0.1 h⟩, fun ⟨z, hz⟩ => ⟨fun a b => (hz a).trans (hz b).symm⟩⟩,
    h0, (Aliases.AlgebraI.subsingleton_iff_trivial_ring R).2,
    ⟨fun h => ?_, fun ⟨e⟩ => ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩⟩,
    not_nontrivial_iff_subsingleton.symm⟩
  · exact Set.eq_singleton_iff_unique_mem.2 ⟨Set.mem_univ 0, fun a _ => h0.1 h a⟩
  · have ha : a ∈ (Set.univ : Set R) := Set.mem_univ a
    rwa [h] at ha
  · have : Unique R := { default := 0, uniq := h0.1 h }
    exact ⟨RingEquiv.ofUnique⟩

/-- The width of `Subsingleton` against Shoup's wording: on an arbitrary type it says "at most
one element" and holds for the empty type, where the existence of a unique element `z` with
`∀ a, a = z` fails; on a ring the two agree, because a ring has the element `0_R`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered,
p. 168.
Catalogue: nt-def-trivial-ring. -/
theorem subsingleton_width :
    (Subsingleton Empty ∧ ¬ ∃! z : Empty, ∀ a : Empty, a = z) ∧
      ∀ (R : Type*) [Ring R] [Subsingleton R], ∃! z : R, ∀ a : R, a = z :=
  ⟨⟨inferInstance, fun ⟨z, _⟩ => z.elim⟩,
    fun _ _ _ => ⟨0, fun a => Subsingleton.elim a 0, fun y _ => Subsingleton.elim y 0⟩⟩

/-- Trivial and non-trivial rings: `ℤ_1` (Shoup's `ℤ_n` for `n = 1`, Example 7.2) and the ring
of maps from the empty set into `ℤ` (Example 7.8) are trivial;
`ℤ_2` is not.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered,
p. 168, pdf p. 186; Examples 7.2 and 7.8.
Catalogue: nt-def-trivial-ring. -/
theorem subsingleton_zmod_examples :
    Subsingleton (ZMod 1) ∧ Subsingleton (Empty → ℤ) ∧ ¬ Subsingleton (ZMod 2) := by
  refine ⟨(subsingleton_iff_trivial (ZMod 1)).2.2.2.1.2 (by decide), inferInstance,
    fun h => ?_⟩
  have h1 : (1 : ZMod 2) = 0 := (subsingleton_iff_trivial (ZMod 2)).2.2.2.1.1 h
  exact absurd h1 (by decide)

end TrivialRingAgreement
