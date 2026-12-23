/-
The Nullstellensatz for the ring of invariant regular functions on representations.
-/
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints
import Mathlib.RingTheory.Jacobson.Ring

/-!
# The Nullstellensatz for invariant functions

For a finitely generated group the ring of invariant regular functions on the representations in
`SL(2, ℂ)` is a Jacobson ring whose maximal ideals are representations, so a function that
vanishes at every representation on which a family of functions vanishes has a power in the ideal
of the family.

## Main results

* `CharacterVariety.mem_radical_span_of_forall_evalAlgHom_eq_zero`.
-/

open Matrix

namespace CharacterVariety

variable {G : Type*} [Group G]

/-- **The Nullstellensatz.**  A function that vanishes at every representation at which all
functions of a family vanish lies in the radical of the ideal of the family. -/
theorem mem_radical_span_of_forall_evalAlgHom_eq_zero (hG : Group.FG G) {κ : Type*}
    (t : κ → invariantRing G) {f : invariantRing G}
    (h : ∀ ρ : G →* SpecialLinearGroup (Fin 2) ℂ,
      (∀ i, evalAlgHom ρ (t i) = 0) → evalAlgHom ρ f = 0) :
    f ∈ (Ideal.span (Set.range t)).radical := by
  obtain ⟨S, hS⟩ := Group.fg_iff.1 hG
  have := hS.2.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  have ha : Subgroup.closure (Set.range fun i => (e.symm i : G)) = ⊤ := by
    change Subgroup.closure (Set.range ((Subtype.val : S → G) ∘ e.symm)) = ⊤
    rw [Function.Surjective.range_comp e.symm.surjective (Subtype.val : S → G),
      Subtype.range_coe, hS.1]
  have := finiteType_invariantRing (fun i => (e.symm i : G)) ha
  have : IsJacobsonRing (invariantRing G) := isJacobsonRing_of_finiteType (A := ℂ)
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Submodule.mem_sInf]
  rintro m ⟨hle, hm⟩
  obtain ⟨ρ, rfl⟩ := exists_ker_evalAlgHom_eq (fun i => (e.symm i : G)) ha m
  exact h ρ fun i => hle (Ideal.subset_span ⟨i, rfl⟩)

end CharacterVariety
