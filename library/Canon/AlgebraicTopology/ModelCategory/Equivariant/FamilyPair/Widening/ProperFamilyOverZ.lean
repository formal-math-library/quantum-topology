import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair

open CategoryTheory HomotopicalAlgebra

namespace FamilyPair.Widening.ProperFamilyOverZ

/-- The integers, written multiplicatively and discrete, acting on themselves by translation. -/
def regularZ : ContAction TopCat.{0} (Multiplicative ℤ) :=
  ⟨⟨TopCat.of (Multiplicative ℤ),
    { toFun := fun g =>
        TopCat.ofHom ⟨fun x : Multiplicative ℤ => g * x, continuous_of_discreteTopology⟩,
      map_one' := TopCat.ext fun x => one_mul (x : Multiplicative ℤ),
      map_mul' := fun g h => TopCat.ext fun x => mul_assoc g h (x : Multiplicative ℤ) }⟩,
    (Action.isContinuous_def _).2
      (show Continuous fun p : Multiplicative ℤ × Multiplicative ℤ => p.1 * p.2 from
        continuous_of_discreteTopology)⟩

/-- The integers are not a compact Lie group: a compact discrete group is finite. This is the
source's standing assumption on `G`, negated at the group used here. -/
theorem not_isCompactLieGroup_int : ¬ IsCompactLieGroup (Multiplicative ℤ) := fun h => by
  have := h.1
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  exact not_finite (Multiplicative ℤ)

/-- `P_ℤ` evaluated: the trivial subgroup is a proper closed subgroup of the integers, and the
whole group is not; `P_ℤ` is `F[ℤ]`, the closed subgroups not containing `ℤ`. -/
theorem properFamily_int :
    (⟨⊥, isClosed_discrete _⟩ : ClosedSubgroup (Multiplicative ℤ)) ∈
        ClosedSubgroup.properFamily (Multiplicative ℤ) ∧
      (⟨⊤, isClosed_univ⟩ : ClosedSubgroup (Multiplicative ℤ)) ∉
        ClosedSubgroup.properFamily (Multiplicative ℤ) ∧
      ClosedSubgroup.properFamily (Multiplicative ℤ) =
        ClosedSubgroup.familyNotContaining (⊤ : Subgroup (Multiplicative ℤ)) :=
  ⟨fun h => bot_ne_top (le_bot_iff.1 h).symm, fun h => h le_rfl, rfl⟩

/-- `EP_ℤ` exhibited: the integers acting on themselves by translation are a proper universal space
for the integers, under the structure written out below. The homotopical structure on spaces is an
argument of the definition (weak contractibility is relative to the ambient structure); it is written out here:
every map a weak equivalence, no map a fibration. That structure is degenerate, and so is this
half of the witness; the group is not, and the space has no fixed point, as the definition asks. -/
theorem isProperUniversalSpace_regularZ :
    (letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩
     letI : CategoryWithFibrations TopCat.{0} := ⟨⊥⟩
     ContAction.IsProperUniversalSpace regularZ) := by
  refine ⟨⟨fun X Y p hp _ => ?_, fun _ _ => trivial⟩,
    fun (x : Multiplicative ℤ) => ⟨Multiplicative.ofAdd 1, ?_⟩⟩
  · exact (hp.1 ⟨⊥, isClosed_discrete _⟩ fun h => bot_ne_top (le_bot_iff.1 h).symm).elim
  · intro h
    change Multiplicative.ofAdd (1 : ℤ) * x = x at h
    exact absurd (mul_right_cancel (h.trans (one_mul x).symm)) (by decide)

end FamilyPair.Widening.ProperFamilyOverZ
