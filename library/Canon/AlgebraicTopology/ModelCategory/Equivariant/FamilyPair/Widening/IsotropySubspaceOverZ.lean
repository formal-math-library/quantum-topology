import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair

namespace FamilyPair.Widening.IsotropySubspaceOverZ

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

/-- `X_𝓕` evaluated for `X` the integers acting on themselves and `𝓕 = {ℤ}`: it is the whole
space, no point having isotropy group `ℤ`. -/
theorem isotropySubspace_regularZ_singleton_top :
    ContAction.isotropySubspace regularZ
      {(⟨⊤, isClosed_univ⟩ : ClosedSubgroup (Multiplicative ℤ))} = Set.univ := by
  refine Set.eq_univ_of_forall fun (x : Multiplicative ℤ) H hH hiff => ?_
  rw [Set.mem_singleton_iff] at hH
  subst hH
  have h := (hiff (Multiplicative.ofAdd 1)).1 trivial
  change Multiplicative.ofAdd (1 : ℤ) * x = x at h
  exact absurd (mul_right_cancel (h.trans (one_mul x).symm)) (by decide)

/-- The source's standing assumptions, negated here: the integers are not a compact Lie group (a
compact discrete group is finite), and `{ℤ}` is not a family, the trivial subgroup lying in `ℤ`
without being a member. -/
theorem int_not_compactLie_and_singleton_top_not_family :
    ¬ IsCompactLieGroup (Multiplicative ℤ) ∧ (⊥ : Subgroup (Multiplicative ℤ)) ≤ ⊤ ∧
      (⟨⊥, isClosed_discrete _⟩ : ClosedSubgroup (Multiplicative ℤ)) ∉
        ({⟨⊤, isClosed_univ⟩} : Set (ClosedSubgroup (Multiplicative ℤ))) := by
  refine ⟨fun h => ?_, bot_le, fun h => ?_⟩
  · have := h.1
    have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
    have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
    exact not_finite (Multiplicative ℤ)
  · exact bot_ne_top (congrArg ClosedSubgroup.toSubgroup (Set.mem_singleton_iff.1 h))

end FamilyPair.Widening.IsotropySubspaceOverZ
