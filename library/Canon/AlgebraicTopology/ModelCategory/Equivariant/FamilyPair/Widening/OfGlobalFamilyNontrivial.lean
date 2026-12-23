import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair

open CategoryTheory HomotopicalAlgebra

namespace FamilyPair.Widening.OfGlobalFamilyNontrivial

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

/-- `F ∩ ℤ` evaluated for `F` the class of nontrivial groups: the whole group `ℤ` is a member and
the trivial subgroup is not. -/
theorem ofGlobalFamily_nontrivial_int :
    (⟨⊤, isClosed_univ⟩ : ClosedSubgroup (Multiplicative ℤ)) ∈
        ClosedSubgroup.ofGlobalFamily (Multiplicative ℤ) (fun K _ _ => Nontrivial K) ∧
      (⟨⊥, isClosed_discrete _⟩ : ClosedSubgroup (Multiplicative ℤ)) ∉
        ClosedSubgroup.ofGlobalFamily (Multiplicative ℤ) (fun K _ _ => Nontrivial K) := by
  refine ⟨⟨isClosed_univ, ⟨⟨⟨Multiplicative.ofAdd 1, trivial⟩, ⟨1, trivial⟩, fun h => ?_⟩⟩⟩,
    fun h => ?_⟩
  · exact absurd (congrArg Subtype.val h) (by decide)
  · obtain ⟨a, b, hab⟩ := h.2.exists_pair_ne
    exact hab (Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm))

/-- The class of nontrivial groups is not a global family: it is not closed under passage to
closed subgroups (the integers are nontrivial, their trivial subgroup is not). This is the
source's standing assumption on `F`, negated at the class used here. -/
theorem not_isGlobalFamily_nontrivial :
    ¬ IsGlobalFamily (fun (K : Type) [Group K] [TopologicalSpace K] => Nontrivial K) := by
  intro h
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 1, 1, fun e => absurd e (by decide)⟩⟩
  obtain ⟨a, b, hab⟩ :=
    (h.subgroup (Multiplicative ℤ) hZ ⊥ (isClosed_discrete _)).exists_pair_ne
  exact hab (Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm))

/-- The integers are not a compact Lie group: a compact discrete group is finite. -/
theorem not_isCompactLieGroup_int : ¬ IsCompactLieGroup (Multiplicative ℤ) := fun h => by
  have := h.1
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  exact not_finite (Multiplicative ℤ)

/-- `E(F ∩ ℤ)` exhibited for `F` the class of nontrivial groups: the integers acting on themselves
by translation are a universal space for `F ∩ ℤ`, under the homotopical structure on spaces
written out in the statement (every map a weak equivalence, no map a fibration: a degenerate
structure, which the definition admits as it takes the structure as an argument). -/
theorem isUniversalSpace_ofGlobalFamily_nontrivial :
    (letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩
     letI : CategoryWithFibrations TopCat.{0} := ⟨⊥⟩
     ContAction.IsUniversalSpace TopCat.{0} (Multiplicative ℤ)
       (ClosedSubgroup.ofGlobalFamily (Multiplicative ℤ) (fun K _ _ => Nontrivial K)) regularZ) :=
  ⟨fun _ _ _ hp _ => (hp.1 _ ofGlobalFamily_nontrivial_int.1).elim, fun _ _ => trivial⟩

end FamilyPair.Widening.OfGlobalFamilyNontrivial
