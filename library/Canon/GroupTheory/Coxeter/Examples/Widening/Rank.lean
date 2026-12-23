import Canon.GroupTheory.Coxeter.Examples

namespace CoxeterWidening.Rank

/-- The universal Coxeter matrix on `ℕ`: diagonal entries `1` and off-diagonal entries `0`,
Mathlib's encoding of `∞`, so that no relation links two distinct generators. Its index type
`ℕ` is infinite and so is its set `S` (shown below), which the source's definition excludes.


See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.1, Definition 1, p. 3.
Catalogue: rt-def-rank-coxeter-system. -/
def universalNat : CoxeterMatrix ℕ where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp [h]

/-- A realisation of the universal Coxeter group on `ℕ` in `ℕ → ℤˣ`: the generator `sᵢ` goes
to the function that is `-1` at `i` and `1` elsewhere. It separates the generators.


See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.1, Definition 1, p. 3.
Catalogue: rt-def-rank-coxeter-system. -/
def universalNatRealisation : universalNat.Group →* (ℕ → ℤˣ) :=
  universalNat.toCoxeterSystem.lift ⟨fun i => Pi.mulSingle i (-1), by
    intro i i'
    by_cases h : i = i'
    · subst h
      ext j
      simp [universalNat, Pi.mulSingle_apply]
      split_ifs <;> simp
    · simp [universalNat, h]⟩

/-- The realisation sends the generator `sᵢ` to the function that is `-1` at `i`.


See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.1, Definition 1, p. 3.
Catalogue: rt-def-rank-coxeter-system. -/
theorem universalNatRealisation_simple (i : ℕ) :
    universalNatRealisation (universalNat.toCoxeterSystem.simple i) = Pi.mulSingle i (-1) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The simple reflections of the universal Coxeter system on `ℕ` are pairwise distinct: the map
`i ↦ sᵢ` is injective.


See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.1, Definition 1, p. 3.
Catalogue: rt-def-rank-coxeter-system. -/
theorem universalNat_simple_injective :
    Function.Injective universalNat.toCoxeterSystem.simple := by
  intro i j hij
  have h := congrFun (congrArg universalNatRealisation hij) i
  rw [universalNatRealisation_simple, universalNatRealisation_simple, Pi.mulSingle_eq_same]
    at h
  by_contra hne
  rw [Pi.mulSingle_eq_of_ne hne] at h
  exact absurd h (by decide)

/-- Fact 1, the declaration evaluated at the instance: the rank of the universal Coxeter system
on `ℕ` is `⊤`, a value that no Coxeter system of the source takes.

See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.1, unnumbered, p. 3.
Catalogue: rt-def-rank-coxeter-system. -/
theorem rank_universalNat : universalNat.toCoxeterSystem.rank = ⊤ := by
  rw [CoxeterSystem.rank, CoxeterSystem.simpleReflections]
  have : Infinite (Set.range universalNat.toCoxeterSystem.simple) :=
    (Set.infinite_range_of_injective universalNat_simple_injective).to_subtype
  exact ENat.card_eq_top_of_infinite

/-- Fact 2, the source's assumption negated at the same instance: the set `S` of simple
reflections of the universal Coxeter system on `ℕ` is not finite, whereas the source's
definition of a Coxeter system takes `S` to be a finite subset of `W`.

See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.1, Definition 1, p. 3.
Catalogue: rt-def-rank-coxeter-system. -/
theorem simpleReflections_universalNat_not_finite :
    ¬ universalNat.toCoxeterSystem.simpleReflections.Finite :=
  Set.infinite_range_of_injective universalNat_simple_injective

/-- The printed case back: for a Coxeter matrix on a finite index type, the rank of its
Coxeter system is below `⊤`, a natural number, as in the source. The hypothesis is on the index
type, which makes `S` finite; the source's is on `S` itself.

See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.1, unnumbered, p. 3.
Catalogue: rt-def-rank-coxeter-system. -/
theorem rank_lt_top_of_finite {B : Type*} [Finite B] (M : CoxeterMatrix B) :
    M.toCoxeterSystem.rank < ⊤ := by
  have : Finite M.toCoxeterSystem.simpleReflections := (Set.finite_range _).to_subtype
  exact ENat.card_lt_top_of_finite

end CoxeterWidening.Rank
