import Canon.GroupTheory.Coxeter.Examples

namespace CoxeterWidening.SimpleReflections

/-- The universal Coxeter matrix on `ℕ`: diagonal entries `1` and off-diagonal entries `0`,
Mathlib's encoding of `∞`, so that no relation links two distinct generators. Its index type
`ℕ` is infinite, which the source's standing assumption excludes.


See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-simple-reflections-coxeter-group. -/
def universalNat : CoxeterMatrix ℕ where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp [h]

/-- A homomorphism from the universal Coxeter group on `ℕ` to `ℕ → ℤˣ`: the generator `sᵢ` goes
to the function that is `-1` at `i` and `1` elsewhere. It separates the generators.


See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-simple-reflections-coxeter-group. -/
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


See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-simple-reflections-coxeter-group. -/
theorem universalNatRealisation_simple (i : ℕ) :
    universalNatRealisation (universalNat.toCoxeterSystem.simple i) = Pi.mulSingle i (-1) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The simple reflections of the universal Coxeter system on `ℕ` are pairwise distinct: the map
`i ↦ sᵢ` is injective.


See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-simple-reflections-coxeter-group. -/
theorem universalNat_simple_injective :
    Function.Injective universalNat.toCoxeterSystem.simple := by
  intro i j hij
  have h := congrFun (congrArg universalNatRealisation hij) i
  rw [universalNatRealisation_simple, universalNatRealisation_simple, Pi.mulSingle_eq_same]
    at h
  by_contra hne
  rw [Pi.mulSingle_eq_of_ne hne] at h
  exact absurd h (by decide)

/-- Fact 1, the declaration evaluated at the instance: the set of simple reflections of the
universal Coxeter system on `ℕ` is in bijection with `ℕ`, by `i ↦ sᵢ`.

See more: Lusztig, *Hecke algebras with unequal parameters*, §1.4, unnumbered, p. 12.
Catalogue: rt-def-simple-reflections-coxeter-group. -/
theorem simpleReflections_universalNat_equiv :
    Nonempty (ℕ ≃ universalNat.toCoxeterSystem.simpleReflections) :=
  ⟨Equiv.ofInjective _ universalNat_simple_injective⟩

/-- Fact 2, the source's assumption negated at the same instance: the set `S` of simple
reflections of the universal Coxeter system on `ℕ` is not finite, whereas the source takes `S`
to be a finite set.

See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-simple-reflections-coxeter-group. -/
theorem simpleReflections_universalNat_not_finite :
    ¬ universalNat.toCoxeterSystem.simpleReflections.Finite :=
  Set.infinite_range_of_injective universalNat_simple_injective

/-- The printed case back: for a Coxeter matrix on a finite index type, the set of simple
reflections is finite, as the source assumes.

See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-simple-reflections-coxeter-group. -/
theorem simpleReflections_finite_of_finite {B : Type*} [Finite B] (M : CoxeterMatrix B) :
    M.toCoxeterSystem.simpleReflections.Finite :=
  Set.finite_range _

end CoxeterWidening.SimpleReflections
