import Canon.GroupTheory.Coxeter.Examples

namespace CoxeterWidening.Support

/-- The universal Coxeter matrix on `ℕ`: diagonal entries `1` and off-diagonal entries `0`,
Mathlib's encoding of `∞`, so that no relation links two distinct generators. Its index type
`ℕ` is infinite, which the source's standing assumption excludes.


See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-support-element. -/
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
Catalogue: rt-def-support-element. -/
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
Catalogue: rt-def-support-element. -/
theorem universalNatRealisation_simple (i : ℕ) :
    universalNatRealisation (universalNat.toCoxeterSystem.simple i) = Pi.mulSingle i (-1) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The simple reflections of the universal Coxeter system on `ℕ` are pairwise distinct: the map
`i ↦ sᵢ` is injective.


See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-support-element. -/
theorem universalNat_simple_injective :
    Function.Injective universalNat.toCoxeterSystem.simple := by
  intro i j hij
  have h := congrFun (congrArg universalNatRealisation hij) i
  rw [universalNatRealisation_simple, universalNatRealisation_simple, Pi.mulSingle_eq_same]
    at h
  by_contra hne
  rw [Pi.mulSingle_eq_of_ne hne] at h
  exact absurd h (by decide)

/-- Fact 1, the declaration evaluated at the instance: in the universal Coxeter system on `ℕ`,
the support of the simple reflection `sᵢ` is `{sᵢ}`.

See more: Lusztig, *Hecke algebras with unequal parameters*, §9.2, p. 39.
Catalogue: rt-def-support-element. -/
theorem support_universalNat_simple (i : ℕ) :
    universalNat.toCoxeterSystem.support (universalNat.toCoxeterSystem.simple i) =
      {universalNat.toCoxeterSystem.simple i} := by
  set cs := universalNat.toCoxeterSystem
  ext t
  constructor
  · rintro ⟨ω, hω, hπ, j, hj, rfl⟩
    have h1 : ω.length = 1 := by rw [← hω.eq, hπ, cs.length_simple]
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp h1
    rw [List.mem_singleton] at hj
    subst hj
    rw [cs.wordProd_singleton] at hπ
    exact hπ
  · rintro rfl
    exact ⟨[i], by simp [CoxeterSystem.IsReduced, cs.length_simple], by simp, i, by simp, rfl⟩

/-- Fact 1, continued: in the universal Coxeter system on `ℕ`, the support of `s₀` is not
the whole set `S` of simple reflections; the proof shows that `s₁` lies in `S` but not in it.

See more: Lusztig, *Hecke algebras with unequal parameters*, §9.2, p. 39.
Catalogue: rt-def-support-element. -/
theorem support_universalNat_simple_zero_ne :
    universalNat.toCoxeterSystem.support (universalNat.toCoxeterSystem.simple 0) ≠
      universalNat.toCoxeterSystem.simpleReflections := by
  rw [support_universalNat_simple]
  intro h
  have h1 : universalNat.toCoxeterSystem.simple 1 ∈
      universalNat.toCoxeterSystem.simpleReflections := ⟨1, rfl⟩
  rw [← h, Set.mem_singleton_iff] at h1
  exact absurd (universalNat_simple_injective h1) (by decide)

/-- Fact 2, the source's assumption negated at the same instance: the set `S` of simple
reflections of the universal Coxeter system on `ℕ` is not finite, whereas the source's standing
setup takes `S` to be a finite set.

See more: Lusztig, *Hecke algebras with unequal parameters*, §1.1, p. 10.
Catalogue: rt-def-support-element. -/
theorem simpleReflections_universalNat_not_finite :
    ¬ universalNat.toCoxeterSystem.simpleReflections.Finite :=
  Set.infinite_range_of_injective universalNat_simple_injective

/-- The printed case back: the support of any element is a subset of the set `S` of simple
reflections (used in the proof, not stated), so it is finite when the index type is finite; `S` is
then finite, as in the source.

See more: Lusztig, *Hecke algebras with unequal parameters*, §9.2, p. 39.
Catalogue: rt-def-support-element. -/
theorem support_finite_of_finite {B W : Type*} [Group W] [Finite B] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) : (cs.support w).Finite := by
  refine (Set.finite_range cs.simple).subset ?_
  rintro _ ⟨_, _, _, i, _, rfl⟩
  exact ⟨i, rfl⟩

end CoxeterWidening.Support
