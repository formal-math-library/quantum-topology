import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph

namespace ColoredGraphChecks

open SphericalGraph

/-- In the source's setting (finitely many darts) the orbit
count is `0` exactly when there are no darts: the fallback value `0` on a nonempty set of darts
occurs only outside that setting.
Catalogue: qt-con-reshetikhin-turaev-evaluation-of-a-colored-graph. -/
theorem orbitCount_eq_zero_iff_isEmpty {H : Type} [Finite H] (G : Subgroup (Equiv.Perm H)) :
    orbitCount G = 0 ↔ IsEmpty H := by
  unfold orbitCount
  rw [Nat.card_eq_zero]
  constructor
  · rintro (h | h)
    · exact ⟨fun x => h.false (Quotient.mk (MulAction.orbitRel G H) x)⟩
    · exact absurd h (not_infinite_iff_finite.mpr inferInstance)
  · intro h
    exact Or.inl ⟨fun q => isEmptyElim q.out⟩

/-- Off the regime: the trivial group acting on the infinite set `ℕ` has one orbit per number,
infinitely many, and the orbit count falls back to `0` although `ℕ` is nonempty.
Catalogue: qt-con-reshetikhin-turaev-evaluation-of-a-colored-graph. -/
theorem orbitCount_bot_nat : orbitCount (⊥ : Subgroup (Equiv.Perm ℕ)) = 0 := by
  unfold orbitCount
  have hinj : Function.Injective
      (fun x : ℕ => Quotient.mk (MulAction.orbitRel (⊥ : Subgroup (Equiv.Perm ℕ)) ℕ) x) := by
    intro a b hab
    obtain ⟨⟨g, hg⟩, e⟩ := Quotient.exact hab
    rw [Subgroup.mem_bot] at hg
    subst hg
    exact e.symm
  have : Infinite (MulAction.orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm ℕ)) ℕ) :=
    Infinite.of_injective _ hinj
  exact Nat.card_eq_zero_of_infinite

/-- The number of vertices, the orbits of the
rotation, is at most the number of darts.
Catalogue: qt-con-reshetikhin-turaev-evaluation-of-a-colored-graph. -/
theorem orbitCount_zpowers_rotation_le {H : Type} [Finite H] (Γ : SphericalGraph H) :
    orbitCount (Subgroup.zpowers Γ.rotation) ≤ Nat.card H := by
  unfold orbitCount
  exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective

end ColoredGraphChecks
