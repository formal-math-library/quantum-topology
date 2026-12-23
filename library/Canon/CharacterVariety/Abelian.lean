/-
Characters of abelian representations of a group in `SL₂(ℂ)`.
-/
import Canon.CharacterVariety.Character

/-!
# Abelian characters

A representation of a group `G` in `SL₂(ℂ)` is abelian when its image is commutative.  The
characters of the abelian representations form a subset of the set of all characters of `G`; for
the group of a knot this subset is an irreducible component of the character variety, the
abelian component.

## Main definitions

* `CharacterVariety.abelianCharacters G`: the set of characters of abelian representations.
-/

namespace CharacterVariety

/-- The abelian characters of a group `G`: the characters of those representations of `G` in
`SL₂(ℂ)` whose image is commutative, as a subset of the set of all characters of `G`.

See more: le-tran-aj-conjecture p.14
See more: le-tran-aj-conjecture p.8
Convention: a character is abelian when some representation with commutative image has it; other representations, with noncommutative image, may have the same character. -/
def abelianCharacters (G : Type*) [Group G] : Set (characterSet G) :=
  {χ | ∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
    (∀ g h : G, ρ g * ρ h = ρ h * ρ g) ∧ character ρ = χ.1}

end CharacterVariety
