import Canon.CharacterVariety.Character
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Basic

/-!
# Trace coordinates on the representations of a finitely generated group

Given generators `a 0, …, a (n-1)` of a group `G`, the traces of the products
`a i₁ * ⋯ * a iₖ` with `i₁ < ⋯ < iₖ` give a map from representations to the affine space
whose coordinates are indexed by the nonempty subsets of `Fin n`.
-/

namespace CharacterVariety

/-- The product of the `a i` for `i` in the finite set `I`, taken in increasing order of
the index `i`. -/
def orderedProd {G : Type*} [Monoid G] {n : ℕ} (a : Fin n → G) (I : Finset (Fin n)) : G :=
  (((List.finRange n).filter (· ∈ I)).map a).prod

/-- The trace coordinates of a representation `ρ` of `G` with respect to a family
`a : Fin n → G`: the point of the affine space with coordinates indexed by the nonempty
subsets `I = {i₁ < ⋯ < iₖ}` of `Fin n`, whose `I`-th coordinate is the value of the
character of `ρ` at `a i₁ * ⋯ * a iₖ`.

See more: chesebro-closed-surfaces-character-varieties p.8 ; frohman-gelca-lofaro-a-polynomial p.3 -/
def traceCoordinates {G : Type*} [Group G] {n : ℕ} (a : Fin n → G)
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    {I : Finset (Fin n) // I.Nonempty} → ℂ :=
  fun I => character ρ (orderedProd a I.1)

end CharacterVariety
