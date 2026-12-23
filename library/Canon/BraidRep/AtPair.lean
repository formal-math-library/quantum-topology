import Canon.BraidRep.Basic

/-!
# An automorphism in two adjacent tensor factors

An automorphism `J` of `X ⊗ X` gives, for each position `j < n`, the automorphism of the tensor
power `X^{⊗(n+1)}` that applies `J` to the factors in positions `j` and `j + 1`.

## Main definitions

* `BraidRep.atPair J n j`: the automorphism that applies `J` in positions `j` and `j + 1`.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The automorphism of the tensor power `X^{⊗(n+1)}` that applies the automorphism `J` of
`X ⊗ X` to the factors in positions `j` and `j + 1` and the identity to the others.

See more: lyubashenko-invariants-mcg p.48
Convention: positions are counted from `0` at the left of the right-bracketed power, whose first two factors are rebracketed by the associator; the source counts from the right and suppresses associators. -/
def atPair (J : X ⊗ X ≅ X ⊗ X) : (n : ℕ) → Fin n → (tensorPow X (n + 1) ≅ tensorPow X (n + 1))
  | 0, j => j.elim0
  | n + 1, j =>
    Fin.cases ((α_ X X (tensorPow X n)).symm ≪≫ whiskerRightIso J (tensorPow X n) ≪≫
      α_ X X (tensorPow X n)) (fun i => whiskerLeftIso X (atPair J n i)) j

end BraidRep
