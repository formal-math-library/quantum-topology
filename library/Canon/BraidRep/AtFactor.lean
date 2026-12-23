import Canon.BraidRep.Basic

/-!
# An automorphism in one tensor factor

An automorphism `M` of an object `X` gives, for each position `j` of the tensor power `X^{⊗n}`,
the automorphism `M^{(j)}` that applies `M` to the factor in this position.

## Main definitions

* `BraidRep.atFactor M n j`: the automorphism `M^{(j)}` of `X^{⊗n}`.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The automorphism `M^{(j)}` of the tensor power `X^{⊗n}` that applies the automorphism `M` of
`X` to the factor in position `j` and the identity to the others.

See more: lyubashenko-invariants-mcg p.48
Convention: positions are counted from `0` at the left of the right-bracketed power; the source, which counts from the right, writes the map as a tensor product with identities. -/
def atFactor (M : X ≅ X) : (n : ℕ) → Fin n → (tensorPow X n ≅ tensorPow X n)
  | 0, j => j.elim0
  | n + 1, j =>
    Fin.cases (whiskerRightIso M (tensorPow X n)) (fun i => whiskerLeftIso X (atFactor M n i)) j

end BraidRep
