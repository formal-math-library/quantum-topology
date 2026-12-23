import Canon.HigherCat.NFold

/-!
# n-fold complete Segal spaces by iteration

Complete Segal spaces can be formed inside any suitable homotopy theory, and the result is again
a homotopy theory of the same kind. Starting from spaces and repeating the step `n` times one
arrives at the n-uple simplicial spaces that are complete Segal objects in their first
direction, level by level in the other directions. Among these the n-fold complete Segal spaces
are singled out by recursion: their levels in the first direction are (n-1)-fold complete Segal
spaces, and the level `0` does not depend on its remaining indices up to weak equivalence.

## Main definitions

* `HigherCat.IsNFoldCompleteSegalSpace X`: the n-uple simplicial space `X` is an n-fold complete
  Segal space in this iterated sense.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- An n-fold complete Segal space in the iterated sense, by recursion on `n`. Without any
direction it is a Kan complex. An (n+1)-uple simplicial space `X` is regarded as a simplicial
object `m ↦ X_m` in n-uple simplicial spaces, where `(X_m)_{k_1, …, k_n} = X_{m, k_1, …, k_n}`,
and it is an (n+1)-fold complete Segal space when three conditions hold. First, it is a complete
Segal object in the first direction: for every choice of the later indices the simplicial space
`m ↦ X_{m, k_1, …, k_n}` is a complete Segal space. Second, every level `X_m` is an n-fold
complete Segal space. Third, the level `X_0` is essentially constant: each degeneracy map from
`X_{0, 0, …, 0}` to `X_{0, k_1, …, k_n}` is a weak homotopy equivalence. With one direction
these are the complete Segal spaces.

See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040
See more: schommer-pries-dualizability-low-dimensional p.54
See more: schommer-pries-dualizability-low-dimensional p.54
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.562.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040
Convention: a fibrant object of the iterated model structure is read up to levelwise weak equivalence, like the library's complete Segal spaces: Kan levels and, for all later indices, a complete Segal space in the first direction, without Reedy fibrancy; for n = 0, outside the usual range, a Kan complex. -/
def IsNFoldCompleteSegalSpace : {n : ℕ} → NUpleSimplicialSpace.{u} n → Prop
  | 0, X => SSet.KanComplex (X.obj (op (zeroIndex 0)))
  | _ + 1, X =>
      (∀ k, IsCompleteSegalSpace (X.slice 0 k)) ∧
        (∀ m : SimplexCategory, IsNFoldCompleteSegalSpace (X.curry.obj (op m))) ∧
        IsEssentiallyConstant (X.curry.obj (op ⦋0⦌))

end HigherCat
