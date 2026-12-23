/-
The quiver Hecke relations of the 2-category of Khovanov and Lauda for a Cartan datum.
-/
import Canon.KacMoody.TwoCategory
import Canon.QuantumGroup.CartanDatum

/-!
# The `R(ν)`-relations of Khovanov and Lauda

Khovanov and Lauda impose on the dots and crossings of upward strands of their 2-category the
relations of the rings `R(ν)`, with coefficients read off a Cartan datum `(I, ·)`: two strands of
different colours `i ≠ j` that cross twice give the identity when `i · j = 0` and otherwise
`d_ij` dots on the strand `i` plus `d_ji` dots on the strand `j`, where
`d_ij = -2 (i · j) / (i · i)`; dots slide through crossings of strands of different colours; and
the two ways of crossing three strands agree, except on strands coloured `i, j, i` with
`i · j ≠ 0`, where they differ by a sum of dotted identities.

* `KacMoody.klrRel k α C lam x y`: these relations over the weight `lam`, as relators in the
  diagrams of the generators `KacMoody.Gen`.

The relations between strands of one colour (those of the nil Hecke ring) are not among them.
For the matrix `KacMoody.standardDatum` they are among the relations `KacMoody.coreRel` common to
the Kac–Moody 2-categories of `Canon/KacMoody/TwoCategory.lean`, and they are all the relations
of `KacMoody.coreRel` on two or three upward strands that are not all of one colour
(`Canon/KacMoody/QuiverHeckeRelations/Sanity.lean`).
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {Ex : Type w'} (k : Type w) [CommRing k]
  (α : I → X)

/-- The `R(ν)`-relations (the quiver Hecke relations of Khovanov, Lauda and Rouquier) of the
2-category of Khovanov and Lauda for the Cartan datum `C`, between the words `x` and `y` of
upward strands `E_i = (1, i)`, with the weight `lam` in the region on the right; each member `ρ`
stands for the relation `ρ = 0`. The strands are counted from the left; `x₁`, `x₂`, `x₃` are the
dots on the first, second and third strand, `ψ₁` and `ψ₂` are the crossings of the first two and
of the last two strands, `f ; g` is `f` followed by `g`, and `d_ij = -a_ij`.

1. Double crossing, on `E_i E_j` with `i ≠ j`: `ψ₁ ; ψ₁ = 1` if `i · j = 0`, and
   `ψ₁ ; ψ₁ = x₁ ^ d_ij + x₂ ^ d_ji` if `i · j ≠ 0`.
2. Dot sliding, from `E_i E_j` to `E_j E_i` with `i ≠ j`: `x₁ ; ψ₁ = ψ₁ ; x₂` and
   `x₂ ; ψ₁ = ψ₁ ; x₁`.
3. Triple crossing, from `E_i E_j E_l` to `E_l E_j E_i` with `i ≠ l`, or with `i = l` and
   `i · j = 0`: `ψ₁ ; ψ₂ ; ψ₁ = ψ₂ ; ψ₁ ; ψ₂`.
4. Triple crossing, on `E_i E_j E_i` with `i ≠ j` and `i · j ≠ 0`:
   `ψ₁ ; ψ₂ ; ψ₁ - ψ₂ ; ψ₁ ; ψ₂` is the sum over `a < d_ij` of `x₁ ^ a ; x₃ ^ (d_ij - 1 - a)`.

See more: khovanov-lauda-iii p.24
See more: khovanov-lauda-iii p.25
Convention: each identity is recorded by the difference of its two sides, a combination of layered diagrams in the generators; a 2-category presented on them satisfies it when its relations contain the difference. `d_ij = -a_ij`, `a_ij = 2 (i · j) / (i · i)`; the index set may be infinite. -/
def klrRel (C : QuantumGroup.CartanDatum I) (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X Ex)) :=
  {ρ |
    (∃ i j, i ≠ j ∧ C.pairing i j = 0 ∧ x = [(1, i), (1, j)] ∧ y = [(1, i), (1, j)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] - 1) ∨
    (∃ i j, i ≠ j ∧ C.pairing i j ≠ 0 ∧ x = [(1, i), (1, j)] ∧ y = [(1, i), (1, j)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] -
        (gen k α lam [] (Gen.dot i) [(1, j)] ^ (-C.cartan i j).toNat +
          gen k α lam [(1, i)] (Gen.dot j) [] ^ (-C.cartan j i).toNat)) ∨
    (∃ i j, i ≠ j ∧ x = [(1, i), (1, j)] ∧ y = [(1, j), (1, i)] ∧
      ρ = gen k α lam [] (Gen.dot i) [(1, j)] * gen k α lam [] (Gen.cross i j) [] -
        gen k α lam [] (Gen.cross i j) [] * gen k α lam [(1, j)] (Gen.dot i) []) ∨
    (∃ i j, i ≠ j ∧ x = [(1, i), (1, j)] ∧ y = [(1, j), (1, i)] ∧
      ρ = gen k α lam [(1, i)] (Gen.dot j) [] * gen k α lam [] (Gen.cross i j) [] -
        gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.dot j) [(1, i)]) ∨
    (∃ i j l, (i ≠ l ∨ (i = l ∧ C.pairing i j = 0)) ∧
      x = [(1, i), (1, j), (1, l)] ∧ y = [(1, l), (1, j), (1, i)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [(1, l)] * gen k α lam [(1, j)] (Gen.cross i l) [] *
          gen k α lam [] (Gen.cross j l) [(1, i)] -
        gen k α lam [(1, i)] (Gen.cross j l) [] * gen k α lam [] (Gen.cross i l) [(1, j)] *
          gen k α lam [(1, l)] (Gen.cross i j) []) ∨
    (∃ i j, i ≠ j ∧ C.pairing i j ≠ 0 ∧
      x = [(1, i), (1, j), (1, i)] ∧ y = [(1, i), (1, j), (1, i)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [(1, i)] * gen k α lam [(1, j)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.cross j i) [(1, i)] -
        gen k α lam [(1, i)] (Gen.cross j i) [] * gen k α lam [] (Gen.cross i i) [(1, j)] *
          gen k α lam [(1, i)] (Gen.cross i j) [] -
        ∑ a ∈ Finset.range (-C.cartan i j).toNat,
          gen k α lam [] (Gen.dot i) [(1, j), (1, i)] ^ a *
            gen k α lam [(1, i), (1, j)] (Gen.dot i) [] ^ ((-C.cartan i j).toNat - 1 - a))}

end KacMoody
