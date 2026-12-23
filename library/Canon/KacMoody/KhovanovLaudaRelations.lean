/-
The relations of the 2-category of Khovanov and Lauda for a Cartan datum, as a relation datum.
-/
import Canon.KacMoody.Bubble
import Canon.QuantumGroup.CartanDatum

/-!
# The relations of the 2-category `U` of Khovanov and Lauda

Khovanov and Lauda present their 2-category `U` for a root datum of type `(I, ·)` by diagrams of
coloured strands: upward strands `E_i`, downward strands `F_i`, dots and crossings on upward
strands, and four cups and caps. This file writes out their relations as a relation datum, a
family of relators between any two words of strands over any weight, in the form in which
`PresentedBicategory` takes the relations of a presented linear 2-category.

* `KacMoody.dotSplits t`: the pairs of natural numbers with sum the integer `t`.
* `KacMoody.cwOfDegree`, `KacMoody.ccwOfDegree`: the bubbles `cw_n(i, λ)` and `ccw_n(i, λ)` of
  degree `2 d_i n` for `n ≥ 0` as spans of diagrams, fake bubbles included.
* `KacMoody.khovanovLaudaRel k α h C`: the relations.

A root datum of type `(I, ·)` enters by its Cartan datum `C`, by the simple roots `α i = i_X` in
an abelian group `X` of weights, and by the pairings `h i : X → ℤ` with the simple coroots, which
satisfy `h i (α j) = a_ij`; for `α` and `h` without this law the family is empty. For a root datum
the family is the union of the relations `KacMoody.coreRel`, for the matrix
`KacMoody.standardDatum`, and `KacMoody.extendedRel`, with all bubble parameters one, that present
`KacMoody.U`, and each member is homogeneous for the degrees of Khovanov and Lauda; this and the
other tests are in `Canon/KacMoody/KhovanovLaudaRelations/Sanity.lean`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The pairs `(f₁, f₂)` of natural numbers with `f₁ + f₂ = t`; there is none when `t < 0`. -/
def dotSplits (t : ℤ) : Finset (ℕ × ℕ) :=
  if 0 ≤ t then Finset.antidiagonal t.toNat else ∅

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)

/-- The bubble `cw_n(i, λ)` for `n ≥ 0`, as a span of diagrams over the weight `lam`: the
clockwise bubble of colour `i` with `⟨h_i, λ⟩ - 1 + n` dots when this number is not negative.
Otherwise it is the fake bubble: the coefficient of `t^n` in the inverse of the power series
`1 + ∑_{g ≥ 1} ccw_g(i, λ) t^g` of the counterclockwise bubbles with `-⟨h_i, λ⟩ - 1 + g` dots,
a number that is not negative for `g ≥ 1` then. -/
noncomputable def cwOfDegree (lam : X) (i : I) (n : ℕ) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  if 0 ≤ h i lam - 1 + n then bubbleCW k α lam i (h i lam - 1 + n).toNat
  else inverseCoeff (fun g => bubbleCCW k α lam i (-h i lam - 1 + g).toNat) n

/-- The bubble `ccw_n(i, λ)` for `n ≥ 0`, as a span of diagrams over the weight `lam`: the
counterclockwise bubble of colour `i` with `-⟨h_i, λ⟩ - 1 + n` dots when this number is not
negative. Otherwise it is the fake bubble: the coefficient of `t^n` in the inverse of the power
series `1 + ∑_{f ≥ 1} cw_f(i, λ) t^f` of the clockwise bubbles with `⟨h_i, λ⟩ - 1 + f` dots, a
number that is not negative for `f ≥ 1` then. -/
noncomputable def ccwOfDegree (lam : X) (i : I) (n : ℕ) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  if 0 ≤ -h i lam - 1 + n then bubbleCCW k α lam i (-h i lam - 1 + n).toNat
  else inverseCoeff (fun f => bubbleCW k α lam i (h i lam - 1 + f).toNat) n

/-- The relations of the 2-category `U` of Khovanov and Lauda for a root datum of type `(I, ·)`,
as a relation datum: the relators between the words `x` and `y` of strands over the weight `lam`
of the rightmost region. The root datum enters by the Cartan datum `C`, the weights `X`, the
simple roots `α i = i_X` and the pairings `h i = ⟨i, ·⟩`, so that `λ_i = h i λ`, and its law
`⟨i, j_X⟩ = a_ij` is required: when `h i (α j) = a_ij` fails for some `i`, `j`, the family is
empty. Each member `ρ` stands for the relation `ρ = 0` between `k`-linear combinations of diagrams
of dots, crossings of upward strands, and cups and caps.

The letters `(1, i)` and `(-1, i)` are the upward strand `E_i` and the downward strand `F_i`, and
strands are counted from the left. `f ; g` is `f` followed by `g`, drawn with `g` above `f`;
`y_r` is a dot on the strand `r` and `ψ_r` the crossing of the strands `r` and `r + 1`; `η`, `ε`
are the cup `1 ⇒ F_i E_i` and the cap `E_i F_i ⇒ 1`, and `η'`, `ε'` the cup `1 ⇒ E_i F_i` and the
cap `F_i E_i ⇒ 1`; `σ : E_i F_j ⇒ F_j E_i` and `σ' : F_j E_i ⇒ E_i F_j` are the sideways
crossings `KacMoody.sigma`, `KacMoody.sigma'`; `cw_n(i, λ)` and `ccw_n(i, λ)` are the bubbles
`KacMoody.cwOfDegree`, `KacMoody.ccwOfDegree` in a region `λ`, with `λ_i - 1 + n` and
`-λ_i - 1 + n` dots, fake when this number is negative.

1. The `sl₂` relations, for every colour `i`.
   (a) The zigzag identities of `η`, `ε` and those of `η'`, `ε'`, on `E_i` and on `F_i`.
   (b) A clockwise bubble with `m < λ_i - 1` dots is zero and the one with `λ_i - 1` dots is `1`;
   a counterclockwise bubble with `m < -λ_i - 1` dots is zero and the one with `-λ_i - 1` dots
   is `1`.
   (c) On `E_i 1_λ`, the curl with a clockwise loop, `(E_i η') ; (ψ F_i) ; (E_i ε)`, is
   `-∑_{f₁+f₂=-λ_i} y^f₁ ; (E_i cw_f₂(i, λ))`, and the curl with a counterclockwise loop,
   `(η E_i) ; (F_i ψ) ; (ε' E_i)`, is `∑_{f₁+f₂=λ_i+2} (ccw_f₂(i, λ + α_i) E_i) ; y^f₁`.
   (d) On `E_i F_i 1_λ`: `1 = -σ ; σ' + ∑_{f₁+f₂+f₃=λ_i-1} y^f₁ ; ε ; ccw_f₂(i, λ) ; η' ; y^f₃`. On
   `F_i E_i 1_λ`: `1 = -σ' ; σ + ∑_{f₁+f₂+f₃=-λ_i-1} y^f₁ ; ε' ; cw_f₂(i, λ) ; η ; y^f₃`. Here `y`
   is the dot on the strand `E_i`.
2. Cyclicity: the two rotations `(η F_i) ; y ; (F_i ε)` and `(F_i η') ; y ; (ε' F_i)` of a dot
   are the same endomorphism of `F_i 1_λ`, and the two rotations of the crossing of `E_i E_j`,
   one through the cups and caps `η`, `ε` and one through `η'`, `ε'`, are the same 2-morphism from
   `F_i F_j 1_λ` to `F_j F_i 1_λ`.
3. For `i ≠ j`: `σ ; σ' = 1` on `E_i F_j 1_λ` and `σ' ; σ = 1` on `F_j E_i 1_λ`.
4. The quiver Hecke relations on upward strands, with `d_ij = -a_ij`.
   (a) On `E_i E_j` with `i ≠ j`: `y₁ ; ψ₁ = ψ₁ ; y₂` and `y₂ ; ψ₁ = ψ₁ ; y₁`.
   (b) On `E_i E_i`: `y₁ ; ψ₁ - ψ₁ ; y₂ = 1` and `y₂ ; ψ₁ - ψ₁ ; y₁ = -1`.
   (c) On `E_i E_i`: `ψ₁ ; ψ₁ = 0`. On `E_i E_j` with `i ≠ j`: `ψ₁ ; ψ₁ = 1` if `a_ij = 0`, and
   `ψ₁ ; ψ₁ = y₁ ^ d_ij + y₂ ^ d_ji` otherwise.
   (d) On `E_i E_j E_l`: `ψ₁ ; ψ₂ ; ψ₁ = ψ₂ ; ψ₁ ; ψ₂` if `i ≠ l`, or `i = j`, or `a_ij = 0`. On
   `E_i E_j E_i` with `i ≠ j` and `a_ij ≠ 0`:
   `ψ₁ ; ψ₂ ; ψ₁ - ψ₂ ; ψ₁ ; ψ₂ = ∑_{a+b=d_ij-1} y₁ ^ a ; y₃ ^ b`.

A sum over the pairs or triples of natural numbers with a negative total is empty.

See more: khovanov-lauda-iii p.23
See more: khovanov-lauda-iii p.24
See more: khovanov-lauda-iii p.25
See more: khovanov-lauda-iii p.23
See more: khovanov-lauda-iii p.24
Convention: a relator at (λ, x, y) is read among diagrams x → y over λ (`PresentedBicategory`), so `1` is the identity of that word x, not one cell for all words; equality = difference of sides; `(Q(y₃,y₂) - Q(y₁,y₂))/(y₁ - y₃) = -∑ y₁^a y₃^b`; without `h i (α j) = a_ij` the family is empty. -/
def khovanovLaudaRel (C : QuantumGroup.CartanDatum I) (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  {ρ |
    (∀ i j, h i (α j) = C.cartan i j) ∧
    ((∃ i, x = [(1, i)] ∧ y = [(1, i)] ∧
      ρ = gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = [(-1, i)] ∧
      ρ = gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.counit i) [] - 1) ∨
    (∃ i, x = [(1, i)] ∧ y = [(1, i)] ∧
      ρ = gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = [(-1, i)] ∧
      ρ = gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.lcounit i) [(-1, i)] - 1) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) < h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCW k α lam i m) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) = h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCW k α lam i m - 1) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) < -h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCCW k α lam i m) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) = -h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCCW k α lam i m - 1) ∨
    (∃ i, x = [(1, i)] ∧ y = [(1, i)] ∧
      ρ = gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.counit i) [] +
        ∑ f ∈ dotSplits (-h i lam), gen k α lam [] (Gen.dot i) [] ^ f.1 *
          whisk k [(1, i)] [] (cwOfDegree k α h lam i f.2)) ∨
    (∃ i, x = [(1, i)] ∧ y = [(1, i)] ∧
      ρ = gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.lcounit i) [(1, i)] -
        ∑ f ∈ dotSplits (h i lam + 2),
          whisk k [] [(1, i)] (ccwOfDegree k α h (lam + α i) i f.2) *
            gen k α lam [] (Gen.dot i) [] ^ f.1) ∨
    (∃ i, x = [(1, i), (-1, i)] ∧ y = [(1, i), (-1, i)] ∧
      ρ = 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f ∈ dotSplits (h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f.1 * gen k α lam [] (Gen.counit i) [] *
            ccwOfDegree k α h lam i g.1 * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ g.2) ∨
    (∃ i, x = [(-1, i), (1, i)] ∧ y = [(-1, i), (1, i)] ∧
      ρ = 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ f ∈ dotSplits (-h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ f.1 * gen k α lam [] (Gen.lcounit i) [] *
            cwOfDegree k α h lam i g.1 * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ g.2) ∨
    (∃ i, x = [(-1, i)] ∧ y = [(-1, i)] ∧
      ρ = gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [(-1, i)] (Gen.counit i) [] -
        gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, i)]) ∨
    (∃ i j, x = [(-1, i), (-1, j)] ∧ y = [(-1, j), (-1, i)] ∧
      ρ = gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
          gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
          gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
          gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
          gen k α lam [(-1, j), (-1, i)] (Gen.counit j) [] -
        gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
          gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
          gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
          gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)]) ∨
    (∃ i j, i ≠ j ∧ x = [(1, i), (-1, j)] ∧ y = [(1, i), (-1, j)] ∧
      ρ = sigma k α lam i j * sigma' k α lam i j - 1) ∨
    (∃ i j, i ≠ j ∧ x = [(-1, j), (1, i)] ∧ y = [(-1, j), (1, i)] ∧
      ρ = sigma' k α lam i j * sigma k α lam i j - 1) ∨
    (∃ i j, i ≠ j ∧ x = [(1, i), (1, j)] ∧ y = [(1, j), (1, i)] ∧
      ρ = gen k α lam [] (Gen.dot i) [(1, j)] * gen k α lam [] (Gen.cross i j) [] -
        gen k α lam [] (Gen.cross i j) [] * gen k α lam [(1, j)] (Gen.dot i) []) ∨
    (∃ i j, i ≠ j ∧ x = [(1, i), (1, j)] ∧ y = [(1, j), (1, i)] ∧
      ρ = gen k α lam [(1, i)] (Gen.dot j) [] * gen k α lam [] (Gen.cross i j) [] -
        gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.dot j) [(1, i)]) ∨
    (∃ i, x = [(1, i), (1, i)] ∧ y = [(1, i), (1, i)] ∧
      ρ = gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] -
        gen k α lam [] (Gen.cross i i) [] * gen k α lam [(1, i)] (Gen.dot i) [] - 1) ∨
    (∃ i, x = [(1, i), (1, i)] ∧ y = [(1, i), (1, i)] ∧
      ρ = gen k α lam [(1, i)] (Gen.dot i) [] * gen k α lam [] (Gen.cross i i) [] -
        gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)] + 1) ∨
    (∃ i, x = [(1, i), (1, i)] ∧ y = [(1, i), (1, i)] ∧
      ρ = gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.cross i i) []) ∨
    (∃ i j, i ≠ j ∧ C.cartan i j = 0 ∧ x = [(1, i), (1, j)] ∧ y = [(1, i), (1, j)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] - 1) ∨
    (∃ i j, i ≠ j ∧ C.cartan i j ≠ 0 ∧ x = [(1, i), (1, j)] ∧ y = [(1, i), (1, j)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] -
        (gen k α lam [] (Gen.dot i) [(1, j)] ^ (-C.cartan i j).toNat +
          gen k α lam [(1, i)] (Gen.dot j) [] ^ (-C.cartan j i).toNat)) ∨
    (∃ i j l, (i ≠ l ∨ i = j ∨ C.cartan i j = 0) ∧
      x = [(1, i), (1, j), (1, l)] ∧ y = [(1, l), (1, j), (1, i)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [(1, l)] * gen k α lam [(1, j)] (Gen.cross i l) [] *
          gen k α lam [] (Gen.cross j l) [(1, i)] -
        gen k α lam [(1, i)] (Gen.cross j l) [] * gen k α lam [] (Gen.cross i l) [(1, j)] *
          gen k α lam [(1, l)] (Gen.cross i j) []) ∨
    (∃ i j, i ≠ j ∧ C.cartan i j ≠ 0 ∧
      x = [(1, i), (1, j), (1, i)] ∧ y = [(1, i), (1, j), (1, i)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [(1, i)] * gen k α lam [(1, j)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.cross j i) [(1, i)] -
        gen k α lam [(1, i)] (Gen.cross j i) [] * gen k α lam [] (Gen.cross i i) [(1, j)] *
          gen k α lam [(1, i)] (Gen.cross i j) [] -
        ∑ a ∈ Finset.range (-C.cartan i j).toNat,
          gen k α lam [] (Gen.dot i) [(1, j), (1, i)] ^ a *
            gen k α lam [(1, i), (1, j)] (Gen.dot i) [] ^ ((-C.cartan i j).toNat - 1 - a)))}

end KacMoody
