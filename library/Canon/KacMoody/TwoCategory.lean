/-
Kac–Moody 2-categories: Rouquier's 2-Kac–Moody algebra and the 2-category of Khovanov and Lauda.
-/
import Canon.Bicategory.Presented
import Canon.KLR.Algebra
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Module.NatInt
import Mathlib.CategoryTheory.ConcreteCategory.Bundled

/-!
# Kac–Moody 2-categories

Fix a commutative ring `k`, a set `I`, an abelian group `X` of weights with simple roots
`α i : X` and simple coroots `h i : X →+ ℤ`, and a matrix `Q i j` of polynomials in two
variables (`u = X 0`, `v = X 1`). This file defines, by generators and relations on top of
`PresentedBicategory`, two strict `k`-linear 2-categories with the weights as objects and the
words in the letters `E_i = (1, i)`, `F_i = (-1, i)` as 1-morphisms:

* `KacMoody.A k α h Q`, the 2-Kac–Moody algebra of Rouquier: dots and crossings on the `E_i`
  subject to the quiver Hecke relations, units and counits making `F_i` right dual to `E_i`,
  and two-sided inverses of the maps `σ_ij` (`i ≠ j`) and `ρ_{i,λ}`;
* `KacMoody.U k α h Q c`, the Kac–Moody 2-category in the presentation of Khovanov and Lauda,
  in Brundan's normalisation with bubble parameters `c lam i`: in addition to dots, crossings,
  units and counits there are units and counits making `F_i` left dual to `E_i`, and the
  relations are given explicitly.

The weights as objects are `KacMoody.A.obj`, `KacMoody.U.obj`; the generating 1-morphisms and
2-morphisms are `E`, `F`, `dot`, `cross`, `unit`, `counit` in the namespaces `KacMoody.A` and
`KacMoody.U`, and `KacMoody.U.lunit`, `KacMoody.U.lcounit`. As in the sources,
`E i lam mu hw` and `F i lam mu hw` are the 1-morphisms `E_i 1_λ` and `F_i 1_λ` starting at
`λ`; their target `μ` is named, with the proof `hw` that it is `λ + α_i`, respectively
`λ - α_i`, so that `F i (lam + α i) lam _` is the 1-morphism `F_i` arriving at `λ` and the
composite `F_i E_i 1_λ` is a 1-morphism from `λ` to `λ`. A unit or counit with the label `lam`
starts or ends at the identity 1-morphism `1_λ`.
The generators are the classes of the generators in any 2-category presented with the
generators `KacMoody.Gen` (`KacMoody.Presented.E`, …).

## Conventions

A word `[l₁, …, lₙ]` with source `λ` is the 1-morphism `l₁ ⋯ lₙ 1_λ`: the last letter acts
first. In a product `m * n` of diagrams `m` comes first. `gen k α lam u g v` is the generator
`g` with the word `u` on its left and the word `v` on its right, over the base weight `lam`;
the weight labelling `g` is then `v · lam`.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The letters: `(1, i)` stands for `E_i` and `(-1, i)` for `F_i`. -/
abbrev Letter (I : Type u) : Type u := ℤˣ × I

/-- The action of the letters on the weights: `E_i` adds the simple root `α i` and `F_i`
subtracts it. -/
def act (α : I → X) (l : Letter I) (lam : X) : X := lam + ((l.1 : ℤˣ) : ℤ) • α l.2

/-- The generating 2-morphisms: a dot `(i, λ)` on `E_i 1_λ`, a crossing `(i, j, λ)` from
`E_i E_j 1_λ` to `E_j E_i 1_λ`, a unit `(i, λ)` from `1_λ` to `F_i E_i 1_λ`, a counit `(i, λ)`
from `E_i F_i 1_λ` to `1_λ`, and further generators taken from `Ex`. -/
abbrev Gen (I : Type u) (X : Type v) (Ex : Type w') : Type (max u v w') :=
  (I × X) ⊕ (I × I × X) ⊕ (I × X) ⊕ (I × X) ⊕ Ex

section Generators

variable {Ex : Type w'}

/-- The dot `x_{i,λ}` on the strand `E_i 1_λ`. -/
def Gen.dot (i : I) (lam : X) : Gen I X Ex := Sum.inl (i, lam)

/-- The crossing `τ_{ij,λ}` from `E_i E_j 1_λ` to `E_j E_i 1_λ`. -/
def Gen.cross (i j : I) (lam : X) : Gen I X Ex := Sum.inr (Sum.inl (i, j, lam))

/-- The unit `η_{i,λ}` from `1_λ` to `F_i E_i 1_λ`. -/
def Gen.unit (i : I) (lam : X) : Gen I X Ex := Sum.inr (Sum.inr (Sum.inl (i, lam)))

/-- The counit `ε_{i,λ}` from `E_i F_i 1_λ` to `1_λ`. -/
def Gen.counit (i : I) (lam : X) : Gen I X Ex := Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))

/-- A further generator. -/
def Gen.extra (e : Ex) : Gen I X Ex := Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))

/-- The weight of the region on the right of a generator. -/
def Gen.reg (regEx : Ex → X) : Gen I X Ex → X
  | Sum.inl (_, lam) => lam
  | Sum.inr (Sum.inl (_, _, lam)) => lam
  | Sum.inr (Sum.inr (Sum.inl (_, lam))) => lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, lam)))) => lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => regEx e

/-- The word at which a generator starts. -/
def Gen.dom (domEx : Ex → List (Letter I)) : Gen I X Ex → List (Letter I)
  | Sum.inl (i, _) => [(1, i)]
  | Sum.inr (Sum.inl (i, j, _)) => [(1, i), (1, j)]
  | Sum.inr (Sum.inr (Sum.inl _)) => []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _)))) => [(1, i), (-1, i)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => domEx e

/-- The word at which a generator ends. -/
def Gen.cod (codEx : Ex → List (Letter I)) : Gen I X Ex → List (Letter I)
  | Sum.inl (i, _) => [(1, i)]
  | Sum.inr (Sum.inl (i, j, _)) => [(1, j), (1, i)]
  | Sum.inr (Sum.inr (Sum.inl (i, _))) => [(-1, i), (1, i)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => codEx e

variable (k : Type w) [CommRing k] (α : I → X)

/-- The one-layer diagram over the base weight `lam` in which the generator `g μ` stands
between the words `u` and `v`; here `μ = v · lam` is the weight of the region on the right of
the generator. -/
def gen (lam : X) (u : List (Letter I)) (g : X → Gen I X Ex) (v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  FreeAlgebra.ι k (u, g (wordAct (act α) v lam), v)

/-- The sideways crossing `σ_{ij,λ}` from `E_i F_j 1_λ` to `F_j E_i 1_λ`: a unit of `j` on the
left, the crossing `τ_ji` in the middle, and a counit of `j` on the right. -/
def sigma (lam : X) (i j : I) : PreCell k (Letter I) (Gen I X Ex) :=
  gen k α lam [] (Gen.unit j) [(1, i), (-1, j)] *
    gen k α lam [(-1, j)] (Gen.cross j i) [(-1, j)] *
    gen k α lam [(-1, j), (1, i)] (Gen.counit j) []

/-- The relations common to both 2-categories, over the base weight `lam`, between the words
`x` and `y`; each member `ρ` stands for the relation `ρ = 0`.

Quiver Hecke relations, with `x₁`, `x₂`, `x₃` the dots on the first, second and third strand:

* on `E_i E_j`: `τ_ij ; τ_ji = Q_ji(x₂, x₁)`;
* from `E_i E_j` to `E_j E_i`: `x₁ ; τ_ij - τ_ij ; x₂ = δ_ij` and `x₂ ; τ_ij - τ_ij ; x₁ = -δ_ij`;
* from `E_i E_j E_l` to `E_l E_j E_i`: the two ways of crossing all three strands differ by
  `(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)` if `i = l`, and agree otherwise.

Duality: `(E_i η_{i,λ}) ; (ε_{i,λ+α_i} E_i) = 1` and `(η_{i,λ-α_i} F_i) ; (F_i ε_{i,λ}) = 1`.

See more: rouquier-2-kac-moody p.32
See more: rouquier-2-kac-moody p.34
Convention: `f ; g` is `f` followed by `g`. In each relation the first variable of `Q_st` is the dot on a strand `E_s` and the second the dot on a strand `E_t`, as in (1) and (2) of the source; `Q` may be any matrix, and the source's has `Q_st(u, v) = Q_ts(v, u)`. -/
def coreRel (Q : I → I → MvPolynomial (Fin 2) k) (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X Ex)) :=
  {ρ |
    (∃ i j, x = [(1, i), (1, j)] ∧ y = [(1, i), (1, j)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] -
        KLRAlgebra.evalTwo (Q j i) 1 (gen k α lam [(1, i)] (Gen.dot j) [])
          (gen k α lam [] (Gen.dot i) [(1, j)])) ∨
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
    (∃ i j l, i ≠ l ∧ x = [(1, i), (1, j), (1, l)] ∧ y = [(1, l), (1, j), (1, i)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [(1, l)] * gen k α lam [(1, j)] (Gen.cross i l) [] *
          gen k α lam [] (Gen.cross j l) [(1, i)] -
        gen k α lam [(1, i)] (Gen.cross j l) [] * gen k α lam [] (Gen.cross i l) [(1, j)] *
          gen k α lam [(1, l)] (Gen.cross i j) []) ∨
    (∃ i j, x = [(1, i), (1, j), (1, i)] ∧ y = [(1, i), (1, j), (1, i)] ∧
      ρ = gen k α lam [] (Gen.cross i j) [(1, i)] * gen k α lam [(1, j)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.cross j i) [(1, i)] -
        gen k α lam [(1, i)] (Gen.cross j i) [] * gen k α lam [] (Gen.cross i i) [(1, j)] *
          gen k α lam [(1, i)] (Gen.cross i j) [] -
        KLRAlgebra.divDiff (Q i j) 1 (gen k α lam [] (Gen.dot i) [(1, j), (1, i)])
          (gen k α lam [(1, i)] (Gen.dot j) [(1, i)])
          (gen k α lam [(1, i), (1, j)] (Gen.dot i) [])) ∨
    (∃ i, x = [(1, i)] ∧ y = [(1, i)] ∧
      ρ = gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = [(-1, i)] ∧
      ρ = gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.counit i) [] - 1)}

end Generators

section Rouquier

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)

/-- The further generators of Rouquier's 2-category, the entries of the inverses of the maps
`σ_ij` and `ρ_{i,λ}`: a 2-morphism `(i, j, λ)` from `F_j E_i 1_λ` to `E_i F_j 1_λ`; for
`n < ⟨h_i, λ⟩` a 2-morphism `((i, λ), n)` from `1_λ` to `E_i F_i 1_λ`; and for
`n < -⟨h_i, λ⟩` a 2-morphism `((i, λ), n)` from `F_i E_i 1_λ` to `1_λ`. -/
abbrev InvGen : Type (max u v) :=
  (I × I × X) ⊕ (Σ p : I × X, Fin (h p.1 p.2).toNat) ⊕ (Σ p : I × X, Fin (-h p.1 p.2).toNat)

/-- The weight of the region on the right of a further generator of Rouquier's 2-category. -/
def invReg : InvGen h → X
  | Sum.inl (_, _, lam) => lam
  | Sum.inr (Sum.inl ⟨(_, lam), _⟩) => lam
  | Sum.inr (Sum.inr ⟨(_, lam), _⟩) => lam

/-- The word at which a further generator of Rouquier's 2-category starts. -/
def invDom : InvGen h → List (Letter I)
  | Sum.inl (i, j, _) => [(-1, j), (1, i)]
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ⟨(i, _), _⟩) => [(-1, i), (1, i)]

/-- The word at which a further generator of Rouquier's 2-category ends. -/
def invCod : InvGen h → List (Letter I)
  | Sum.inl (i, j, _) => [(1, i), (-1, j)]
  | Sum.inr (Sum.inl ⟨(i, _), _⟩) => [(1, i), (-1, i)]
  | Sum.inr (Sum.inr _) => []

/-- The generator `ψ_{ij,λ}` from `F_j E_i 1_λ` to `E_i F_j 1_λ`, as a one-layer diagram. -/
def psi (lam : X) (i j : I) : PreCell k (Letter I) (Gen I X (InvGen h)) :=
  FreeAlgebra.ι k ([], Gen.extra (Sum.inl (i, j, lam)), [])

/-- The generator `φ_{i,λ,n}` from `1_λ` to `E_i F_i 1_λ`, as a one-layer diagram. -/
def phi (lam : X) (i : I) (n : Fin (h i lam).toNat) : PreCell k (Letter I) (Gen I X (InvGen h)) :=
  FreeAlgebra.ι k ([], Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩)), [])

/-- The generator `χ_{i,λ,n}` from `F_i E_i 1_λ` to `1_λ`, as a one-layer diagram. -/
def chi (lam : X) (i : I) (n : Fin (-h i lam).toNat) :
    PreCell k (Letter I) (Gen I X (InvGen h)) :=
  FreeAlgebra.ι k ([], Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩)), [])

/-- The relations that make the further generators of Rouquier's 2-category inverse to the
maps `σ_ij` and `ρ_{i,λ}`, over the base weight `lam`. Write `ψ`, `φ_n`, `χ_n` for the further
generators, `x` for the dot on the strand `E_i` of `E_i F_i 1_λ` or of `F_i E_i 1_λ`, `η` and
`ε` for the unit and the counit at `λ`, and `d = ⟨h_i, λ⟩`.

* For `i ≠ j`: `σ_ij ; ψ_ij = 1` and `ψ_ij ; σ_ij = 1`.
* For `i = j`, the row `(ψ, φ_0, …, φ_{d-1})` is inverse to the column `ρ_{i,λ}` with entries
  `σ_ii` and `x^n ; ε` (`n < d`): `σ ; ψ + ∑_n x^n ; ε ; φ_n = 1`, `ψ ; σ = 1`,
  `ψ ; x^n ; ε = 0`, `φ_n ; σ = 0` and `φ_n ; x^m ; ε = δ_mn`.
* For `i = j`, the column `(ψ, χ_0, …, χ_{-d-1})` is inverse to the row `ρ_{i,λ}` with entries
  `σ_ii` and `η ; x^n` (`n < -d`): `ψ ; σ + ∑_n χ_n ; η ; x^n = 1`, `σ ; ψ = 1`, `σ ; χ_n = 0`,
  `η ; x^n ; ψ = 0` and `η ; x^m ; χ_n = δ_mn`.

At most one of the two families `φ`, `χ` is non-empty, so the first relation of each group
holds for every `d`.

See more: rouquier-2-kac-moody p.34
Convention: inverting a map to or from a direct sum of 1-morphisms means adjoining the entries of an inverse matrix. -/
def invRel (lam : X) (x y : List (Letter I)) : Set (PreCell k (Letter I) (Gen I X (InvGen h))) :=
  {ρ |
    (∃ i j, i ≠ j ∧ x = [(1, i), (-1, j)] ∧ y = [(1, i), (-1, j)] ∧
      ρ = sigma k α lam i j * psi k h lam i j - 1) ∨
    (∃ i j, i ≠ j ∧ x = [(-1, j), (1, i)] ∧ y = [(-1, j), (1, i)] ∧
      ρ = psi k h lam i j * sigma k α lam i j - 1) ∨
    (∃ i, x = [(1, i), (-1, i)] ∧ y = [(1, i), (-1, i)] ∧
      ρ = sigma k α lam i i * psi k h lam i i +
        ∑ n : Fin (h i lam).toNat, gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
          gen k α lam [] (Gen.counit i) [] * phi k h lam i n - 1) ∨
    (∃ i, x = [(-1, i), (1, i)] ∧ y = [(-1, i), (1, i)] ∧
      ρ = psi k h lam i i * sigma k α lam i i +
        ∑ n : Fin (-h i lam).toNat, chi k h lam i n * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1) ∨
    (∃ i, ∃ n : Fin (h i lam).toNat, x = [(-1, i), (1, i)] ∧ y = [] ∧
      ρ = psi k h lam i i * gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
        gen k α lam [] (Gen.counit i) []) ∨
    (∃ i, ∃ n : Fin (h i lam).toNat, x = [] ∧ y = [(-1, i), (1, i)] ∧
      ρ = phi k h lam i n * sigma k α lam i i) ∨
    (∃ i, ∃ m n : Fin (h i lam).toNat, m ≠ n ∧ x = [] ∧ y = [] ∧
      ρ = phi k h lam i n * gen k α lam [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
        gen k α lam [] (Gen.counit i) []) ∨
    (∃ i, ∃ n : Fin (h i lam).toNat, x = [] ∧ y = [] ∧
      ρ = phi k h lam i n * gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
        gen k α lam [] (Gen.counit i) [] - 1) ∨
    (∃ i, ∃ n : Fin (-h i lam).toNat, x = [(1, i), (-1, i)] ∧ y = [] ∧
      ρ = sigma k α lam i i * chi k h lam i n) ∨
    (∃ i, ∃ n : Fin (-h i lam).toNat, x = [] ∧ y = [(1, i), (-1, i)] ∧
      ρ = gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) *
        psi k h lam i i) ∨
    (∃ i, ∃ m n : Fin (-h i lam).toNat, m ≠ n ∧ x = [] ∧ y = [] ∧
      ρ = gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) *
        chi k h lam i n) ∨
    (∃ i, ∃ n : Fin (-h i lam).toNat, x = [] ∧ y = [] ∧
      ρ = gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) *
        chi k h lam i n - 1)}

end Rouquier

open CategoryTheory Bicategory in
/-- The 2-Kac–Moody algebra `A` of Rouquier for the weights `X`, the simple roots `α i`, the
simple coroots `h i` and the matrix `Q`: the strict `k`-linear 2-category whose objects are the
weights, whose 1-morphisms are the words in the letters `E_i` (from `λ` to `λ + α i`) and
`F_i` (from `λ` to `λ - α i`), and whose 2-morphisms are generated by dots `x_{i,λ}` on
`E_i 1_λ`, crossings `τ_{ij,λ}` from `E_i E_j 1_λ` to `E_j E_i 1_λ`, units `η_{i,λ}` from `1_λ`
to `F_i E_i 1_λ` and counits `ε_{i,λ}` from `E_i F_i 1_λ` to `1_λ`, subject to the quiver Hecke
relations for `Q` and to the relations saying that `F_i` is right dual to `E_i`
(`KacMoody.coreRel`), together with two-sided inverses of the sideways crossings
`σ_ij : E_i F_j 1_λ → F_j E_i 1_λ` for `i ≠ j` and of the maps `ρ_{i,λ}`, which go from
`E_i F_i 1_λ` to the sum of `F_i E_i 1_λ` and `⟨h_i, λ⟩` copies of `1_λ` when `⟨h_i, λ⟩ ≥ 0`,
and from the sum of `E_i F_i 1_λ` and `-⟨h_i, λ⟩` copies of `1_λ` to `F_i E_i 1_λ` when
`⟨h_i, λ⟩ ≤ 0`. The entries of the inverses are adjoined as generators (`KacMoody.InvGen`) with
the relations `KacMoody.invRel`.

The value is the type of the objects bundled with its structure: the strict 2-category, the
`k`-module structures on the 2-morphisms for which vertical composition is bilinear, and the
`k`-bilinearity of horizontal composition. The instances `KacMoody.A.bicategory`,
`KacMoody.A.strict`, `KacMoody.A.homPreadditive` and `KacMoody.A.homLinear` are the components
of this bundle.

See more: rouquier-2-kac-moody p.34
See more: rouquier-2-kac-moody p.32
Convention: inverting a map to or from a direct sum means adjoining the entries of an inverse matrix; the diagonal `Q i i` is meant to be zero. -/
def A (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) :
    Bundled fun C : Type v => (_ : Bicategory.{max u v w, u} C) ×' (_ : Bicategory.Strict C) ×'
      (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' (_ : ∀ a b : C, Linear k (a ⟶ b)) ×'
      ((∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
          f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
        ∀ {a b c : C} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
          (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g) :=
  ⟨PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y,
    PresentedBicategory.bicategory, PresentedBicategory.strict,
    PresentedBicategory.homPreadditive, PresentedBicategory.homLinear,
    PresentedBicategory.whiskerLeft_smul_add, PresentedBicategory.smul_add_whiskerRight⟩

section KhovanovLauda

/-- The further generators of the 2-category of Khovanov and Lauda: the unit `(i, λ)` from
`1_λ` to `E_i F_i 1_λ` (left summand) and the counit `(i, λ)` from `F_i E_i 1_λ` to `1_λ`
(right summand) of the second duality, in which `F_i` is left dual to `E_i`. -/
abbrev LeftGen (I : Type u) (X : Type v) : Type (max u v) := (I × X) ⊕ (I × X)

/-- The weight of the region on the right of a unit or counit of the second duality. -/
def leftReg : LeftGen I X → X
  | Sum.inl (_, lam) => lam
  | Sum.inr (_, lam) => lam

/-- The word at which a unit or counit of the second duality starts. -/
def leftDom : LeftGen I X → List (Letter I)
  | Sum.inl _ => []
  | Sum.inr (i, _) => [(-1, i), (1, i)]

/-- The word at which a unit or counit of the second duality ends. -/
def leftCod : LeftGen I X → List (Letter I)
  | Sum.inl (i, _) => [(1, i), (-1, i)]
  | Sum.inr _ => []

/-- The unit `η'_{i,λ}` from `1_λ` to `E_i F_i 1_λ`. -/
def Gen.lunit (i : I) (lam : X) : Gen I X (LeftGen I X) := Gen.extra (Sum.inl (i, lam))

/-- The counit `ε'_{i,λ}` from `F_i E_i 1_λ` to `1_λ`. -/
def Gen.lcounit (i : I) (lam : X) : Gen I X (LeftGen I X) := Gen.extra (Sum.inr (i, lam))

variable (k : Type w) [CommRing k] (α : I → X)

/-- The sideways crossing `σ'_{ij,λ}` from `F_j E_i 1_λ` to `E_i F_j 1_λ`: a unit `η'` of `j`
on the right, the crossing `τ_ij` in the middle, and a counit `ε'` of `j` on the left. -/
def sigma' (lam : X) (i j : I) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α lam [(-1, j), (1, i)] (Gen.lunit j) [] *
    gen k α lam [(-1, j)] (Gen.cross i j) [(-1, j)] *
    gen k α lam [] (Gen.lcounit j) [(1, i), (-1, j)]

/-- The clockwise bubble of colour `i` with `m` dots in the region `λ`: the unit `η'_{i,λ}`,
then `m` dots on the strand `E_i`, then the counit `ε_{i,λ}`. -/
def bubbleCW (lam : X) (i : I) (m : ℕ) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α lam [] (Gen.lunit i) [] * gen k α lam [] (Gen.dot i) [(-1, i)] ^ m *
    gen k α lam [] (Gen.counit i) []

/-- The counterclockwise bubble of colour `i` with `m` dots in the region `λ`: the unit
`η_{i,λ}`, then `m` dots on the strand `E_i`, then the counit `ε'_{i,λ}`. -/
def bubbleCCW (lam : X) (i : I) (m : ℕ) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ m *
    gen k α lam [] (Gen.lcounit i) []

/-- `invSeries k c q n a` is, for `a < n`, the coefficient `p_a` of the power series `p` with
constant term `c` determined by `p_j = -c ∑_{a < j} p_a q_{j-a}` for `j ≥ 1`; when `c` is
invertible and `q` has constant term `c⁻¹` this says `p * q = 1`. It is zero for `a ≥ n`. -/
noncomputable def invSeries {B : Type*} [Ring B] [Algebra k B] (c : k) (q : ℕ → B) (n : ℕ) :
    ℕ → B :=
  Nat.rec 0 (fun m p => Function.update p m
    (if m = 0 then algebraMap k B c else -(c • ∑ a ∈ Finset.range m, p a * q (m - a)))) n

/-- With no coefficient computed, `invSeries` is zero. -/
theorem invSeries_zero {B : Type*} [Ring B] [Algebra k B] (c : k) (q : ℕ → B) (a : ℕ) :
    invSeries k c q 0 a = 0 :=
  rfl

/-- The coefficient of degree `n` is computed from those of lower degree. -/
theorem invSeries_succ {B : Type*} [Ring B] [Algebra k B] (c : k) (q : ℕ → B) (n : ℕ) :
    invSeries k c q (n + 1) = Function.update (invSeries k c q n) n
      (if n = 0 then algebraMap k B c
        else -(c • ∑ a ∈ Finset.range n, invSeries k c q n a * q (n - a))) :=
  rfl

variable (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

/-- The clockwise bubble of colour `i` in the region `λ` whose number of dots exceeds
`⟨h_i, λ⟩ - 1` by `a`. When that number `⟨h_i, λ⟩ - 1 + a` is negative this is a fake bubble:
the coefficient of `t^a` in the inverse of the series of the counterclockwise bubbles, whose
constant term is `c lam i`. -/
noncomputable def cwBubble (lam : X) (i : I) (a : ℕ) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  if 0 ≤ h i lam - 1 + a then bubbleCW k α lam i (h i lam - 1 + a).toNat
  else invSeries k (c lam i : k) (fun b => bubbleCCW k α lam i (-h i lam - 1 + b).toNat) (a + 1) a

/-- The counterclockwise bubble of colour `i` in the region `λ` whose number of dots exceeds
`-⟨h_i, λ⟩ - 1` by `b`. When that number `-⟨h_i, λ⟩ - 1 + b` is negative this is a fake bubble:
the coefficient of `t^b` in the inverse of the series of the clockwise bubbles, whose constant
term is the inverse of `c lam i`. -/
noncomputable def ccwBubble (lam : X) (i : I) (b : ℕ) : PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  if 0 ≤ -h i lam - 1 + b then bubbleCCW k α lam i (-h i lam - 1 + b).toNat
  else invSeries k (((c lam i)⁻¹ : kˣ) : k)
    (fun a => bubbleCW k α lam i (h i lam - 1 + a).toNat) (b + 1) b

variable {k} in
/-- The bubble parameters `c` are compatible with the matrix `Q`: `c (μ + α i) i = c μ i` and, for
`i ≠ j`, `c (μ + α j) i = t_ij * c μ i` for every weight `μ`, where `t_ij` is the coefficient of
`u ^ (-⟨h_i, α_j⟩)` in `Q i j`.

See more: Brundan (2016), On the definition of Kac-Moody 2-category, Section 1
Convention: `t_ii = 1`; the exponent `-⟨h_i, α_j⟩` is meant for a Cartan datum, where it is not negative for `i ≠ j`, and a negative one is read as `0`. -/
def IsBubbleCompatible : Prop :=
  (∀ (mu : X) (i : I), c (mu + α i) i = c mu i) ∧
    ∀ (mu : X) (i j : I), i ≠ j →
      (c (mu + α j) i : k) = (Q i j).coeff (Finsupp.single 0 (-h i (α j)).toNat) * c mu i

variable {k α h Q c} in
/-- Units `c` with `c (μ + α j) i = t i j * c μ i` are compatible with `Q` when `t i i = 1`, the
simple roots and coroots pair to the matrix `a` and, for `i ≠ j`, `t i j` is the coefficient of
`u ^ (-a i j)` in `Q i j`. -/
theorem isBubbleCompatible_of_scalars {a : I → I → ℤ} (hα : ∀ i j, h i (α j) = a i j)
    {t : I → I → kˣ}
    (ht : ∀ i j, i ≠ j → (Q i j).coeff (Finsupp.single 0 (-a i j).toNat) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1) (hc : ∀ mu i j, c (mu + α j) i = t i j * c mu i) :
    IsBubbleCompatible α h Q c :=
  ⟨fun mu i => by rw [hc, ht₁, one_mul],
    fun mu i j hij => by rw [hc, Units.val_mul, hα, ht i j hij]⟩

/-- For one colour the constant bubble parameters are compatible with every matrix `Q`. -/
instance instFactIsBubbleCompatibleConst [Subsingleton I] (r : kˣ) :
    Fact (IsBubbleCompatible α h Q fun _ _ => r) :=
  ⟨fun _ _ => rfl, fun _ i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- The relations that `KacMoody.U` adds to the quiver Hecke relations and the first duality
(`KacMoody.coreRel`), over the base weight `lam`, with the bubble parameters `c`; each member
`ρ` stands for `ρ = 0`. Here `d = ⟨h_i, λ⟩`, `x` is a dot on `E_i`, and `[a]⁺`, `[b]⁻` are the
bubbles `cwBubble`, `ccwBubble` in the region `λ`.

* Second duality: `(η' E_i) ; (E_i ε') = 1` on `E_i 1_λ` and `(F_i η') ; (ε' F_i) = 1` on
  `F_i 1_λ`.
* Cyclicity: the mates of a dot under `η, ε` and under `η', ε'` are the same endomorphism of
  `F_i 1_λ`; likewise the two mates of `τ_ij` from `F_i F_j 1_λ` to `F_j F_i 1_λ`.
* Bubbles: a clockwise bubble with `m < d - 1` dots is zero, with `d - 1` dots it is `c lam i`;
  a counterclockwise one with `m < -d - 1` dots is zero, with `-d - 1` dots it is `(c lam i)⁻¹`.
* Mixed relations, for `i ≠ j`: `σ_ij ; σ'_ij = 1` and `σ'_ij ; σ_ij = 1`.
* Curls on `E_i 1_λ`: `(E_i η') ; (τ_ii F_i) ; (E_i ε) = -∑_{f₁+f₂=-d} x^f₁ ; (E_i [f₂]⁺)`, and
  `(η E_i) ; (F_i τ_ii) ; (ε' E_i) = ∑_{g₁+g₂=d'} ([g₂]⁻ E_i) ; x^g₁`, with bubbles in the
  region `λ + α_i` and `d' = ⟨h_i, λ + α_i⟩`.
* On `E_i F_i 1_λ`: `1 = -σ_ii ; σ'_ii + ∑_{f₁+f₂+f₃=d-1} x^f₁ ; ε ; [f₂]⁻ ; η' ; x^f₃`.
* On `F_i E_i 1_λ`: `1 = -σ'_ii ; σ_ii + ∑_{g₁+g₂+g₃=-d-1} x^g₁ ; ε' ; [g₂]⁺ ; η ; x^g₃`. -/
def extendedRel (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  {ρ |
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = x ∧
      ρ = gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.lcounit i) [(-1, i)] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = x ∧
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
    (∃ i, ∃ m : ℕ, (m : ℤ) < h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCW k α lam i m) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) = h i lam - 1 ∧ x = [] ∧ y = [] ∧
      ρ = bubbleCW k α lam i m - algebraMap k _ (c lam i : k)) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) < -h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCCW k α lam i m) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) = -h i lam - 1 ∧ x = [] ∧ y = [] ∧
      ρ = bubbleCCW k α lam i m - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) ∨
    (∃ i j, i ≠ j ∧ x = [(1, i), (-1, j)] ∧ y = x ∧
      ρ = sigma k α lam i j * sigma' k α lam i j - 1) ∨
    (∃ i j, i ≠ j ∧ x = [(-1, j), (1, i)] ∧ y = x ∧
      ρ = sigma' k α lam i j * sigma k α lam i j - 1) ∨
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.counit i) [] +
        ∑ f ∈ Finset.range (1 - h i lam).toNat,
          gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
            whisk k [(1, i)] [] (cwBubble k α h c lam i f)) ∨
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.lcounit i) [(1, i)] -
        ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
          whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g) *
            gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g)) ∨
    (∃ i, x = [(1, i), (-1, i)] ∧ y = x ∧
      ρ = 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) ∨
    (∃ i, x = [(-1, i), (1, i)] ∧ y = x ∧
      ρ = 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂))}

end KhovanovLauda

open CategoryTheory Bicategory in
/-- The Kac–Moody 2-category of Khovanov and Lauda, in the form of Brundan, for the weights `X`,
the simple roots `α i`, the simple coroots `h i`, the matrix `Q` and bubble parameters `c lam i`
that are compatible with `Q` (`KacMoody.IsBubbleCompatible`): the strict `k`-linear 2-category
whose objects are the weights, whose 1-morphisms from `λ` to `μ` are the words in the letters
`E_i` (adding `α i`) and `F_i` (subtracting `α i`) that carry `λ` to `μ`, and whose 2-morphisms
are the `k`-linear combinations of the diagrams built from dots `x_{i,λ}` on `E_i 1_λ`, crossings
`τ_{ij,λ}` from `E_i E_j 1_λ` to `E_j E_i 1_λ`, and cups and caps `η_{i,λ}` from `1_λ` to
`F_i E_i 1_λ`, `ε_{i,λ}` from `E_i F_i 1_λ` to `1_λ`, `η'_{i,λ}` from `1_λ` to `E_i F_i 1_λ` and
`ε'_{i,λ}` from `F_i E_i 1_λ` to `1_λ`, modulo the quiver Hecke relations for `Q` and the first
duality (`KacMoody.coreRel`), and the second duality, the cyclicity and the bubble, mixed and
extended `sl₂` relations (`KacMoody.extendedRel`).

A 1-morphism is one word, a sequence of signed vertices: no formal direct sums and no grading
shifts of 1-morphisms are adjoined here. The degrees of the diagrams form a grading of the
2-morphisms, `KacMoody.U.grading`. The statements about `U` assume a Cartan datum with
`⟨h_i, α_j⟩ = a_ij`, `Q i i = 0` and unit coefficients `t_ij`.

The value is the type of the objects bundled with its structure: the strict 2-category, the
`k`-module structures on the 2-morphisms for which vertical composition is bilinear, and the
`k`-bilinearity of horizontal composition. The instances `KacMoody.U.bicategory`,
`KacMoody.U.strict`, `KacMoody.U.homPreadditive` and `KacMoody.U.homLinear` are the components
of this bundle.

See more: webster-knot-invariants-higher-rep p.9
See more: webster-knot-invariants-higher-rep p.8
See more: webster-knot-invariants-higher-rep p.7
See more: Brundan (2016), On the definition of Kac-Moody 2-category, Section 1
Convention: Defs 2.3–2.4 in Brundan's normalisation: units `c`, `c(λ+α_j,i) = t_ij c(λ,i)`, crossings cyclic, mixed scalars 1, degree-0 bubbles `c^±1`; η'/c, c·ε' give Webster's relations (KL: all c = 1). Last letter acts first, as in KL (Webster mirrors). Any `α`, `h`, `Q`: a generalisation. -/
def U (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
    [Fact (IsBubbleCompatible α h Q c)] :
    Bundled fun C : Type v => (_ : Bicategory.{max u v w, u} C) ×' (_ : Bicategory.Strict C) ×'
      (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' (_ : ∀ a b : C, Linear k (a ⟶ b)) ×'
      ((∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
          f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
        ∀ {a b c : C} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
          (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g) :=
  ⟨PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y,
    PresentedBicategory.bicategory, PresentedBicategory.strict,
    PresentedBicategory.homPreadditive, PresentedBicategory.homLinear,
    PresentedBicategory.whiskerLeft_smul_add, PresentedBicategory.smul_add_whiskerRight⟩

section Cells

open CategoryTheory

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The letter `E_i` adds the simple root `α i`. -/
@[simp]
theorem act_one (i : I) (lam : X) : act α (1, i) lam = lam + α i := by
  simp [act]

/-- The letter `F_i` subtracts the simple root `α i`. -/
@[simp]
theorem act_neg_one (i : I) (lam : X) : act α (-1, i) lam = lam - α i := by
  simp [act, sub_eq_add_neg]

/-- A dot between the words `u` and `v` is a diagram. -/
theorem gen_dot_mem_cells (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    gen k α lam u (Gen.dot i) v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ [(1, i)] ++ v) (u ++ [(1, i)] ++ v) :=
  ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩

/-- A crossing between the words `u` and `v` is a diagram. -/
theorem gen_cross_mem_cells (lam : X) (u : List (Letter I)) (i j : I) (v : List (Letter I)) :
    gen k α lam u (Gen.cross i j) v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ [(1, i), (1, j)] ++ v) (u ++ [(1, j), (1, i)] ++ v) :=
  ι_mem_cells ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.cross, wordAct, add_right_comm], rfl, rfl⟩

/-- A unit between the words `u` and `v` is a diagram. -/
theorem gen_unit_mem_cells (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    gen k α lam u (Gen.unit i) v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ v) (u ++ [(-1, i), (1, i)] ++ v) :=
  ι_mem_cells ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.unit, wordAct], by simp [Gen.dom, Gen.unit],
    rfl⟩

/-- A counit between the words `u` and `v` is a diagram. -/
theorem gen_counit_mem_cells (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    gen k α lam u (Gen.counit i) v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ [(1, i), (-1, i)] ++ v) (u ++ v) :=
  ι_mem_cells ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.counit, wordAct], rfl,
    by simp [Gen.cod, Gen.counit, isDiag_nil_iff]⟩

namespace Presented

/-- The one-letter word `E_i` as a 1-morphism from `λ` to `λ + α_i`, in any 2-category presented
with the generators `KacMoody.Gen`. -/
def E (i : I) (lam : X) :
    (mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
      mk (lam + α i) :=
  homMk [(1, i)] (by simp [wordAct])

/-- The one-letter word `F_i` as a 1-morphism from `λ + α_i` to `λ`, in any 2-category presented
with the generators `KacMoody.Gen`. -/
def F (i : I) (lam : X) :
    (mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx)
      R) ⟶ mk lam :=
  homMk [(-1, i)] (by simp [wordAct])

open Classical in
/-- The class of `m` as a 2-morphism from `f` to `g`, when `m` is a span of diagrams from the
word of `f` to the word of `g`; it is set to zero when `m` is not such a span, which does not
happen for the generating 2-morphisms below (`KacMoody.Presented.dot_eq_cell` and the
following). -/
noncomputable def cellOf
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    (f g : a ⟶ b) (m : PreCell k (Letter I) (Gen I X Ex)) : f ⟶ g :=
  if hm : m ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 g.1 then
    cell f g m hm
  else 0

/-- On a span of diagrams between the two words, `cellOf` is its class. -/
theorem cellOf_eq_cell
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    {f g : a ⟶ b} {m : PreCell k (Letter I) (Gen I X Ex)}
    (hm : m ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 g.1) :
    cellOf f g m = cell f g m hm :=
  dif_pos hm

/-- Outside the spans of diagrams between the two words, `cellOf` is zero. -/
theorem cellOf_eq_zero
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    {f g : a ⟶ b} {m : PreCell k (Letter I) (Gen I X Ex)}
    (hm : m ∉ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 g.1) :
    cellOf f g m = 0 :=
  dif_neg hm

/-- The class of the dot `x_{i,λ}`, an endomorphism of the word `E_i` at `λ`. -/
noncomputable def dot (i : I) (lam : X) :
    (E i lam : (mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) R) ⟶ mk (lam + α i)) ⟶ E i lam :=
  cellOf _ _ (gen k α lam [] (Gen.dot i) [])

/-- The dot is the class of a one-layer diagram from the word `E_i` to itself. -/
theorem dot_eq_cell (i : I) (lam : X) :
    (dot i lam : (E i lam : (mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk (lam + α i)) ⟶ E i lam) =
      cell (E i lam) (E i lam) (gen k α lam [] (Gen.dot i) [])
        (id (gen_dot_mem_cells lam [] i [])) :=
  cellOf_eq_cell _

/-- The class of the crossing `τ_{ij,λ}`, from the word `E_i E_j` at `λ` to the word `E_j E_i`
at `λ`; the latter is `E_i` followed by `E_j`, brought to the target `λ + α_j + α_i` by the
identity 1-morphism of the equality `λ + α_i + α_j = λ + α_j + α_i`. -/
noncomputable def cross (i j : I) (lam : X) :
    (E j lam ≫ E i (lam + α j) : (mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk (lam + α j + α i)) ⟶
      (E i lam ≫ E j (lam + α i)) ≫
        eqToHom (congrArg mk (add_right_comm lam (α i) (α j))) :=
  cellOf _ _ (gen k α lam [] (Gen.cross i j) [])

/-- The crossing generator in the region `λ` is a diagram from the word `E_i E_j` to the word
`E_j E_i` of the target of the crossing. -/
theorem gen_cross_mem_cells_E (i j : I) (lam : X) :
    gen k α lam [] (Gen.cross i j) [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (E j lam ≫ E i (lam + α j) : (mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
          (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk (lam + α j + α i)).1
        ((E i lam ≫ E j (lam + α i)) ≫ eqToHom (congrArg mk (add_right_comm lam (α i) (α j))) :
          (mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
            (Gen.cod codEx) R) ⟶ mk (lam + α j + α i)).1 := by
  simpa [E] using gen_cross_mem_cells (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i j []

/-- The crossing is the class of a one-layer diagram from the word `E_i E_j` to the word
`E_j E_i`. -/
theorem cross_eq_cell (i j : I) (lam : X) :
    (cross i j lam : (E j lam ≫ E i (lam + α j) : (mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk (lam + α j + α i)) ⟶ _) =
      cell (E j lam ≫ E i (lam + α j))
        ((E i lam ≫ E j (lam + α i)) ≫
          eqToHom (congrArg mk (add_right_comm lam (α i) (α j))))
        (gen k α lam [] (Gen.cross i j) []) (gen_cross_mem_cells_E i j lam) :=
  cellOf_eq_cell _

/-- The class of the unit `η_{i,λ}`, from the empty word at `λ` to the word `F_i E_i`. -/
noncomputable def unit (i : I) (lam : X) :
    𝟙 (mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
      E i lam ≫ F i lam :=
  cellOf _ _ (gen k α lam [] (Gen.unit i) [])

/-- The unit is the class of a one-layer diagram from the empty word to the word `F_i E_i`. -/
theorem unit_eq_cell (i : I) (lam : X) :
    (unit i lam : 𝟙 (mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) R) ⟶ E i lam ≫ F i lam) =
      cell (𝟙 _) (E i lam ≫ F i lam) (gen k α lam [] (Gen.unit i) [])
        (id (gen_unit_mem_cells lam [] i [])) :=
  cellOf_eq_cell _

/-- The class of the counit `ε_{i,λ + α_i}`, from the word `E_i F_i` at `λ + α_i` to the empty
word. -/
noncomputable def counit (i : I) (lam : X) :
    (F i lam ≫ E i lam : (mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk (lam + α i)) ⟶ 𝟙 _ :=
  cellOf _ _ (gen k α (lam + α i) [] (Gen.counit i) [])

/-- The counit is the class of a one-layer diagram from the word `E_i F_i` to the empty
word. -/
theorem counit_eq_cell (i : I) (lam : X) :
    (counit i lam : (F i lam ≫ E i lam : (mk (lam + α i) : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk (lam + α i)) ⟶ 𝟙 _) =
      cell (F i lam ≫ E i lam) (𝟙 _) (gen k α (lam + α i) [] (Gen.counit i) [])
        (id (gen_counit_mem_cells (lam + α i) [] i [])) :=
  cellOf_eq_cell _

end Presented

end Cells

section Typing

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}

omit [AddCommGroup X] in
/-- A polynomial in two spans of diagrams from a word to itself is such a span. -/
theorem evalTwo_mem_cells {L : Type*} {G : Type*} {act : L → X → X} {reg : G → X}
    {dom cod : G → List L} (p : MvPolynomial (Fin 2) k) {a : X} {x : List L}
    {m n : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x x)
    (hn : n ∈ cells k act reg dom cod a x x) :
    KLRAlgebra.evalTwo p 1 m n ∈ cells k act reg dom cod a x x :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
    (mul_mem_cells (mul_mem_cells (one_mem_cells a x) (pow_mem_cells hm _)) (pow_mem_cells hn _))

omit [AddCommGroup X] in
/-- The divided difference of a polynomial at three spans of diagrams from a word to itself is
such a span. -/
theorem divDiff_mem_cells {L : Type*} {G : Type*} {act : L → X → X} {reg : G → X}
    {dom cod : G → List L} (p : MvPolynomial (Fin 2) k) {a : X} {x : List L}
    {m n o : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x x)
    (hn : n ∈ cells k act reg dom cod a x x) (ho : o ∈ cells k act reg dom cod a x x) :
    KLRAlgebra.divDiff p 1 m n o ∈ cells k act reg dom cod a x x :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun _ _ =>
    mul_mem_cells (mul_mem_cells (mul_mem_cells (one_mem_cells a x) (pow_mem_cells hm _))
      (pow_mem_cells ho _)) (pow_mem_cells hn _)

/-- The sideways crossing `σ_{ij,λ}` is a span of diagrams from `E_i F_j` to `F_j E_i`. -/
theorem sigma_mem_cells (lam : X) (i j : I) :
    sigma k α lam i j ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
      [(1, i), (-1, j)] [(-1, j), (1, i)] :=
  mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] j [(1, i), (-1, j)])
    (gen_cross_mem_cells lam [(-1, j)] j i [(-1, j)]))
    (gen_counit_mem_cells lam [(-1, j), (1, i)] j [])

/-- Every common relation is a span of diagrams between its two words, so none of them is
ignored. -/
theorem coreRel_subset_cells (Q : I → I → MvPolynomial (Fin 2) k) (lam : X)
    (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X Ex)}
    (hρ : ρ ∈ coreRel k α Q lam x y) :
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam x y := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · exact sub_mem
      (mul_mem_cells (gen_cross_mem_cells lam [] i j []) (gen_cross_mem_cells lam [] j i []))
      (evalTwo_mem_cells _ (gen_dot_mem_cells lam [(1, i)] j [])
        (gen_dot_mem_cells lam [] i [(1, j)]))
  · exact sub_mem
      (mul_mem_cells (gen_dot_mem_cells lam [] i [(1, j)]) (gen_cross_mem_cells lam [] i j []))
      (mul_mem_cells (gen_cross_mem_cells lam [] i j []) (gen_dot_mem_cells lam [(1, j)] i []))
  · exact sub_mem
      (mul_mem_cells (gen_dot_mem_cells lam [(1, i)] j []) (gen_cross_mem_cells lam [] i j []))
      (mul_mem_cells (gen_cross_mem_cells lam [] i j []) (gen_dot_mem_cells lam [] j [(1, i)]))
  · exact sub_mem (sub_mem
      (mul_mem_cells (gen_dot_mem_cells lam [] i [(1, i)]) (gen_cross_mem_cells lam [] i i []))
      (mul_mem_cells (gen_cross_mem_cells lam [] i i []) (gen_dot_mem_cells lam [(1, i)] i [])))
      (one_mem_cells _ _)
  · exact add_mem (sub_mem
      (mul_mem_cells (gen_dot_mem_cells lam [(1, i)] i []) (gen_cross_mem_cells lam [] i i []))
      (mul_mem_cells (gen_cross_mem_cells lam [] i i []) (gen_dot_mem_cells lam [] i [(1, i)])))
      (one_mem_cells _ _)
  · exact sub_mem
      (mul_mem_cells (mul_mem_cells (gen_cross_mem_cells lam [] i j [(1, l)])
        (gen_cross_mem_cells lam [(1, j)] i l [])) (gen_cross_mem_cells lam [] j l [(1, i)]))
      (mul_mem_cells (mul_mem_cells (gen_cross_mem_cells lam [(1, i)] j l [])
        (gen_cross_mem_cells lam [] i l [(1, j)])) (gen_cross_mem_cells lam [(1, l)] i j []))
  · exact sub_mem (sub_mem
      (mul_mem_cells (mul_mem_cells (gen_cross_mem_cells lam [] i j [(1, i)])
        (gen_cross_mem_cells lam [(1, j)] i i [])) (gen_cross_mem_cells lam [] j i [(1, i)]))
      (mul_mem_cells (mul_mem_cells (gen_cross_mem_cells lam [(1, i)] j i [])
        (gen_cross_mem_cells lam [] i i [(1, j)])) (gen_cross_mem_cells lam [(1, i)] i j [])))
      (divDiff_mem_cells _ (gen_dot_mem_cells lam [] i [(1, j), (1, i)])
        (gen_dot_mem_cells lam [(1, i)] j [(1, i)]) (gen_dot_mem_cells lam [(1, i), (1, j)] i []))
  · exact sub_mem (mul_mem_cells (gen_unit_mem_cells lam [(1, i)] i [])
      (gen_counit_mem_cells lam [] i [(1, i)])) (one_mem_cells _ _)
  · exact sub_mem (mul_mem_cells (gen_unit_mem_cells lam [] i [(-1, i)])
      (gen_counit_mem_cells lam [(-1, i)] i [])) (one_mem_cells _ _)

/-- The generator `ψ_{ij,λ}` is a diagram from `F_j E_i` to `E_i F_j`. -/
theorem psi_mem_cells (h : I → X →+ ℤ) (lam : X) (i j : I) :
    psi k h lam i j ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam [(-1, j), (1, i)] [(1, i), (-1, j)] :=
  ι_mem_cells ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.extra, invDom, invCod, wordAct,
    sub_add_eq_add_sub], rfl, rfl⟩

/-- The generator `φ_{i,λ,n}` is a diagram from the empty word to `E_i F_i`. -/
theorem phi_mem_cells (h : I → X →+ ℤ) (lam : X) (i : I) (n : Fin (h i lam).toNat) :
    phi k h lam i n ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam [] [(1, i), (-1, i)] :=
  ι_mem_cells ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.extra, invDom, invCod, wordAct], rfl, rfl⟩

/-- The generator `χ_{i,λ,n}` is a diagram from `F_i E_i` to the empty word. -/
theorem chi_mem_cells (h : I → X →+ ℤ) (lam : X) (i : I) (n : Fin (-h i lam).toNat) :
    chi k h lam i n ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) lam [(-1, i), (1, i)] [] :=
  ι_mem_cells ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.extra, invDom, invCod, wordAct], rfl, rfl⟩

/-- Every inversion relation of Rouquier's 2-category is a span of diagrams between its two
words, so none of them is ignored. -/
theorem invRel_subset_cells (h : I → X →+ ℤ) (lam : X) (x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X (InvGen h))} (hρ : ρ ∈ invRel k α h lam x y) :
    ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam x y := by
  rcases hρ with ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, -, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, -, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · exact sub_mem (mul_mem_cells (sigma_mem_cells lam i j) (psi_mem_cells h lam i j))
      (one_mem_cells _ _)
  · exact sub_mem (mul_mem_cells (psi_mem_cells h lam i j) (sigma_mem_cells lam i j))
      (one_mem_cells _ _)
  · exact sub_mem (add_mem (mul_mem_cells (sigma_mem_cells lam i i) (psi_mem_cells h lam i i))
      (Submodule.sum_mem _ fun n _ => mul_mem_cells (mul_mem_cells
        (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)
        (gen_counit_mem_cells lam [] i [])) (phi_mem_cells h lam i n))) (one_mem_cells _ _)
  · exact sub_mem (add_mem (mul_mem_cells (psi_mem_cells h lam i i) (sigma_mem_cells lam i i))
      (Submodule.sum_mem _ fun n _ => mul_mem_cells (mul_mem_cells (chi_mem_cells h lam i n)
        (gen_unit_mem_cells lam [] i []))
        (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _))) (one_mem_cells _ _)
  · exact mul_mem_cells (mul_mem_cells (psi_mem_cells h lam i i)
      (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)) (gen_counit_mem_cells lam [] i [])
  · exact mul_mem_cells (phi_mem_cells h lam i n) (sigma_mem_cells lam i i)
  · exact mul_mem_cells (mul_mem_cells (phi_mem_cells h lam i n)
      (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)) (gen_counit_mem_cells lam [] i [])
  · exact sub_mem (mul_mem_cells (mul_mem_cells (phi_mem_cells h lam i n)
      (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)) (gen_counit_mem_cells lam [] i []))
      (one_mem_cells _ _)
  · exact mul_mem_cells (sigma_mem_cells lam i i) (chi_mem_cells h lam i n)
  · exact mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)) (psi_mem_cells h lam i i)
  · exact mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)) (chi_mem_cells h lam i n)
  · exact sub_mem (mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)) (chi_mem_cells h lam i n))
      (one_mem_cells _ _)

/-- A unit `η'` between the words `u` and `v` is a diagram. -/
theorem gen_lunit_mem_cells (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    gen k α lam u (Gen.lunit i) v ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (u ++ v) (u ++ [(1, i), (-1, i)] ++ v) :=
  ι_mem_cells ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.lunit, Gen.extra, leftDom, leftCod, wordAct],
    by simp [Gen.dom, Gen.lunit, Gen.extra, leftDom], rfl⟩

/-- A counit `ε'` between the words `u` and `v` is a diagram. -/
theorem gen_lcounit_mem_cells (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    gen k α lam u (Gen.lcounit i) v ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (u ++ [(-1, i), (1, i)] ++ v) (u ++ v) :=
  ι_mem_cells ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.lcounit, Gen.extra, leftDom, leftCod, wordAct],
    rfl, by simp [Gen.cod, Gen.lcounit, Gen.extra, leftCod, isDiag_nil_iff]⟩

/-- The sideways crossing `σ'_{ij,λ}` is a span of diagrams from `F_j E_i` to `E_i F_j`. -/
theorem sigma'_mem_cells (lam : X) (i j : I) :
    sigma' k α lam i j ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      [(-1, j), (1, i)] [(1, i), (-1, j)] :=
  mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [(-1, j), (1, i)] j [])
    (gen_cross_mem_cells lam [(-1, j)] i j [(-1, j)]))
    (gen_lcounit_mem_cells lam [] j [(1, i), (-1, j)])

/-- A clockwise bubble is a span of diagrams from the empty word to itself. -/
theorem bubbleCW_mem_cells (lam : X) (i : I) (m : ℕ) :
    bubbleCW k α lam i m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      lam [] [] :=
  mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [] i [])
    (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)) (gen_counit_mem_cells lam [] i [])

/-- A counterclockwise bubble is a span of diagrams from the empty word to itself. -/
theorem bubbleCCW_mem_cells (lam : X) (i : I) (m : ℕ) :
    bubbleCCW k α lam i m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      lam [] [] :=
  mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [])
    (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)) (gen_lcounit_mem_cells lam [] i [])

omit [AddCommGroup X] in
/-- The coefficients of an inverse series of spans of diagrams from a word to itself are such
spans. -/
theorem invSeries_mem_cells {L : Type*} {G : Type*} {act : L → X → X} {reg : G → X}
    {dom cod : G → List L} (c : k) {a : X} {x : List L} {q : ℕ → PreCell k L G}
    (hq : ∀ b, q b ∈ cells k act reg dom cod a x x) (n j : ℕ) :
    invSeries k c q n j ∈ cells k act reg dom cod a x x := by
  induction n generalizing j with
  | zero => exact zero_mem _
  | succ n ih =>
    rw [invSeries_succ]
    by_cases hj : j = n
    · subst hj
      rw [Function.update_self]
      split_ifs
      · exact algebraMap_mem_cells a x c
      · exact neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ =>
          mul_mem_cells (ih b) (hq _)))
    · rw [Function.update_of_ne hj]
      exact ih j

/-- The clockwise bubbles, fake or not, are spans of diagrams from the empty word to itself. -/
theorem cwBubble_mem_cells (h : I → X →+ ℤ) (c : X → I → kˣ) (lam : X) (i : I) (a : ℕ) :
    cwBubble k α h c lam i a ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [] [] := by
  rw [cwBubble]
  split_ifs
  · exact bubbleCW_mem_cells lam i _
  · exact invSeries_mem_cells _ (fun b => bubbleCCW_mem_cells lam i _) _ _

/-- The counterclockwise bubbles, fake or not, are spans of diagrams from the empty word to
itself. -/
theorem ccwBubble_mem_cells (h : I → X →+ ℤ) (c : X → I → kˣ) (lam : X) (i : I) (b : ℕ) :
    ccwBubble k α h c lam i b ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam [] [] := by
  rw [ccwBubble]
  split_ifs
  · exact bubbleCCW_mem_cells lam i _
  · exact invSeries_mem_cells _ (fun a => bubbleCW_mem_cells lam i _) _ _

/-- A clockwise bubble on the right of a strand `E_i` is a span of diagrams from `E_i` to
itself. -/
theorem whisk_cwBubble_mem_cells (h : I → X →+ ℤ) (c : X → I → kˣ) (lam : X) (i : I) (a : ℕ) :
    whisk k [(1, i)] [] (cwBubble k α h c lam i a) ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i)] [(1, i)] := by
  have h1 := cwBubble_mem_cells (k := k) (α := α) h c lam i a
  have h2 := whisk_left_mem_cells [(1, i)] h1
  exact h2

/-- A counterclockwise bubble on the left of a strand `E_i` is a span of diagrams from `E_i`
to itself. -/
theorem whisk_ccwBubble_mem_cells (h : I → X →+ ℤ) (c : X → I → kˣ) (lam : X) (i : I) (b : ℕ) :
    whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i b) ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i)] [(1, i)] := by
  have h1 := ccwBubble_mem_cells (k := k) (α := α) h c (act α (1, i) lam) i b
  have h2 := whisk_right_mem_cells (a := lam) [(1, i)] rfl h1
  exact h2

/-- Every relation of the 2-category of Khovanov and Lauda beyond the common ones is a span of
diagrams between its two words, so none of them is ignored. -/
theorem extendedRel_subset_cells (h : I → X →+ ℤ) (c : X → I → kˣ) (lam : X)
    (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ extendedRel k α h c lam x y) :
    ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y := by
  rcases hρ with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, -, rfl, rfl, rfl⟩ | ⟨i, m, -, rfl, rfl, rfl⟩ |
    ⟨i, m, -, rfl, rfl, rfl⟩ | ⟨i, m, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩
  · exact sub_mem (mul_mem_cells (gen_lunit_mem_cells lam [] i [(1, i)])
      (gen_lcounit_mem_cells lam [(1, i)] i [])) (one_mem_cells _ _)
  · exact sub_mem (mul_mem_cells (gen_lunit_mem_cells lam [(-1, i)] i [])
      (gen_lcounit_mem_cells lam [] i [(-1, i)])) (one_mem_cells _ _)
  · exact sub_mem
      (mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [(-1, i)])
        (gen_dot_mem_cells lam [(-1, i)] i [(-1, i)])) (gen_counit_mem_cells lam [(-1, i)] i []))
      (mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [(-1, i)] i [])
        (gen_dot_mem_cells lam [(-1, i)] i [(-1, i)])) (gen_lcounit_mem_cells lam [] i [(-1, i)]))
  · exact sub_mem
      (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
        (gen_unit_mem_cells lam [] j [(-1, i), (-1, j)])
        (gen_unit_mem_cells lam [(-1, j)] i [(1, j), (-1, i), (-1, j)]))
        (gen_cross_mem_cells lam [(-1, j), (-1, i)] i j [(-1, i), (-1, j)]))
        (gen_counit_mem_cells lam [(-1, j), (-1, i), (1, j)] i [(-1, j)]))
        (gen_counit_mem_cells lam [(-1, j), (-1, i)] j []))
      (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
        (gen_lunit_mem_cells lam [(-1, i), (-1, j)] i [])
        (gen_lunit_mem_cells lam [(-1, i), (-1, j), (1, i)] j [(-1, i)]))
        (gen_cross_mem_cells lam [(-1, i), (-1, j)] i j [(-1, j), (-1, i)]))
        (gen_lcounit_mem_cells lam [(-1, i)] j [(1, i), (-1, j), (-1, i)]))
        (gen_lcounit_mem_cells lam [] i [(-1, j), (-1, i)]))
  · exact bubbleCW_mem_cells lam i m
  · exact sub_mem (bubbleCW_mem_cells lam i m) (algebraMap_mem_cells _ _ _)
  · exact bubbleCCW_mem_cells lam i m
  · exact sub_mem (bubbleCCW_mem_cells lam i m) (algebraMap_mem_cells _ _ _)
  · exact sub_mem (mul_mem_cells (sigma_mem_cells lam i j) (sigma'_mem_cells lam i j))
      (one_mem_cells _ _)
  · exact sub_mem (mul_mem_cells (sigma'_mem_cells lam i j) (sigma_mem_cells lam i j))
      (one_mem_cells _ _)
  · exact add_mem
      (mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [(1, i)] i [])
        (gen_cross_mem_cells lam [] i i [(-1, i)])) (gen_counit_mem_cells lam [(1, i)] i []))
      (Submodule.sum_mem _ fun f _ => mul_mem_cells
        (pow_mem_cells (gen_dot_mem_cells lam [] i []) _)
        (whisk_cwBubble_mem_cells h c lam i f))
  · exact sub_mem
      (mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [(1, i)])
        (gen_cross_mem_cells lam [(-1, i)] i i [])) (gen_lcounit_mem_cells lam [] i [(1, i)]))
      (Submodule.sum_mem _ fun g _ => mul_mem_cells
        (whisk_ccwBubble_mem_cells h c lam i g)
        (pow_mem_cells (gen_dot_mem_cells lam [] i []) _))
  · exact sub_mem (add_mem (one_mem_cells _ _)
      (mul_mem_cells (sigma_mem_cells lam i i) (sigma'_mem_cells lam i i)))
      (Submodule.sum_mem _ fun f₁ _ => Submodule.sum_mem _ fun f₂ _ =>
        mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
          (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)
          (gen_counit_mem_cells lam [] i [])) (ccwBubble_mem_cells h c lam i f₂))
          (gen_lunit_mem_cells lam [] i []))
          (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _))
  · exact sub_mem (add_mem (one_mem_cells _ _)
      (mul_mem_cells (sigma'_mem_cells lam i i) (sigma_mem_cells lam i i)))
      (Submodule.sum_mem _ fun g₁ _ => Submodule.sum_mem _ fun g₂ _ =>
        mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
          (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)
          (gen_lcounit_mem_cells lam [] i [])) (cwBubble_mem_cells h c lam i g₂))
          (gen_unit_mem_cells lam [] i []))
          (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _))

end Typing

namespace Presented

open CategoryTheory

variable {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The class of the unit `η'_{i,λ + α_i}` of the second duality, from the empty word at
`λ + α_i` to the word `E_i F_i`. -/
noncomputable def lunit (i : I) (lam : X) :
    𝟙 (mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R) ⟶ F i lam ≫ E i lam :=
  cellOf _ _ (gen k α (lam + α i) [] (Gen.lunit i) [])

/-- The unit of the second duality is the class of a one-layer diagram from the empty word to
the word `E_i F_i`. -/
theorem lunit_eq_cell (i : I) (lam : X) :
    (lunit i lam : 𝟙 (mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ F i lam ≫ E i lam) =
      cell (𝟙 _) (F i lam ≫ E i lam) (gen k α (lam + α i) [] (Gen.lunit i) [])
        (id (gen_lunit_mem_cells (lam + α i) [] i [])) :=
  cellOf_eq_cell _

/-- The class of the counit `ε'_{i,λ}` of the second duality, from the word `F_i E_i` at `λ`
to the empty word. -/
noncomputable def lcounit (i : I) (lam : X) :
    (E i lam ≫ F i lam : (mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ mk lam) ⟶ 𝟙 _ :=
  cellOf _ _ (gen k α lam [] (Gen.lcounit i) [])

/-- The counit of the second duality is the class of a one-layer diagram from the word
`F_i E_i` to the empty word. -/
theorem lcounit_eq_cell (i : I) (lam : X) :
    (lcounit i lam : (E i lam ≫ F i lam : (mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ mk lam) ⟶ 𝟙 _) =
      cell (E i lam ≫ F i lam) (𝟙 _) (gen k α lam [] (Gen.lcounit i) [])
        (id (gen_lcounit_mem_cells lam [] i [])) :=
  cellOf_eq_cell _

end Presented

namespace A

open CategoryTheory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The 2-category structure of Rouquier's 2-Kac–Moody algebra `A`: a 1-morphism from `λ` to
`μ` is a word in the letters `E_i`, `F_i` carrying `λ` to `μ`, 1-morphisms are composed by
writing the second word before the first, and 2-morphisms are classes of spans of diagrams of
the generators, composed vertically by stacking and horizontally by juxtaposition. -/
instance bicategory : Bicategory (A k α h Q) :=
  (A k α h Q).str.1

instance strict : Bicategory.Strict (A k α h Q) :=
  (A k α h Q).str.2.1

/-- The additive structure of `A`: the 2-morphisms between two 1-morphisms of `A` form an
abelian group and vertical composition is biadditive. -/
instance homPreadditive (a b : A k α h Q) : Preadditive (a ⟶ b) :=
  (A k α h Q).str.2.2.1 a b

/-- The `k`-linear structure of `A`: the 2-morphisms between two 1-morphisms of `A` form a
`k`-module and vertical composition is `k`-bilinear. -/
instance homLinear (a b : A k α h Q) : Linear k (a ⟶ b) :=
  (A k α h Q).str.2.2.2.1 a b

/-- The weight `λ` as an object of `A`; every object of `A` is of this form for a unique
weight.

See more: rouquier-2-kac-moody p.34 -/
def obj (lam : X) : A k α h Q :=
  mk lam

/-- The generating 1-morphism `E_{i,λ} = E_i 1_λ` of `A`, from the weight `λ` to the weight
`μ = λ + α_i`: the one-letter word `E_i`. The target is named, so that `E i (lam - α i) lam _`
is the 1-morphism `E_i` arriving at `λ`. Composites of such 1-morphisms are words, the letter
that acts first standing last. In the graded version of the source the degrees belong to the
2-morphisms (`KacMoody.A.grading`); the 1-morphism is this word there too.

See more: rouquier-2-kac-moody p.34 -/
def E (i : I) (lam mu : X) (hw : lam + α i = mu) : obj k α h Q lam ⟶ obj k α h Q mu :=
  homMk [(1, i)] (by subst hw; simp [obj, wordAct])

/-- The generating 1-morphism `F_{i,λ} = F_i 1_λ` of `A`, from the weight `λ` to the weight
`μ = λ - α_i`: the one-letter word `F_i`. The target is named, so that `F i (lam + α i) lam _`
is the 1-morphism `F_i` arriving at `λ`. It is the right dual of `E_i` adjoined to `B`: the
unit `KacMoody.A.unit` and the counit `KacMoody.A.counit` satisfy the two triangle identities,
which are among the relations `KacMoody.coreRel`.

See more: rouquier-2-kac-moody p.34 -/
def F (i : I) (lam mu : X) (hw : lam - α i = mu) : obj k α h Q lam ⟶ obj k α h Q mu :=
  homMk [(-1, i)] (by subst hw; simp [obj, wordAct])

/-- The generating 2-morphism `x_{i,λ}` of `A`, the dot on the strand `E_i 1_λ`: an
endomorphism of `E_i 1_λ`.

See more: rouquier-2-kac-moody p.32
See more: rouquier-2-kac-moody p.34 -/
noncomputable def dot (i : I) (lam : X) :
    E k α h Q i lam (lam + α i) rfl ⟶ E k α h Q i lam (lam + α i) rfl :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.dot i) [])

/-- The generating 2-morphism `τ_{ij,λ}` of `A`, the crossing of the strands `E_i` and `E_j`:
it goes from `E_i E_j 1_λ`, the composite of `E_j 1_λ` followed by `E_i 1_{λ + α_j}`, to
`E_j E_i 1_λ`, the composite of `E_i 1_λ` followed by `E_j 1_{λ + α_i}`. The target is brought
to the weight `λ + α_j + α_i` by the identity 1-morphism of the equality
`λ + α_i + α_j = λ + α_j + α_i`.

See more: rouquier-2-kac-moody p.32
See more: rouquier-2-kac-moody p.34 -/
noncomputable def cross (i j : I) (lam : X) :
    E k α h Q j lam (lam + α j) rfl ≫ E k α h Q i (lam + α j) (lam + α j + α i) rfl ⟶
      (E k α h Q i lam (lam + α i) rfl ≫ E k α h Q j (lam + α i) (lam + α i + α j) rfl) ≫
        eqToHom (congrArg (obj k α h Q) (add_right_comm lam (α i) (α j))) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.cross i j) [])

/-- The generating 2-morphism `η_{i,λ}` of `A`, the unit of the duality in which `F_i` is
right dual to `E_i`: it goes from the identity `1_λ` to `F_i E_i 1_λ`, the composite of
`E_i 1_λ` followed by `F_i 1_{λ + α_i}`.

See more: rouquier-2-kac-moody p.34 -/
noncomputable def unit (i : I) (lam : X) :
    𝟙 (obj k α h Q lam) ⟶ E k α h Q i lam (lam + α i) rfl ≫
      F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.unit i) [])

/-- The generating 2-morphism `ε_{i,λ}` of `A`, the counit of the duality in which `F_i` is
right dual to `E_i`: it goes from `E_i F_i 1_λ`, the composite of `F_i 1_λ` followed by
`E_i 1_{λ - α_i}`, to the identity `1_λ`.

See more: rouquier-2-kac-moody p.34 -/
noncomputable def counit (i : I) (lam : X) :
    F k α h Q i lam (lam - α i) rfl ≫ E k α h Q i (lam - α i) lam (sub_add_cancel lam (α i)) ⟶
      𝟙 (obj k α h Q lam) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.counit i) [])

/-- The dot `x_{i,λ}` of `A` is the class of a one-layer diagram from the word `E_i` to itself,
in the region `λ`. -/
theorem dot_eq_cell (i : I) (lam : X) :
    dot k α h Q i lam =
      cell (E k α h Q i lam (lam + α i) rfl) (E k α h Q i lam (lam + α i) rfl)
        (gen k α lam [] (Gen.dot i) []) (id (gen_dot_mem_cells lam [] i [])) :=
  Presented.cellOf_eq_cell _

/-- The crossing `τ_{ij,λ}` of `A` is the class of a one-layer diagram from the word `E_i E_j`
to the word `E_j E_i`, in the region `λ`. -/
theorem cross_eq_cell (i j : I) (lam : X) :
    cross k α h Q i j lam =
      cell (E k α h Q j lam (lam + α j) rfl ≫ E k α h Q i (lam + α j) (lam + α j + α i) rfl)
        ((E k α h Q i lam (lam + α i) rfl ≫ E k α h Q j (lam + α i) (lam + α i + α j) rfl) ≫
          eqToHom (congrArg (obj k α h Q) (add_right_comm lam (α i) (α j))))
        (gen k α lam [] (Gen.cross i j) []) (id (Presented.gen_cross_mem_cells_E i j lam)) :=
  Presented.cellOf_eq_cell _

/-- The unit `η_{i,λ}` of `A` is the class of a one-layer diagram from the empty word to the
word `F_i E_i`, in the region `λ`. -/
theorem unit_eq_cell (i : I) (lam : X) :
    unit k α h Q i lam =
      cell (𝟙 _)
        (E k α h Q i lam (lam + α i) rfl ≫
          F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))
        (gen k α lam [] (Gen.unit i) []) (id (gen_unit_mem_cells lam [] i [])) :=
  Presented.cellOf_eq_cell _

/-- The counit `ε_{i,λ}` of `A` is the class of a one-layer diagram from the word `E_i F_i` to
the empty word, in the region `λ`. -/
theorem counit_eq_cell (i : I) (lam : X) :
    counit k α h Q i lam =
      cell (F k α h Q i lam (lam - α i) rfl ≫
          E k α h Q i (lam - α i) lam (sub_add_cancel lam (α i)))
        (𝟙 _) (gen k α lam [] (Gen.counit i) []) (id (gen_counit_mem_cells lam [] i [])) :=
  Presented.cellOf_eq_cell _

end A

namespace U

open CategoryTheory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The 2-category structure of the 2-category `U` of Khovanov and Lauda: a 1-morphism from
`λ` to `μ` is a word in the letters `E_i`, `F_i` (a signed sequence) carrying `λ` to `μ`,
1-morphisms are composed by writing the second word before the first, and 2-morphisms are
classes of spans of diagrams of the generators, composed vertically by stacking and
horizontally by juxtaposition. -/
instance bicategory : Bicategory (U k α h Q c) :=
  (U k α h Q c).str.1

instance strict : Bicategory.Strict (U k α h Q c) :=
  (U k α h Q c).str.2.1

/-- The additive structure of `U`: the 2-morphisms between two 1-morphisms of `U` form an
abelian group and vertical composition is biadditive. -/
instance homPreadditive (a b : U k α h Q c) : Preadditive (a ⟶ b) :=
  (U k α h Q c).str.2.2.1 a b

/-- The `k`-linear structure of `U`: the 2-morphisms between two 1-morphisms of `U` form a
`k`-module and vertical composition is `k`-bilinear. -/
instance homLinear (a b : U k α h Q c) : Linear k (a ⟶ b) :=
  (U k α h Q c).str.2.2.2.1 a b

/-- The weight `λ` as an object of `U`; every object of `U` is of this form for a unique
weight.

See more: webster-knot-invariants-higher-rep p.7
See more: rouquier-2-kac-moody p.34
Convention: the weights form any abelian group `X`, and `α`, `h`, `Q` are arbitrary, a generalisation: for a root datum and Khovanov–Lauda's `Q` the relations of `U` are theirs. -/
def obj (lam : X) : U k α h Q c :=
  mk lam

/-- The generating 1-morphism `E_i 1_λ` of `U`, from the weight `λ` to the weight `μ = λ + α_i`:
the one-letter word `E_i`. The target is named, so that `E i (lam - α i) lam _` is the
1-morphism `E_i` arriving at `λ`. Composites of such 1-morphisms are words, the letter that acts
first standing last, as in Khovanov–Lauda. `U` has no shifts and no formal direct sums of
1-morphisms: its degrees belong to the 2-morphisms (`KacMoody.U.grading`).

See more: webster-knot-invariants-higher-rep p.8
See more: webster-knot-invariants-higher-rep p.7
Convention: `E_i` raises the weight by `α i`; the target `mu` is named with a proof that it is `lam + α i`. -/
def E (i : I) (lam mu : X) (hw : lam + α i = mu) : obj k α h Q c lam ⟶ obj k α h Q c mu :=
  homMk [(1, i)] (by subst hw; simp [obj, wordAct])

/-- The generating 1-morphism `F_i 1_λ` of `U`, from the weight `λ` to the weight `μ = λ - α_i`:
the one-letter word `F_i`. The target is named, so that `F i (lam + α i) lam _` is the
1-morphism `F_i` arriving at `λ`. It is dual to `E_i` on both sides, by the units and counits
`KacMoody.U.unit`, `KacMoody.U.counit`, `KacMoody.U.lunit` and `KacMoody.U.lcounit`; the shifts
that the source puts on the adjoints correspond to the degrees of these 2-morphisms in
`KacMoody.U.grading`.

See more: cautis-lauda-implicit-structure p.2 -/
def F (i : I) (lam mu : X) (hw : lam - α i = mu) : obj k α h Q c lam ⟶ obj k α h Q c mu :=
  homMk [(-1, i)] (by subst hw; simp [obj, wordAct])

/-- The generating 2-morphism of `U` given by a dot on the upward strand `E_i 1_λ`: an
endomorphism of `E_i 1_λ`.

See more: rouquier-2-kac-moody p.32
See more: webster-knot-invariants-higher-rep p.8
Convention: the generating arrow `x_i : E_i → E_i` (Webster draws the dot on `F_i`; it is cyclic); gradings of 2-morphisms are separate data (`U.grading`). `α`, `h`, `Q` are any, a generalisation. `cellOf`'s default `0` does not occur. -/
noncomputable def dot (i : I) (lam : X) :
    E k α h Q c i lam (lam + α i) rfl ⟶ E k α h Q c i lam (lam + α i) rfl :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.dot i) [])

/-- The generating 2-morphism of `U` given by the crossing of the upward strands `E_i` and
`E_j`: it goes from `E_i E_j 1_λ`, the composite of `E_j 1_λ` followed by `E_i 1_{λ + α_j}`, to
`E_j E_i 1_λ`, the composite of `E_i 1_λ` followed by `E_j 1_{λ + α_i}`. The target is brought
to the weight `λ + α_j + α_i` by the identity 1-morphism of the equality
`λ + α_i + α_j = λ + α_j + α_i`.

In `U` the two mates of this crossing under the two dualities are equal and, for `i ≠ j`, the
sideways crossings `σ_ij` and `σ'_ij` built from it are inverse to each other: these are
relations of `KacMoody.extendedRel`.

See more: rouquier-2-kac-moody p.32
See more: rouquier-2-kac-moody p.34
Convention: the generating arrow `τ_ij` as in `A`, whose 2-arrows carry no degree; gradings of 2-morphisms are separate data (`U.grading`). `α`, `h`, `Q` are any, a generalisation. `cellOf`'s default `0` does not occur. -/
noncomputable def cross (i j : I) (lam : X) :
    E k α h Q c j lam (lam + α j) rfl ≫ E k α h Q c i (lam + α j) (lam + α j + α i) rfl ⟶
      (E k α h Q c i lam (lam + α i) rfl ≫ E k α h Q c j (lam + α i) (lam + α i + α j) rfl) ≫
        eqToHom (congrArg (obj k α h Q c) (add_right_comm lam (α i) (α j))) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.cross i j) [])

/-- The generating 2-morphism of `U` given by the cup from the identity `1_λ` to `F_i E_i 1_λ`,
the composite of `E_i 1_λ` followed by `F_i 1_{λ + α_i}`: the unit of the duality in which
`F_i` is right dual to `E_i`.

See more: rouquier-2-kac-moody p.34
See more: webster-knot-invariants-higher-rep p.8
Convention: `η_{i,λ} : 1_λ → F_i E_i 1_λ` between 1-morphisms without shifts, as in `A` and in Webster's 2-category; the degree `d_i (1 + ⟨h_i, λ⟩)` is its degree in `KacMoody.U.grading`. -/
noncomputable def unit (i : I) (lam : X) :
    𝟙 (obj k α h Q c lam) ⟶ E k α h Q c i lam (lam + α i) rfl ≫
      F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.unit i) [])

/-- The generating 2-morphism of `U` given by the cap from `E_i F_i 1_λ`, the composite of
`F_i 1_λ` followed by `E_i 1_{λ - α_i}`, to the identity `1_λ`: the counit of the duality in
which `F_i` is right dual to `E_i`.

See more: rouquier-2-kac-moody p.34
Convention: the generating arrow `ε_{i,λ}` as in `A`, between 1-morphisms without shifts; gradings of 2-morphisms are separate data (`U.grading`). `α`, `h`, `Q` are any, a generalisation. `cellOf`'s default `0` does not occur. -/
noncomputable def counit (i : I) (lam : X) :
    F k α h Q c i lam (lam - α i) rfl ≫ E k α h Q c i (lam - α i) lam (sub_add_cancel lam (α i)) ⟶
      𝟙 (obj k α h Q c lam) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.counit i) [])

/-- The generating 2-morphism of `U` given by the cup from the identity `1_λ` to `E_i F_i 1_λ`,
the composite of `F_i 1_λ` followed by `E_i 1_{λ - α_i}`: the unit of the duality in which
`F_i` is left dual to `E_i`.

See more: webster-knot-invariants-higher-rep p.8
Convention: Webster's words are read from the left and those of `U` from the right, so this is the mirror image of his cup with inner region `λ - α_i`. No shifts of 1-morphisms: the degree `d_i (1 - ⟨h_i, λ⟩)` is that in `U.grading`. The default `0` of `cellOf` does not occur. -/
noncomputable def lunit (i : I) (lam : X) :
    𝟙 (obj k α h Q c lam) ⟶
      F k α h Q c i lam (lam - α i) rfl ≫
        E k α h Q c i (lam - α i) lam (sub_add_cancel lam (α i)) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.lunit i) [])

/-- The generating 2-morphism of `U` given by the cap from `F_i E_i 1_λ`, the composite of
`E_i 1_λ` followed by `F_i 1_{λ + α_i}`, to the identity `1_λ`: the counit of the duality in
which `F_i` is left dual to `E_i`.

See more: webster-knot-invariants-higher-rep p.8
Convention: Webster's words are read from the left and those of `U` from the right, so this is the mirror image of his cap with inner region `λ + α_i`. No shifts of 1-morphisms: the degree `d_i (1 + ⟨h_i, λ⟩)` is that in `U.grading`. The default `0` of `cellOf` does not occur. -/
noncomputable def lcounit (i : I) (lam : X) :
    E k α h Q c i lam (lam + α i) rfl ≫
      F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)) ⟶
      𝟙 (obj k α h Q c lam) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.lcounit i) [])

/-- The dot of `U` is the class of a one-layer diagram from the word `E_i` to itself, in the
region `λ`. -/
theorem dot_eq_cell (i : I) (lam : X) :
    dot k α h Q c i lam =
      cell (E k α h Q c i lam (lam + α i) rfl) (E k α h Q c i lam (lam + α i) rfl)
        (gen k α lam [] (Gen.dot i) []) (id (gen_dot_mem_cells lam [] i [])) :=
  Presented.cellOf_eq_cell _

/-- The crossing of `U` is the class of a one-layer diagram from the word `E_i E_j` to the word
`E_j E_i`, in the region `λ`. -/
theorem cross_eq_cell (i j : I) (lam : X) :
    cross k α h Q c i j lam =
      cell (E k α h Q c j lam (lam + α j) rfl ≫ E k α h Q c i (lam + α j) (lam + α j + α i) rfl)
        ((E k α h Q c i lam (lam + α i) rfl ≫
            E k α h Q c j (lam + α i) (lam + α i + α j) rfl) ≫
          eqToHom (congrArg (obj k α h Q c) (add_right_comm lam (α i) (α j))))
        (gen k α lam [] (Gen.cross i j) []) (id (Presented.gen_cross_mem_cells_E i j lam)) :=
  Presented.cellOf_eq_cell _

/-- The cup `η_{i,λ}` of `U` is the class of a one-layer diagram from the empty word to the
word `F_i E_i`, in the region `λ`. -/
theorem unit_eq_cell (i : I) (lam : X) :
    unit k α h Q c i lam =
      cell (𝟙 _)
        (E k α h Q c i lam (lam + α i) rfl ≫
          F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)))
        (gen k α lam [] (Gen.unit i) []) (id (gen_unit_mem_cells lam [] i [])) :=
  Presented.cellOf_eq_cell _

/-- The cap `ε_{i,λ}` of `U` is the class of a one-layer diagram from the word `E_i F_i` to the
empty word, in the region `λ`. -/
theorem counit_eq_cell (i : I) (lam : X) :
    counit k α h Q c i lam =
      cell (F k α h Q c i lam (lam - α i) rfl ≫
          E k α h Q c i (lam - α i) lam (sub_add_cancel lam (α i)))
        (𝟙 _) (gen k α lam [] (Gen.counit i) []) (id (gen_counit_mem_cells lam [] i [])) :=
  Presented.cellOf_eq_cell _

/-- The cup `η'_{i,λ}` of `U` is the class of a one-layer diagram from the empty word to the
word `E_i F_i`, in the region `λ`. -/
theorem lunit_eq_cell (i : I) (lam : X) :
    lunit k α h Q c i lam =
      cell (𝟙 _)
        (F k α h Q c i lam (lam - α i) rfl ≫
          E k α h Q c i (lam - α i) lam (sub_add_cancel lam (α i)))
        (gen k α lam [] (Gen.lunit i) []) (id (gen_lunit_mem_cells lam [] i [])) :=
  Presented.cellOf_eq_cell _

/-- The cap `ε'_{i,λ}` of `U` is the class of a one-layer diagram from the word `F_i E_i` to the
empty word, in the region `λ`. -/
theorem lcounit_eq_cell (i : I) (lam : X) :
    lcounit k α h Q c i lam =
      cell
        (E k α h Q c i lam (lam + α i) rfl ≫
          F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)))
        (𝟙 _) (gen k α lam [] (Gen.lcounit i) []) (id (gen_lcounit_mem_cells lam [] i [])) :=
  Presented.cellOf_eq_cell _

end U

end KacMoody
