/-
Rouquier's 2-category `A₁`: right duals adjoined to the quiver Hecke category, with weights.
-/
import Canon.KacMoody.TwoCategory

/-!
# The 2-category `A₁`

Fix a commutative ring `k`, a set `I`, an abelian group `X` of weights with elements `α s`, and a
matrix `Q s t` of polynomials in two variables.  Rouquier's category `B₁` is obtained from the
monoidal category `B` of quiver Hecke algebras by adjoining a right dual `F_s` of every
generating object `E_s`, and his 2-category `A₁` has the weights as objects, the objects of `B₁`
of weight `λ' - λ` as 1-morphisms from `λ` to `λ'`, and the arrows of `B₁` as 2-morphisms.  The
2-Kac–Moody algebra `KacMoody.A` is deduced from `A₁` by inverting 2-morphisms.

* `KacMoody.A1.weight α`: the weight morphism `h` of `B₁` on the generating objects,
  `h(E_s) = α_s` and `h(F_s) = -α_s`.
* `KacMoody.A1 k α Q`: the strict `k`-linear 2-category `A₁`, given by generators and relations
  on top of `PresentedBicategory`, with the generators `KacMoody.Gen` (dots, crossings, units
  and counits, in every region) and the relations `KacMoody.coreRel`.
* `KacMoody.A1.obj`, `KacMoody.A1.ofWord`: a weight as an object of `A₁`, and the 1-morphism
  with a given word.

## Conventions

A word `[l₁, …, lₙ]` in the letters `E_s = (1, s)`, `F_s = (-1, s)` with source `λ` is the
1-morphism `l₁ ⋯ lₙ 1_λ`: the last letter acts first.
-/

universe u v w

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (Q : I → I → MvPolynomial (Fin 2) k)

namespace A1

/-- The weight `h(l)` of a generating object of `B₁`: `h(E_s) = α_s` and `h(F_s) = -α_s`, where
`E_s` is the letter `(1, s)` and `F_s` is the letter `(-1, s)`. -/
def weight (α : I → X) (l : Letter I) : X :=
  ((l.1 : ℤˣ) : ℤ) • α l.2

end A1

open Bicategory in
/-- Rouquier's strict 2-category `A₁` for the simple roots `α s` in the abelian group `X` of
weights and the matrix `Q` over `k`.  Its objects are the weights.  The 1-morphisms from `λ` to
`λ'` are the objects of weight `λ' - λ` of the category `B₁`, the strict monoidal `k`-linear
category got from the category `B` of quiver Hecke algebras by adjoining a right dual `F_s` of
every `E_s`, for the morphism of monoids `h` from the objects of `B₁` to `X` with
`h(E_s) = α_s` and `h(F_s) = -α_s` (`KacMoody.A1.weight` on the letters): they are the words in
the letters `E_s = (1, s)` and `F_s = (-1, s)` that carry `λ` to `λ'`, every letter `l` adding
its weight `h(l)`, and they are composed by the tensor product of `B₁`.  The 2-morphisms between
two such words are the arrows of `B₁` between them: they are generated, in every region `λ`, by
the arrows `x_s : E_s → E_s` and `τ_st : E_s E_t → E_t E_s` of `B`, the evaluations
`ε_s : E_s F_s → 1` and the coevaluations `η_s : 1 → F_s E_s`, subject to the relations
`KacMoody.coreRel`: the quiver Hecke relations of `B` and the two relations
`(E_s η_s) ; (ε_s E_s) = 1`, `(η_s F_s) ; (F_s ε_s) = 1` that make `F_s` right dual to `E_s`.
Their vertical composition is the composition of `B₁` and their horizontal composition is its
tensor product.

See more: rouquier-2-kac-moody p.34
See more: rouquier-2-kac-moody p.34
Convention: `A₁` is given by the generators and relations of `B₁`, each generator carrying the weight of the region on its right; a word `l₁, …, lₙ` from `λ` is the 1-morphism `l₁ ⋯ lₙ 1_λ`, the last letter acting first; `X` is any abelian group with elements `α s`. -/
def A1 :
    Bundled fun C : Type v => (_ : Bicategory.{max u v w, u} C) ×' (_ : Bicategory.Strict C) ×'
      (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' (_ : ∀ a b : C, Linear k (a ⟶ b)) ×'
      ((∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
          f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
        ∀ {a b c : C} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
          (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g) :=
  ⟨PresentedBicategory k (fun l lam => lam + A1.weight α l) (Gen.reg (PEmpty.elim : PEmpty → X))
      (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) fun lam x y => coreRel k α Q lam x y,
    PresentedBicategory.bicategory, PresentedBicategory.strict,
    PresentedBicategory.homPreadditive, PresentedBicategory.homLinear,
    PresentedBicategory.whiskerLeft_smul_add, PresentedBicategory.smul_add_whiskerRight⟩

namespace A1

/-- The 2-category structure of `A₁`: 1-morphisms are composed by writing the second word
before the first, and 2-morphisms are composed vertically by stacking and horizontally by
juxtaposition. -/
instance bicategory : Bicategory (A1 k α Q) :=
  (A1 k α Q).str.1

instance strict : Bicategory.Strict (A1 k α Q) :=
  (A1 k α Q).str.2.1

/-- The 2-morphisms between two 1-morphisms of `A₁` form an abelian group, and vertical
composition is biadditive. -/
instance homPreadditive (a b : A1 k α Q) : Preadditive (a ⟶ b) :=
  (A1 k α Q).str.2.2.1 a b

/-- The 2-morphisms between two 1-morphisms of `A₁` form a `k`-module, and vertical composition
is `k`-bilinear. -/
instance homLinear (a b : A1 k α Q) : Linear k (a ⟶ b) :=
  (A1 k α Q).str.2.2.2.1 a b

/-- The weight `λ` as an object of `A₁`. -/
def obj (lam : X) : A1 k α Q :=
  PresentedBicategory.mk lam

/-- The 1-morphism of `A₁` from `λ` to `μ` with a given word: for a word `w = [l₁, …, lₙ]` in the
letters `E_s = (1, s)` and `F_s = (-1, s)` that carries `λ` to `μ`, every letter adding its
weight, this is `l₁ ⋯ lₙ 1_λ`. -/
def ofWord (w : List (Letter I)) (lam mu : X)
    (hw : wordAct (fun l lam => lam + weight α l) w lam = mu) : obj k α Q lam ⟶ obj k α Q mu :=
  homMk w hw

end A1

end KacMoody
