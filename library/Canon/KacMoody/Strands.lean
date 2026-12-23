/-
The 2-categories of strands of one orientation: `Ũ⁻`, `U⁻` and `U⁺`.
-/
import Canon.KacMoody.Half

/-!
# The 2-categories `Ũ⁻`, `U⁻` and `U⁺`

Fix a commutative ring `k`, a set `I`, an abelian group `X` of weights with simple roots `α_i`
and a matrix `Q` of polynomials in two variables.  Inside the free 2-category `Ũ` of Khovanov,
Lauda and Rouquier, the sequences and diagrams in which every strand points downward form a
2-category `Ũ⁻`; its quotient by the quiver Hecke relations is `U⁻`, and `U⁺` is the same with
all strands pointing upward (Webster, *Knot invariants and higher representation theory*,
Definition 2.5).  These relations do not see the weights of the regions: they are those of the
monoidal category `KacMoody.B` of quiver Hecke algebras, and `U⁺`, `U⁻` are this category with
weights, a strand of colour `i` raising the weight by `α_i` in `U⁺` and lowering it by `α_i` in
`U⁻`.

* `KacMoody.Strands k α R`: the strict `k`-linear 2-category of strands of colours in `I`, a
  strand of colour `i` adding `α_i` to the weight, presented by dots and crossings in every
  region with the relations `R` of diagrams without weights.
* `KacMoody.Strands.Leads`, `KacMoody.Strands.ofWord`, `KacMoody.Strands.dot`,
  `KacMoody.Strands.cross`: a word of strands leading from one weight to another, its
  1-morphism, and the dot and the crossing between two words as 2-morphisms.
* `KacMoody.strandTwoCategories k α Q`: the three 2-categories `Ũ⁻`, `U⁻` and `U⁺`, in this
  order; `KacMoody.strandTwoCategories.UTildeMinus`, `KacMoody.strandTwoCategories.UMinus` and
  `KacMoody.strandTwoCategories.UPlus` name them.  Each comes with its objects (`UMinus.obj`),
  the words that lead from one weight to another (`UMinus.Leads`), its sequences of strands
  (`UMinus.F`, `UPlus.E`, `UTildeMinus.F`) with their words (`UMinus.word`), and its dots and
  crossings (`UMinus.dot`, `UMinus.cross`).

## Conventions

As in `Canon/KacMoody/Half.lean`, the word `[i₁, …, iₙ]` is the sequence of strands of colours
`i₁, …, iₙ` from left to right; with source `λ` it is a 1-morphism from `λ`, the region on the
far right, and the last letter acts first.  In a product `m * n` of diagrams `m` comes first.
-/

universe u v w

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- A diagram of dots and crossings without weights, placed over the base weight `lam`, for
strands that add the weights `α i`: the generator of each layer `(u, g, v)` gets the weight
`lam + ∑ α (v)` of the region on its right. -/
def weigh (k : Type w) [CommRing k] (α : I → X) (lam : X) :
    PreCell k I (HalfGen I) →ₐ[k] PreCell k I (HalfGen I × X) :=
  FreeAlgebra.lift k fun l =>
    FreeAlgebra.ι k (l.1, (l.2.1, wordAct (fun i mu => mu + α i) l.2.2 lam), l.2.2)

/-- Exchanging two neighbouring strands of a word does not change the weight that it adds. -/
theorem wordAct_swap (α : I → X) (u : List I) (i j : I) (v : List I) (lam : X) :
    wordAct (fun i mu => mu + α i) (u ++ [j, i] ++ v) lam =
      wordAct (fun i mu => mu + α i) (u ++ [i, j] ++ v) lam := by
  simp only [wordAct_append, wordAct_cons, wordAct_nil]
  rw [add_right_comm]

open Bicategory in
/-- The strict `k`-linear 2-category of strands of one orientation with colours in `I`, a strand
of colour `i` adding `α i` to the weight, and with the relations `R`.  Its objects are the
weights.  A 1-morphism from `λ` is a word `[i₁, …, iₙ]`, the sequence of strands of these colours
from left to right; its target is `λ + α i₁ + ⋯ + α iₙ`.  Its 2-morphisms are the `k`-linear
combinations of diagrams, the vertical composites of dots and crossings with strands on both
sides, up to the interchange law and the relations: the generator `((i, none), μ)` is the dot on
a strand of colour `i` and `((i, some j), μ)` is the crossing of two strands of colours `i, j`,
from the word `[i, j]` to the word `[j, i]`, each with the region of weight `μ` on its right;
a member `ρ` of `R x y`, a combination of diagrams without weights from the word `x` to the
word `y`, is imposed as the relation `ρ = 0` in every region.

The value is the type of the objects bundled with the strict 2-category, the `k`-module
structures on the 2-morphisms for which vertical composition is bilinear, and the
`k`-bilinearity of horizontal composition. -/
abbrev Strands (k : Type w) [CommRing k] (α : I → X)
    (R : List I → List I → Set (PreCell k I (HalfGen I))) :
    Bundled fun C : Type v => (_ : Bicategory.{max u v w, u} C) ×' (_ : Bicategory.Strict C) ×'
      (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' (_ : ∀ a b : C, Linear k (a ⟶ b)) ×'
      ((∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
          f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
        ∀ {a b c : C} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
          (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g) :=
  ⟨PresentedBicategory k (fun i mu => mu + α i) (Prod.snd : HalfGen I × X → X)
      (fun g => g.1.dom) (fun g => g.1.cod) fun lam x y => weigh k α lam '' R x y,
    PresentedBicategory.bicategory, PresentedBicategory.strict,
    PresentedBicategory.homPreadditive, PresentedBicategory.homLinear,
    PresentedBicategory.whiskerLeft_smul_add, PresentedBicategory.smul_add_whiskerRight⟩

namespace Strands

variable (k : Type w) [CommRing k] (α : I → X)
  (R : List I → List I → Set (PreCell k I (HalfGen I)))

/-- The weight `λ` as an object. -/
def obj (lam : X) : Strands k α R :=
  PresentedBicategory.mk lam

variable {k α R}

/-- The word of a 1-morphism: the colours of its strands from left to right. -/
def word {a b : Strands k α R} (f : a ⟶ b) : List I :=
  f.1

/-- The word `w` of strands leads from the object `a` to the object `b`: the weight of `b` is
the weight of `a` plus the weights added by the strands of `w`. -/
def Leads (w : List I) (a b : Strands k α R) : Prop :=
  wordAct (fun i mu => mu + α i) w a.1 = b.1

/-- Exchanging two neighbouring strands of a word does not change where it leads. -/
theorem Leads.swap {u : List I} {i j : I} {v : List I} {a b : Strands k α R}
    (h : Leads (u ++ [i, j] ++ v) a b) : Leads (u ++ [j, i] ++ v) a b :=
  (wordAct_swap α u i j v a.1).trans h

/-- The 1-morphism from `a` to `b` given by a word of strands that leads from `a` to `b`. -/
def ofWord (w : List I) {a b : Strands k α R} (h : Leads w a b) : a ⟶ b :=
  homMk w h

open Classical in
/-- The class of `m` as a 2-morphism from `f` to `g`, when `m` is a span of diagrams from the
word of `f` to the word of `g`; it is set to zero when `m` is not such a span, which does not
happen for the dots and crossings below. -/
noncomputable def cellOf {a b : Strands k α R} (f g : a ⟶ b)
    (m : PreCell k I (HalfGen I × X)) : f ⟶ g :=
  if hm : m ∈ cells k _ _ _ _ a.1 f.1 g.1 then cell f g m hm else 0

/-- The dot on the strand of colour `i` that stands between the words `u` and `v`, an
endomorphism of the word `u ++ [i] ++ v`. -/
noncomputable def dot (u : List I) (i : I) (v : List I) {a b : Strands k α R}
    (h : Leads (u ++ [i] ++ v) a b) : ofWord (u ++ [i] ++ v) h ⟶ ofWord (u ++ [i] ++ v) h :=
  cellOf _ _ (weigh k α a.1 (halfDot k u i v))

/-- The crossing of the two strands of colours `i`, `j` that stand between the words `u` and
`v`, from the word `u ++ [i, j] ++ v` to the word `u ++ [j, i] ++ v`. -/
noncomputable def cross (u : List I) (i j : I) (v : List I) {a b : Strands k α R}
    (h : Leads (u ++ [i, j] ++ v) a b) :
    ofWord (u ++ [i, j] ++ v) h ⟶ ofWord (u ++ [j, i] ++ v) h.swap :=
  cellOf _ _ (weigh k α a.1 (halfCross k u i j v))

end Strands

variable (k : Type w) [CommRing k] (α : I → X) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The 2-categories `Ũ⁻`, `U⁻` and `U⁺` of Webster, in this order, for weights with simple
roots `α i` and the matrix `Q` of polynomials.  All three have the weights as objects, and
sequences of strands of one orientation as 1-morphisms.

* `Ũ⁻` is the 2-category of the sequences and the diagrams in which every strand points
  downward, which the source finds inside the free 2-category `Ũ` of Khovanov, Lauda and
  Rouquier.  Its 1-morphisms from `λ` are the sequences `F_{i₁} ⋯ F_{iₙ} 1_λ` of downward
  strands, with target `λ - α i₁ - ⋯ - α iₙ`.  Its 2-morphisms are the `k`-linear combinations
  of the diagrams of downward strands, the vertical composites of dots and crossings, up to
  the interchange law and with no further relation.
* `U⁻` is the quotient of `Ũ⁻` by the quiver Hecke relations.  It has the objects and the
  1-morphisms of `Ũ⁻`, and every space of 2-morphisms is that of `Ũ⁻` divided by the relations
  generated, under both compositions, by the relations `KacMoody.halfRel` between dots and
  crossings in every region: a dot slides through a crossing of two strands of different
  colours, and through a crossing of two strands of one colour up to an identity term; two
  strands of colours `i ≠ j` that cross twice give `Q i j` in their dots, and two strands of
  one colour that cross twice give zero; the two ways of crossing three strands agree, except
  for colours `i, j, i` with `i ≠ j`, where they differ by a divided difference of `Q i j`.
* `U⁺` is the same with every strand pointing upward: its 1-morphisms from `λ` are the
  sequences `E_{i₁} ⋯ E_{iₙ} 1_λ` of upward strands, with target `λ + α i₁ + ⋯ + α iₙ`, and its
  2-morphisms are the combinations of diagrams of upward strands modulo the same relations.

See more: webster-knot-invariants-higher-rep p.11
See more: webster-knot-invariants-higher-rep p.11
Convention: `Ũ⁻` is given by its own generators, the dots and crossings of downward strands in every region, not cut out of a 2-category `Ũ`; the relations are Rouquier's, in his signs, for an arbitrary matrix `Q`, and do not see the weights; the weights form any abelian group and `k` is any commutative ring. -/
def strandTwoCategories :=
  (Strands k (fun i => -α i) fun _ _ => ∅, Strands k (fun i => -α i) (halfRel k Q),
    Strands k α (halfRel k Q))

namespace strandTwoCategories

/-- The 2-category `Ũ⁻`: the first of the three, which does not depend on `Q`. -/
abbrev UTildeMinus :=
  (strandTwoCategories k α Q).1

/-- The 2-category `U⁻`: the second of the three. -/
abbrev UMinus :=
  (strandTwoCategories k α Q).2.1

/-- The 2-category `U⁺`: the third of the three. -/
abbrev UPlus :=
  (strandTwoCategories k α Q).2.2

namespace UTildeMinus

instance bicategory : Bicategory (UTildeMinus k α Q) :=
  (UTildeMinus k α Q).str.1

instance homPreadditive (a b : UTildeMinus k α Q) : Preadditive (a ⟶ b) :=
  (UTildeMinus k α Q).str.2.2.1 a b

instance homLinear (a b : UTildeMinus k α Q) : Linear k (a ⟶ b) :=
  (UTildeMinus k α Q).str.2.2.2.1 a b

/-- The weight `λ` as an object of `Ũ⁻`. -/
def obj (lam : X) : UTildeMinus k α Q :=
  Strands.obj k _ _ lam

variable {k α Q} in
/-- The word of a 1-morphism of `Ũ⁻`: the colours of its strands from left to right. -/
def word {a b : UTildeMinus k α Q} (f : a ⟶ b) : List I :=
  Strands.word f

/-- The word `w` of downward strands leads from the weight `λ` to the weight `μ` in `Ũ⁻`. -/
def Leads (w : List I) (lam mu : X) : Prop :=
  Strands.Leads w (obj k α Q lam) (obj k α Q mu)

variable {k α Q} in
/-- Exchanging two neighbouring strands of a word does not change where it leads. -/
theorem Leads.swap {u : List I} {i j : I} {v : List I} {lam mu : X}
    (h : Leads k α Q (u ++ [i, j] ++ v) lam mu) : Leads k α Q (u ++ [j, i] ++ v) lam mu :=
  Strands.Leads.swap h

/-- The sequence `F_{i₁} ⋯ F_{iₙ} 1_λ` of downward strands of colours `w = [i₁, …, iₙ]`, a
1-morphism of `Ũ⁻` from `λ` to the weight `μ` to which `w` leads. -/
def F (w : List I) {lam mu : X} (h : Leads k α Q w lam mu) : obj k α Q lam ⟶ obj k α Q mu :=
  Strands.ofWord w h

/-- The dot on the downward strand of colour `i` between the words `u` and `v`, in `Ũ⁻`. -/
noncomputable def dot (u : List I) (i : I) (v : List I) {lam mu : X}
    (h : Leads k α Q (u ++ [i] ++ v) lam mu) :
    F k α Q (u ++ [i] ++ v) h ⟶ F k α Q (u ++ [i] ++ v) h :=
  Strands.dot u i v h

/-- The crossing of the downward strands of colours `i`, `j` between the words `u` and `v`, in
`Ũ⁻`: from `u ++ [i, j] ++ v` to `u ++ [j, i] ++ v`. -/
noncomputable def cross (u : List I) (i j : I) (v : List I) {lam mu : X}
    (h : Leads k α Q (u ++ [i, j] ++ v) lam mu) :
    F k α Q (u ++ [i, j] ++ v) h ⟶ F k α Q (u ++ [j, i] ++ v) h.swap :=
  Strands.cross u i j v h

end UTildeMinus

namespace UMinus

instance bicategory : Bicategory (UMinus k α Q) :=
  (UMinus k α Q).str.1

instance homPreadditive (a b : UMinus k α Q) : Preadditive (a ⟶ b) :=
  (UMinus k α Q).str.2.2.1 a b

instance homLinear (a b : UMinus k α Q) : Linear k (a ⟶ b) :=
  (UMinus k α Q).str.2.2.2.1 a b

/-- The weight `λ` as an object of `U⁻`. -/
def obj (lam : X) : UMinus k α Q :=
  Strands.obj k _ _ lam

variable {k α Q} in
/-- The word of a 1-morphism of `U⁻`: the colours of its strands from left to right. -/
def word {a b : UMinus k α Q} (f : a ⟶ b) : List I :=
  Strands.word f

/-- The word `w` of downward strands leads from the weight `λ` to the weight `μ` in `U⁻`. -/
def Leads (w : List I) (lam mu : X) : Prop :=
  Strands.Leads w (obj k α Q lam) (obj k α Q mu)

variable {k α Q} in
/-- Exchanging two neighbouring strands of a word does not change where it leads. -/
theorem Leads.swap {u : List I} {i j : I} {v : List I} {lam mu : X}
    (h : Leads k α Q (u ++ [i, j] ++ v) lam mu) : Leads k α Q (u ++ [j, i] ++ v) lam mu :=
  Strands.Leads.swap h

/-- The sequence `F_{i₁} ⋯ F_{iₙ} 1_λ` of downward strands of colours `w = [i₁, …, iₙ]`, a
1-morphism of `U⁻` from `λ` to the weight `μ` to which `w` leads. -/
def F (w : List I) {lam mu : X} (h : Leads k α Q w lam mu) : obj k α Q lam ⟶ obj k α Q mu :=
  Strands.ofWord w h

/-- The dot on the downward strand of colour `i` between the words `u` and `v`, in `U⁻`. -/
noncomputable def dot (u : List I) (i : I) (v : List I) {lam mu : X}
    (h : Leads k α Q (u ++ [i] ++ v) lam mu) :
    F k α Q (u ++ [i] ++ v) h ⟶ F k α Q (u ++ [i] ++ v) h :=
  Strands.dot u i v h

/-- The crossing of the downward strands of colours `i`, `j` between the words `u` and `v`, in
`U⁻`: from `u ++ [i, j] ++ v` to `u ++ [j, i] ++ v`. -/
noncomputable def cross (u : List I) (i j : I) (v : List I) {lam mu : X}
    (h : Leads k α Q (u ++ [i, j] ++ v) lam mu) :
    F k α Q (u ++ [i, j] ++ v) h ⟶ F k α Q (u ++ [j, i] ++ v) h.swap :=
  Strands.cross u i j v h

end UMinus

namespace UPlus

instance bicategory : Bicategory (UPlus k α Q) :=
  (UPlus k α Q).str.1

instance homPreadditive (a b : UPlus k α Q) : Preadditive (a ⟶ b) :=
  (UPlus k α Q).str.2.2.1 a b

instance homLinear (a b : UPlus k α Q) : Linear k (a ⟶ b) :=
  (UPlus k α Q).str.2.2.2.1 a b

/-- The weight `λ` as an object of `U⁺`. -/
def obj (lam : X) : UPlus k α Q :=
  Strands.obj k _ _ lam

variable {k α Q} in
/-- The word of a 1-morphism of `U⁺`: the colours of its strands from left to right. -/
def word {a b : UPlus k α Q} (f : a ⟶ b) : List I :=
  Strands.word f

/-- The word `w` of upward strands leads from the weight `λ` to the weight `μ` in `U⁺`. -/
def Leads (w : List I) (lam mu : X) : Prop :=
  Strands.Leads w (obj k α Q lam) (obj k α Q mu)

variable {k α Q} in
/-- Exchanging two neighbouring strands of a word does not change where it leads. -/
theorem Leads.swap {u : List I} {i j : I} {v : List I} {lam mu : X}
    (h : Leads k α Q (u ++ [i, j] ++ v) lam mu) : Leads k α Q (u ++ [j, i] ++ v) lam mu :=
  Strands.Leads.swap h

/-- The sequence `E_{i₁} ⋯ E_{iₙ} 1_λ` of upward strands of colours `w = [i₁, …, iₙ]`, a
1-morphism of `U⁺` from `λ` to the weight `μ` to which `w` leads. -/
def E (w : List I) {lam mu : X} (h : Leads k α Q w lam mu) : obj k α Q lam ⟶ obj k α Q mu :=
  Strands.ofWord w h

/-- The dot on the upward strand of colour `i` between the words `u` and `v`, in `U⁺`. -/
noncomputable def dot (u : List I) (i : I) (v : List I) {lam mu : X}
    (h : Leads k α Q (u ++ [i] ++ v) lam mu) :
    E k α Q (u ++ [i] ++ v) h ⟶ E k α Q (u ++ [i] ++ v) h :=
  Strands.dot u i v h

/-- The crossing of the upward strands of colours `i`, `j` between the words `u` and `v`, in
`U⁺`: from `u ++ [i, j] ++ v` to `u ++ [j, i] ++ v`. -/
noncomputable def cross (u : List I) (i j : I) (v : List I) {lam mu : X}
    (h : Leads k α Q (u ++ [i, j] ++ v) lam mu) :
    E k α Q (u ++ [i, j] ++ v) h ⟶ E k α Q (u ++ [j, i] ++ v) h.swap :=
  Strands.cross u i j v h

end UPlus

end strandTwoCategories

end KacMoody
