/-
The category of Lagrangian q-cobordisms, after Cheptea–Habiro–Massuyeau, A functorial LMO
invariant for Lagrangian cobordisms, §4.1.
-/
import Canon.FiniteTypeFoundations.Cobordism.Category
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.Topology.Knot.Kontsevich.Word
import Canon.Lemmas.Tangle.Parenthesized
import Mathlib.CategoryTheory.Category.Cat

/-!
# Lagrangian q-cobordisms

The objects of `LCob_q` are the non-associative words in one letter, the empty word among them,
and a morphism from `w` to `v` is a Lagrangian cobordism from `F_|w|` to `F_|v|`; they compose as
in `LCob`.  The tensor product is the juxtaposition of words and of cobordisms.

## Main definitions

* `FiniteTypeFoundations.LCobQ`, `LCobQ.category`: the category.
* `FiniteTypeFoundations.LCobQ.tensor`, `LCobQ.tensorHom`: its tensor product.
-/

open CategoryTheory

noncomputable section

namespace FiniteTypeFoundations

/-- The objects of the category of Lagrangian q-cobordisms: the non-associative words in a single
letter, the empty word among them, kept apart from the words so that the category does not sit on
them. -/
def LCobQObj : Type :=
  NonAssocWord Unit

/-- The object of a word. -/
def LCobQObj.of (w : NonAssocWord Unit) : LCobQObj :=
  w

/-- The word of an object. -/
def LCobQObj.word (a : LCobQObj) : NonAssocWord Unit :=
  a

/-- The object of `LCob` under a word: its length. -/
abbrev LCobQObj.toLCob (a : LCobQObj) : LCobObj :=
  LCobObj.of (NonAssocWord.length (a : NonAssocWord Unit))

/-- The category `LCob_q`: the objects are the non-associative words in one letter, the morphisms
from the word `w` to the word `v` are the morphisms of `LCob` from `|w|` to `|v|`, the classes of
Lagrangian cobordisms from `F_|w|` to `F_|v|`, composed as there; the identity of `w` is that of
`|w|`.

See more: chm-functorial-lmo-invariant p.21
Convention: as in `LCob` here, `M ≫ N` puts `M` on the top; the source writes it `N ∘ M`. -/
abbrev LCobQ.category : Category.{1} LCobQObj where
  Hom a b := LagrangianClass (NonAssocWord.length (a : NonAssocWord Unit))
    (NonAssocWord.length (b : NonAssocWord Unit))
  id a := CategoryStruct.id (obj := LCobObj) a.toLCob
  comp {a b c} u v :=
    CategoryStruct.comp (obj := LCobObj) (X := a.toLCob) (Y := b.toLCob) (Z := c.toLCob) u v
  id_comp {a b} u := Category.id_comp (obj := LCobObj) (X := a.toLCob) (Y := b.toLCob) u
  comp_id {a b} u := Category.comp_id (obj := LCobObj) (X := a.toLCob) (Y := b.toLCob) u
  assoc {a b c d} u v w := Category.assoc (obj := LCobObj) (W := a.toLCob) (X := b.toLCob)
    (Y := c.toLCob) (Z := d.toLCob) u v w

/-- Lagrangian q-cobordisms form a category. -/
instance LCobQObj.instCategory : Category.{1} LCobQObj :=
  LCobQ.category

/-- The category **`LCob_q` of Lagrangian q-cobordisms**, bundled: its objects are the
non-associative words in the single letter, possibly empty, and its morphisms are those of
`LCobQ.category`.

See more: chm-functorial-lmo-invariant p.21 -/
def LCobQ : Cat.{1, 0} :=
  @Cat.of LCobQObj LCobQ.category

namespace LCobQ

open LCobQObj (word)

/-- The tensor product of two objects: the word `(wv)`.

See more: chm-functorial-lmo-invariant p.21
Convention: the empty word is a unit, `(∅v) = v = (v∅)`. -/
def tensor (a b : LCobQ) : LCobQ :=
  LCobQObj.of (word a * word b)

/-- The length of a product word is the sum of the lengths. -/
theorem length_tensor (a b : LCobQ) :
    (word (tensor a b)).length = (word a).length + (word b).length :=
  NonAssocWord.length_mul _ _

/-- The tensor product of two morphisms: the juxtaposition of the cobordisms, the first on the
left, between the product words.

See more: chm-functorial-lmo-invariant p.21
Convention: it is `LagrangianClass.tensor` moved along the equality of the length of a product word with the sum of the lengths. -/
def tensorHom {a a' b b' : LCobQ} (u : a ⟶ a') (v : b ⟶ b') : tensor a b ⟶ tensor a' b' :=
  cast (congrArg₂ LagrangianClass (length_tensor a b).symm (length_tensor a' b').symm)
    (LagrangianClass.tensor (g := (word a).length) (f := (word a').length) (h := (word b).length)
      (k := (word b').length) u v)

end LCobQ

end FiniteTypeFoundations

end
