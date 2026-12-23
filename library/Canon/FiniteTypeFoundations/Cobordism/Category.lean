/-
The categories of cobordisms and of Lagrangian cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism
import Mathlib.CategoryTheory.Category.Cat

/-!
# The categories `Cob` and `LCob`

The objects are the natural numbers, a morphism from `g` to `f` is a class of cobordisms from
`F_g` to `F_f`, composition is stacking, the first on top, and the identity of `g` is
`F_g × [-1, 1]`.  The Lagrangian cobordisms form the subcategory `LCob`.

## Main definitions

* `FiniteTypeFoundations.Cob`, `FiniteTypeFoundations.LCob`: the two categories, bundled;
  `Cob.category` and `LCob.category` are their structures.
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory

/-- The objects of the category `Cob`: the natural numbers, kept apart from `ℕ` so that the
category does not sit on it. -/
def CobObj : Type :=
  ℕ

/-- The object with `g` handles. -/
def CobObj.of (g : ℕ) : CobObj :=
  g

/-- The number of handles of an object. -/
def CobObj.genus (a : CobObj) : ℕ :=
  a

/-- The category `Cob` of cobordisms of once-bordered surfaces.  Its objects are the genera, a
morphism from `g` to `f` is a class of cobordisms from `F_g` to `F_f`, `a ≫ b` is `a` stacked on
`b` and the identity of `g` is `F_g × [-1, 1]`.

See more: chm-functorial-lmo-invariant p.9
Convention: a morphism from g to f has F_g at the top and F_f at the bottom; the objects are natural numbers; the tensor product is a notion of its own. -/
abbrev Cob.category : Category.{1} CobObj where
  Hom a b := CobordismClass a.genus b.genus
  id a := CobordismClass.mk (Cobordism.identity a.genus)
  comp a b := CobordismClass.comp a b
  id_comp := CobordismClass.identity_comp
  comp_id := CobordismClass.comp_identity
  assoc := CobordismClass.comp_assoc

/-- Cobordisms form a category. -/
instance CobObj.instCategory : Category.{1} CobObj :=
  Cob.category

/-- The category **`Cob` of cobordisms** of once-bordered surfaces, bundled: its objects are the
natural numbers and its morphisms, composition and identities are those of `Cob.category`.

See more: chm-functorial-lmo-invariant p.9
Convention: a morphism from g to f has F_g at the top and F_f at the bottom; the tensor product is a notion of its own. -/
def Cob : Cat.{1, 0} :=
  @Cat.of CobObj Cob.category

/-- The object of `Cob` with `g` handles. -/
def Cob.of (g : ℕ) : Cob :=
  CobObj.of g

/-- The objects of the category `LCob`: the natural numbers, kept apart from `ℕ` so that the
category does not sit on it. -/
def LCobObj : Type :=
  ℕ

/-- The object with `g` handles. -/
def LCobObj.of (g : ℕ) : LCobObj :=
  g

/-- The number of handles of an object. -/
def LCobObj.genus (a : LCobObj) : ℕ :=
  a

/-- The category `LCob` of Lagrangian cobordisms, the subcategory of `Cob` of the classes which
have a Lagrangian representative.  Its objects are the genera, `a ≫ b` is `a` stacked on `b` and
the identity of `g` is `F_g × [-1, 1]`.

See more: chm-functorial-lmo-invariant p.10
Convention: a morphism from g to f has F_g at the top and F_f at the bottom; the monoidal structure is a notion of its own. -/
abbrev LCob.category : Category.{1} LCobObj where
  Hom a b := LagrangianClass a.genus b.genus
  id a := LagrangianClass.mk (Cobordism.identity a.genus)
    (Cobordism.isLagrangian_identity a.genus)
  comp a b := LagrangianClass.comp a b
  id_comp a := Subtype.ext (CobordismClass.identity_comp a.1)
  comp_id a := Subtype.ext (CobordismClass.comp_identity a.1)
  assoc a b c := Subtype.ext (CobordismClass.comp_assoc a.1 b.1 c.1)

/-- Lagrangian cobordisms form a category. -/
instance LCobObj.instCategory : Category.{1} LCobObj :=
  LCob.category

/-- The category **`LCob` of Lagrangian cobordisms**, bundled: its objects are the natural numbers
and its morphisms, composition and identities are those of `LCob.category`.

See more: chm-functorial-lmo-invariant p.10
Convention: a morphism from g to f has F_g at the top and F_f at the bottom; the monoidal structure is a notion of its own. -/
def LCob : Cat.{1, 0} :=
  @Cat.of LCobObj LCob.category

/-- The object of `LCob` with `g` handles. -/
def LCob.of (g : ℕ) : LCob :=
  LCobObj.of g

end FiniteTypeFoundations

end
