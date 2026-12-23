import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Rig categories

A rig category (also: ring category, bimonoidal category) is a category with an additive
symmetric monoidal structure `(⊕, 0)` and a multiplicative monoidal structure `(⊗, 1)`, such that
`⊗` distributes over `⊕` on both sides and `0` annihilates on both sides, up to natural
isomorphisms that satisfy Laplaza's coherence conditions.  It is the categorical counterpart of a
rig.  When `⊗` is symmetric and the two conditions that mention its symmetry hold as well, it
is a symmetric rig category, the counterpart of a commutative rig.

The multiplicative structure is the monoidal structure that the category carries as an instance;
in the declarations it is named `mul`, so that `mul.tensorObj a b` is `a ⊗ b` and
`mul.tensorUnit` is `1`.  The additive structure is the field `add`: `add.tensorObj a b` is
`a ⊕ b`, `add.tensorUnit` is `0` and `add.tensorHom f g` is `f ⊕ g`.  Every operation is written
with the structure it belongs to, because two monoidal structures on one category are in play.
-/

universe v u

open CategoryTheory

namespace CategoryTheory

/-- A *rig category* structure on a monoidal category `C`, whose product `mul` is the
multiplicative structure `(⊗, 1)`: a second monoidal structure `add` on `C`, the additive
structure `(⊕, 0)`, which is symmetric (`addSymm`); natural isomorphisms, the distributors
`a ⊗ (b ⊕ c) ≅ (a ⊗ b) ⊕ (a ⊗ c)` and `(a ⊕ b) ⊗ c ≅ (a ⊗ c) ⊕ (b ⊗ c)` and the annihilators
`0 ⊗ a ≅ 0` and `a ⊗ 0 ≅ 0`; and the twenty-two coherence conditions of Laplaza that do not
mention a symmetry of `⊗`.  No additive inverses of objects are asked for, and `⊗` need not be
symmetric.

See more: baez-dolan-higher-dimensional-algebra-tqft p.29
See more: baez-dolan-higher-dimensional-algebra-tqft p.29
Convention: the multiplicative structure is the monoidal instance `mul` of `C`, the additive one is the field `add`; after the four naturality conditions the fields are the conditions (I), (III)-(XIV) and (XVI)-(XXIV) of Laplaza's list, in that order; the two remaining ones, (II) and (XV), mention a symmetry of the product and are the further fields of `SymmetricRigCategory`. -/
structure RigCategory (C : Type u) [Category.{v} C] [mul : MonoidalCategory C] where
  /-- The additive monoidal structure `(⊕, 0)`. -/
  add : MonoidalCategory C
  /-- The additive structure is symmetric. -/
  addSymm : @SymmetricCategory C _ add
  /-- The left distributor `a ⊗ (b ⊕ c) ≅ (a ⊗ b) ⊕ (a ⊗ c)`. -/
  distribLeft (a b c : C) :
    mul.tensorObj a (add.tensorObj b c) ≅ add.tensorObj (mul.tensorObj a b) (mul.tensorObj a c)
  /-- The right distributor `(a ⊕ b) ⊗ c ≅ (a ⊗ c) ⊕ (b ⊗ c)`. -/
  distribRight (a b c : C) :
    mul.tensorObj (add.tensorObj a b) c ≅ add.tensorObj (mul.tensorObj a c) (mul.tensorObj b c)
  /-- The left annihilator `0 ⊗ a ≅ 0`. -/
  annihLeft (a : C) : mul.tensorObj add.tensorUnit a ≅ add.tensorUnit
  /-- The right annihilator `a ⊗ 0 ≅ 0`. -/
  annihRight (a : C) : mul.tensorObj a add.tensorUnit ≅ add.tensorUnit
  /-- The left distributor is natural in its three arguments. -/
  distribLeft_naturality {a a' b b' c c' : C} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    mul.tensorHom f (add.tensorHom g h) ≫ (distribLeft a' b' c').hom =
      (distribLeft a b c).hom ≫ add.tensorHom (mul.tensorHom f g) (mul.tensorHom f h)
  /-- The right distributor is natural in its three arguments. -/
  distribRight_naturality {a a' b b' c c' : C} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    mul.tensorHom (add.tensorHom f g) h ≫ (distribRight a' b' c').hom =
      (distribRight a b c).hom ≫ add.tensorHom (mul.tensorHom f h) (mul.tensorHom g h)
  /-- The left annihilator is natural. -/
  annihLeft_naturality {a a' : C} (f : a ⟶ a') :
    mul.whiskerLeft add.tensorUnit f ≫ (annihLeft a').hom = (annihLeft a).hom
  /-- The right annihilator is natural. -/
  annihRight_naturality {a a' : C} (f : a ⟶ a') :
    mul.whiskerRight f add.tensorUnit ≫ (annihRight a').hom = (annihRight a).hom
  /-- (I) The left distributor and the additive symmetry. -/
  distribLeft_addBraiding (a b c : C) :
    (distribLeft a b c).hom ≫ (addSymm.braiding (mul.tensorObj a b) (mul.tensorObj a c)).hom =
      mul.whiskerLeft a (addSymm.braiding b c).hom ≫ (distribLeft a c b).hom
  /-- (III) The right distributor and the additive symmetry. -/
  distribRight_addBraiding (a b c : C) :
    (distribRight a b c).hom ≫ (addSymm.braiding (mul.tensorObj a c) (mul.tensorObj b c)).hom =
      mul.whiskerRight (addSymm.braiding a b).hom c ≫ (distribRight b a c).hom
  /-- (IV) The right distributor and the additive associator. -/
  distribRight_addAssociator (a b c d : C) :
    mul.whiskerRight (add.associator a b c).hom d ≫ (distribRight a (add.tensorObj b c) d).hom ≫
        add.tensorHom (𝟙 (mul.tensorObj a d)) (distribRight b c d).hom =
      (distribRight (add.tensorObj a b) c d).hom ≫
        add.tensorHom (distribRight a b d).hom (𝟙 (mul.tensorObj c d)) ≫
          (add.associator (mul.tensorObj a d) (mul.tensorObj b d) (mul.tensorObj c d)).hom
  /-- (V) The left distributor and the additive associator. -/
  distribLeft_addAssociator (a b c d : C) :
    mul.whiskerLeft a (add.associator b c d).hom ≫ (distribLeft a b (add.tensorObj c d)).hom ≫
        add.tensorHom (𝟙 (mul.tensorObj a b)) (distribLeft a c d).hom =
      (distribLeft a (add.tensorObj b c) d).hom ≫
        add.tensorHom (distribLeft a b c).hom (𝟙 (mul.tensorObj a d)) ≫
          (add.associator (mul.tensorObj a b) (mul.tensorObj a c) (mul.tensorObj a d)).hom
  /-- (VI) The left distributor and the multiplicative associator. -/
  distribLeft_associator (a b c d : C) :
    (distribLeft (mul.tensorObj a b) c d).hom ≫
        add.tensorHom (mul.associator a b c).hom (mul.associator a b d).hom =
      (mul.associator a b (add.tensorObj c d)).hom ≫ mul.whiskerLeft a (distribLeft b c d).hom ≫
        (distribLeft a (mul.tensorObj b c) (mul.tensorObj b d)).hom
  /-- (VII) The right distributor and the multiplicative associator. -/
  distribRight_associator (a b c d : C) :
    (mul.associator (add.tensorObj a b) c d).hom ≫ (distribRight a b (mul.tensorObj c d)).hom =
      mul.whiskerRight (distribRight a b c).hom d ≫
        (distribRight (mul.tensorObj a c) (mul.tensorObj b c) d).hom ≫
          add.tensorHom (mul.associator a c d).hom (mul.associator b c d).hom
  /-- (VIII) The two distributors and the multiplicative associator. -/
  distribLeft_distribRight_associator (a b c d : C) :
    (mul.associator a (add.tensorObj b c) d).hom ≫ mul.whiskerLeft a (distribRight b c d).hom ≫
        (distribLeft a (mul.tensorObj b d) (mul.tensorObj c d)).hom =
      mul.whiskerRight (distribLeft a b c).hom d ≫
        (distribRight (mul.tensorObj a b) (mul.tensorObj a c) d).hom ≫
          add.tensorHom (mul.associator a b d).hom (mul.associator a c d).hom
  /-- (IX) The two ways of expanding `(a ⊕ b) ⊗ (c ⊕ d)` agree up to the additive exchange of
  the two middle summands. -/
  distribLeft_distribRight (a b c d : C) :
    (distribLeft (add.tensorObj a b) c d).hom ≫
        add.tensorHom (distribRight a b c).hom (distribRight a b d).hom ≫
          @MonoidalCategory.tensorμ C _ add addSymm.toBraidedCategory
            (mul.tensorObj a c) (mul.tensorObj b c) (mul.tensorObj a d) (mul.tensorObj b d) =
      (distribRight a b (add.tensorObj c d)).hom ≫
        add.tensorHom (distribLeft a c d).hom (distribLeft b c d).hom
  /-- (X) The two annihilators agree on `0 ⊗ 0`. -/
  annihLeft_zero :
    (annihLeft add.tensorUnit).hom = (annihRight add.tensorUnit).hom
  /-- (XI) The left annihilator of a sum. -/
  annihLeft_add (a b : C) :
    (distribLeft add.tensorUnit a b).hom ≫
        add.tensorHom (annihLeft a).hom (annihLeft b).hom ≫ (add.leftUnitor add.tensorUnit).hom =
      (annihLeft (add.tensorObj a b)).hom
  /-- (XII) The right annihilator of a sum. -/
  annihRight_add (a b : C) :
    (distribRight a b add.tensorUnit).hom ≫
        add.tensorHom (annihRight a).hom (annihRight b).hom ≫
          (add.leftUnitor add.tensorUnit).hom =
      (annihRight (add.tensorObj a b)).hom
  /-- (XIII) The left annihilator of `1` is the multiplicative right unitor of `0`. -/
  annihLeft_one :
    (annihLeft mul.tensorUnit).hom = (mul.rightUnitor add.tensorUnit).hom
  /-- (XIV) The right annihilator of `1` is the multiplicative left unitor of `0`. -/
  annihRight_one :
    (annihRight mul.tensorUnit).hom = (mul.leftUnitor add.tensorUnit).hom
  /-- (XVI) The left annihilator of a product. -/
  annihLeft_tensor (a b : C) :
    (annihLeft (mul.tensorObj a b)).hom =
      (mul.associator add.tensorUnit a b).inv ≫ mul.whiskerRight (annihLeft a).hom b ≫
        (annihLeft b).hom
  /-- (XVII) The two annihilators on `(a ⊗ 0) ⊗ b`. -/
  annihLeft_annihRight (a b : C) :
    (mul.associator a add.tensorUnit b).hom ≫ mul.whiskerLeft a (annihLeft b).hom ≫
        (annihRight a).hom =
      mul.whiskerRight (annihRight a).hom b ≫ (annihLeft b).hom
  /-- (XVIII) The right annihilator of a product. -/
  annihRight_tensor (a b : C) :
    (annihRight (mul.tensorObj a b)).hom =
      (mul.associator a b add.tensorUnit).hom ≫ mul.whiskerLeft a (annihRight b).hom ≫
        (annihRight a).hom
  /-- (XIX) The left distributor on `a ⊗ (0 ⊕ b)`. -/
  distribLeft_zero_add (a b : C) :
    (distribLeft a add.tensorUnit b).hom ≫
        add.tensorHom (annihRight a).hom (𝟙 (mul.tensorObj a b)) ≫
          (add.leftUnitor (mul.tensorObj a b)).hom =
      mul.whiskerLeft a (add.leftUnitor b).hom
  /-- (XX) The right distributor on `(0 ⊕ b) ⊗ a`. -/
  distribRight_zero_add (a b : C) :
    (distribRight add.tensorUnit b a).hom ≫
        add.tensorHom (annihLeft a).hom (𝟙 (mul.tensorObj b a)) ≫
          (add.leftUnitor (mul.tensorObj b a)).hom =
      mul.whiskerRight (add.leftUnitor b).hom a
  /-- (XXI) The left distributor on `a ⊗ (b ⊕ 0)`. -/
  distribLeft_add_zero (a b : C) :
    (distribLeft a b add.tensorUnit).hom ≫
        add.tensorHom (𝟙 (mul.tensorObj a b)) (annihRight a).hom ≫
          (add.rightUnitor (mul.tensorObj a b)).hom =
      mul.whiskerLeft a (add.rightUnitor b).hom
  /-- (XXII) The right distributor on `(a ⊕ 0) ⊗ b`. -/
  distribRight_add_zero (a b : C) :
    (distribRight a add.tensorUnit b).hom ≫
        add.tensorHom (𝟙 (mul.tensorObj a b)) (annihLeft b).hom ≫
          (add.rightUnitor (mul.tensorObj a b)).hom =
      mul.whiskerRight (add.rightUnitor a).hom b
  /-- (XXIII) The left distributor on `1 ⊗ (a ⊕ b)`. -/
  distribLeft_one (a b : C) :
    (distribLeft mul.tensorUnit a b).hom ≫
        add.tensorHom (mul.leftUnitor a).hom (mul.leftUnitor b).hom =
      (mul.leftUnitor (add.tensorObj a b)).hom
  /-- (XXIV) The right distributor on `(a ⊕ b) ⊗ 1`. -/
  distribRight_one (a b : C) :
    (distribRight a b mul.tensorUnit).hom ≫
        add.tensorHom (mul.rightUnitor a).hom (mul.rightUnitor b).hom =
      (mul.rightUnitor (add.tensorObj a b)).hom

/-- A *symmetric rig category* structure on a symmetric monoidal category `C`, whose product
`mul` with its symmetry `symm` is the multiplicative structure: a rig category structure that
satisfies in addition the two conditions of Laplaza that mention the symmetry of the product:
the right distributor is the left one conjugated by the symmetry, and so is the right
annihilator.

See more: baez-dolan-higher-dimensional-algebra-tqft p.29
Convention: the two further conditions are (II) and (XV) of Laplaza's list. -/
structure SymmetricRigCategory (C : Type u) [Category.{v} C] [mul : MonoidalCategory C]
    [symm : SymmetricCategory C] extends RigCategory C where
  /-- (II) The right distributor is the left distributor conjugated by the symmetry. -/
  distribRight_braiding (a b c : C) :
    (distribRight a b c).hom ≫ add.tensorHom (symm.braiding a c).hom (symm.braiding b c).hom =
      (symm.braiding (add.tensorObj a b) c).hom ≫ (distribLeft c a b).hom
  /-- (XV) The right annihilator is the left annihilator composed with the symmetry. -/
  annihRight_braiding (a : C) :
    (annihRight a).hom = (symm.braiding a add.tensorUnit).hom ≫ (annihLeft a).hom

end CategoryTheory
