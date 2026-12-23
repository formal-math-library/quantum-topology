import Canon.ClassicalLanglands.BunStack
import Canon.LanglandsStatement.Hecke.Stack

/-!
# The projections of the Hecke stack and their base change in the points

The Hecke stack `Hk_κ` maps to bundles by `h` (the bundle before the modification) and to bundles
with a tuple of points by `h'` (the modified bundle with the tuple).  For a prestack `T` over
`X^κ` the correspondence of `Hk_κ ×_{X^κ} T` from `Bun_G × T` to itself is its base change along
`T`; for `T = X^ι × X^κ` it is the one by which `Hk_κ` acts after a modification at `ι` points.

## Main definitions

* `LanglandsStatement.heckeSource`, `LanglandsStatement.heckeTarget`: `h` and `h'`.
* `LanglandsStatement.heckeBaseChange`: `Hk_κ ×_{X^κ} T` with `heckeBaseChangeSource` and
  `heckeBaseChangeTarget`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry

namespace LanglandsStatement

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom]
  (ι : Type u) [Fintype ι]

/-- The map `h` of the Hecke stack of `ι`-tuples to bundles that takes the bundle before the
modification.  The base, `X` and `G` are as general as for `heckeStack`.

See more: gaitsgory-outline-gl2 p.34
Convention: the restriction of the source's first map along X^ι → Ran(X): the Hecke stack of ι-tuples is the base change of the Ran version along this map, with a tuple of points in place of the set of its entries; ι may also be empty. -/
def heckeSource : (heckeStack X G ι).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory where
  obj A := ⟨A.algebra, A.source⟩
  map m := ⟨m.map, m.source⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The second map of the Hecke stack of `ι`-tuples to bundles, which takes the modified bundle.
The base, `X` and `G` are as general as for `heckeStack`.

See more: gaitsgory-outline-gl2 p.34
Convention: the restriction of the source's second map along X^ι → Ran(X): the Hecke stack of ι-tuples is the base change of the Ran version along this map, with a tuple of points in place of the set of its entries; ι may also be empty. -/
def heckeModified : (heckeStack X G ι).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory where
  obj A := ⟨A.algebra, A.target⟩
  map m := ⟨m.map, m.target⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The map `h'` of the Hecke stack to `Bun_G × X^ι` that takes the modified bundle and the
tuple.  The base, `X` and `G` are as general as for `heckeStack`.

See more: gaitsgory-outline-gl2 p.34 -/
def heckeTarget :
    (heckeStack X G ι).toBasedCategory ⥤ᵇ ((bunStack X G).prod (pointsStack X ι)).toBasedCategory :=
  ClassicalPrestack.prodLift (heckeModified X G ι) (heckePoints X G ι)

variable {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- The base change `Hk_ι ×_{X^ι} T` of the Hecke stack along `g : T → X^ι`.  The base, `X` and `G`
are as general as for `heckeStack`.

See more: gaitsgory-outline-gl2 p.34 -/
def heckeBaseChange : ClassicalPrestack k :=
  ClassicalPrestack.fiberProduct (heckePoints X G ι) g

/-- The base change of `h`, to `Bun_G × T`. -/
def heckeBaseChangeSource :
    (heckeBaseChange X G ι g).toBasedCategory ⥤ᵇ ((bunStack X G).prod T).toBasedCategory :=
  ClassicalPrestack.prodLift
    ((ClassicalPrestack.fiberProductFst (heckePoints X G ι) g).comp (heckeSource X G ι))
    (ClassicalPrestack.fiberProductSnd (heckePoints X G ι) g)

/-- The base change of `h'`, to `Bun_G × T`. -/
def heckeBaseChangeTarget :
    (heckeBaseChange X G ι g).toBasedCategory ⥤ᵇ ((bunStack X G).prod T).toBasedCategory :=
  ClassicalPrestack.prodLift
    ((ClassicalPrestack.fiberProductFst (heckePoints X G ι) g).comp (heckeModified X G ι))
    (ClassicalPrestack.fiberProductSnd (heckePoints X G ι) g)

/-- The map of base changes given by a map `T' → T`. -/
def heckeBaseChangeMap {T' : ClassicalPrestack k}
    (a : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    (heckeBaseChange X G ι (a.comp g)).toBasedCategory ⥤ᵇ
      (heckeBaseChange X G ι g).toBasedCategory :=
  ClassicalPrestack.fiberProductMap (heckePoints X G ι) g a

variable {ι} {κ : Type u}

omit [GrpObj G] [IsSeparated X.hom] [Fintype ι] in
/-- The map `X^κ → X^ι` of tuples of points along a map of labels. -/
def pointsStackMap (φ : ι → κ) :
    (pointsStack X κ).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap ((algSpec k).rightOp.whiskerLeft (markedPointsDiagonal X φ))

end LanglandsStatement
