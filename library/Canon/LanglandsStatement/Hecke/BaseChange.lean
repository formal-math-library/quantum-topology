import Canon.LanglandsStatement.Hecke.Twist

/-!
# Base change of the twisted Hecke correspondence

The maps over `h`, `h'` and `r` of the gerbe of pairs of roots on the Hecke stack are formed over
any prestack `T` of tuples of points.  A map `T' ⟶ T` gives maps of these gerbes and of the
products of the gerbe of square roots on `Bun_G` with `T'` and `T`, and the maps over `h` and `h'`
commute with them.

## Main definitions

* `LanglandsStatement.heckeGerbeBaseChange`: the map of gerbes of pairs of roots.
* `LanglandsStatement.rootGerbeBaseChange`: the map of the products of the gerbe of square roots.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry

namespace LanglandsStatement

/-- The map `(√L) × T' ⟶ (√L) × T` of a map `t : T' ⟶ T`, on the products with a gerbe of square
roots: the root stays and the point of `T'` goes to its image.

See more: glc-i-construction-functor p.9 -/
def rootGerbeBaseChange {k : Type u} [CommRing k] {W : ClassicalPrestack k} (L : StackLine W)
    {T T' : ClassicalPrestack k} (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    ((squareRootGerbe L).prod T').toBasedCategory ⥤ᵇ
      ((squareRootGerbe L).prod T).toBasedCategory :=
  ClassicalPrestack.prodLift (ClassicalPrestack.fiberProductFst _ _)
    ((ClassicalPrestack.fiberProductSnd _ _).comp t)

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
  (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)
  {T T' : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)

/-- The map of the gerbes of pairs of roots on the Hecke stack base changed to `T'` and to `T`,
over a map `t : T' ⟶ T` of prestacks over the tuples of points.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.9 -/
def heckeGerbeBaseChange : (heckeGerbe L ρ r (t.comp g)).toBasedCategory ⥤ᵇ
    (heckeGerbe L ρ r g).toBasedCategory :=
  ClassicalPrestack.fiberProductMap (heckeRootsPoints L ρ r) g t

end LanglandsStatement

end
