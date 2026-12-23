import Canon.Lemmas.ClassicalLanglands.KFlatFamily.ChangeProperty
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineFamily
import Canon.Lemmas.InfinityCat.RelativeLocalization.Push
import Mathlib.CategoryTheory.Comma.Basic

/-!
# Pullback of tuples of K-flat complexes to affine points

A tuple of K-flat complexes on a scheme and a point of the scheme over an algebra give a tuple on
the spectrum of the algebra, by a chosen coCartesian lift, functorially in both; by global
sections and semifree replacement these are simplices of the family of modules.

## Main definitions and results

* `DerivedGeometry.TuplePoint P`: tuples with affine points of their schemes.
* `DerivedGeometry.TuplePoint.pullback`, with `pullback_proj`: the pullback.
* `DerivedGeometry.TuplePoint.family`, with `family_proj`: the simplices of modules.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

section

variable {k : Type u} [CommRing k]

/-- The schemes of tuples, among the quasi-compact separated ones, contravariantly. -/
abbrev tupleSchemes {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    (hP : P ≤ qcsSchemes k) :
    Scheme.KFlatTuple P ⥤ (qcsSchemes k).FullSubcategoryᵒᵖ :=
  Scheme.KFlatTuple.ofLE hP ⋙ Scheme.KFlatTuple.proj ⋙ CategoryTheory.Prod.fst _ _

/-- Tuples of K-flat complexes with affine points of their schemes. -/
abbrev TuplePoint {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : P ≤ qcsSchemes k) :
    Type (u + 1) :=
  Comma (tupleSchemes hP) (affineSchemes k)

namespace TuplePoint

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : P ≤ qcsSchemes k)

/-- The algebra and the positions of a tuple with a point. -/
def base : TuplePoint hP ⥤ CommAlgCat.{u} k × FinPtd.{u + 1} :=
  Functor.prod' (Comma.snd _ _)
    (Comma.fst _ _ ⋙ Scheme.KFlatTuple.proj ⋙ CategoryTheory.Prod.snd _ _)

/-- A tuple with a point, as a tuple with a map out of its image. -/
def arrow : TuplePoint hP ⥤
    Comma (Scheme.KFlatTuple.proj (P := qcsSchemes k))
      (𝟭 ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})) where
  obj z :=
    { left := (Scheme.KFlatTuple.ofLE hP).obj z.left
      right := ((affineSchemes k).obj z.right, FinPtd.of z.left.arity)
      hom := (z.hom, 𝟙 (FinPtd.of z.left.arity)) }
  map {z w} θ :=
    { left := (Scheme.KFlatTuple.ofLE hP).map θ.left
      right := ((affineSchemes k).map θ.right, θ.left.index)
      w := Prod.ext θ.w ((Category.comp_id _).trans (Category.id_comp _).symm) }

variable (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- The chosen pullback of a tuple to a point. -/
def pullback : TuplePoint hP ⥤ Scheme.KFlatTuple (qcsSchemes k) :=
  arrow hP ⋙ c.push

/-- The pullback lies over the spectra of the algebras and the positions. -/
theorem pullback_proj :
    pullback hP c ⋙ Scheme.KFlatTuple.proj =
      base hP ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) := by
  refine CategoryTheory.Functor.hext (fun z => c.obj_proj ((arrow hP).obj z)) fun z w θ => ?_
  have h := IsHomLift.fac' (Scheme.KFlatTuple.proj (P := qcsSchemes k)) ((arrow hP).map θ).right
    (c.mapLift ((arrow hP).map θ))
  exact (heq_of_eq h).trans
    ((eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl))

/-- A map of tuples with points that is coCartesian on tuples pulls back to a coCartesian map. -/
theorem isStronglyCocartesian_pullback_map {z w : TuplePoint hP} (θ : z ⟶ w) [IsIso θ.left] :
    (Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsStronglyCocartesian ((arrow hP).map θ).right
      ((pullback hP c).map θ) :=
  have : IsIso ((arrow hP).map θ).left :=
    inferInstanceAs (IsIso ((Scheme.KFlatTuple.ofLE hP).map θ.left))
  c.isStronglyCocartesian_push_map ((arrow hP).map θ)

end TuplePoint

end

namespace TuplePoint

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (hP : P ≤ qcsSchemes k) (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- The simplices of modules of the pullbacks to points. -/
def family : nerve (TuplePoint hP) ⟶ moduleFamily k :=
  affineFamily (pullback hP c) (base hP) (pullback_proj hP c)

/-- They lie over the resolved algebras and the positions. -/
theorem family_proj :
    family hP c ≫ moduleFamilyProj k =
      nerveMap (base hP) ≫ (affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1} :=
  affineFamily_proj _ _ _

end TuplePoint

end DerivedGeometry

end
