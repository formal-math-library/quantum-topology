import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Canon.Lemmas.InfinityCat.RelativeNerveCone
import Canon.DerivedGeometry.RanFunctor
import Mathlib.CategoryTheory.Category.ULift

/-!
# Families of restrictions over surjections

A diagram `D` of infinity-categories with restriction functors gives a family over the opposite of
the nerve of its index category whose cartesian edges are the restrictions: the opposite of the
relative nerve of the opposite diagram.  Its coCartesian edges, where they exist, are the left
adjoints of the restrictions.  For a prestack `W`, the infinity-categories `QCoh (W_{X^I})` and
`QCoh (Maps(X_dR, W) × (X^I)_dR)` form such diagrams over the non-empty finite sets and their
surjections, with restriction to diagonals.

## Main definitions

* `LanglandsStatement.surjectionBase`: the base of the families over surjections.
* `LanglandsStatement.restrictionFamily D`: the family of a diagram of restrictions.
* `LanglandsStatement.spreadSheaves X W`, `LanglandsStatement.sheavesWithTuples X W`: the two
  diagrams.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace LanglandsStatement

/-- Non-empty finite sets and surjections, as a small category of the next universe. -/
abbrev SurjectionIndex : Type (u + 1) :=
  AsSmall.{u + 1} FiniteSurjections.{u}

/-- The base of the families over surjections: the opposite of their nerve, that is, the nerve of
the opposite of the category of non-empty finite sets and surjections.  The powers `(X^I)_dR`, whose
colimit is the Ran space, are indexed by it.

See more: gaitsgory-outline-gl2 p.31
Convention: the index category, which is the opposite of the category of finite sets and surjections, is given as a simplicial set: the opposite, in Mathlib's sense, of the nerve of that category. -/
abbrev surjectionBase : SSet.{u + 1} :=
  (nerve SurjectionIndex.{u}).op

section Family

universe w

variable {I : Type w} [SmallCategory I]

/-- The family over the opposite of the nerve of `I` of a diagram `D` on `I`, read as restriction
functors: the opposite of the relative nerve of the diagram of opposites `D^op`, in which the
cartesian edges are the restrictions.

See more: lurie-htt p.221 ; lurie-htt p.213
Convention: the relative nerve, which is coCartesian over N(I), is taken in its Cartesian form (N_{D^op})^op over N(I)^op, the one of Corollary 3.2.5.20, equivalent to the unstraightening of D: values and total space are replaced by their opposites, in Mathlib's sense for simplicial sets. -/
def restrictionFamily (D : I ⥤ SSet.{w}) : SSet.{w} :=
  (Export.relativeNerve (D ⋙ opFunctor)).op

/-- The projection of the family to the opposite of the nerve of the index category.

See more: lurie-htt p.221 ; lurie-htt p.214
Convention: the projection of the relative nerve in its Cartesian form, the opposite, in Mathlib's sense for maps of simplicial sets, of that from N_{D^op} to N(I). -/
def restrictionFamily.proj (D : I ⥤ SSet.{w}) : restrictionFamily D ⟶ (nerve I).op :=
  opFunctor.map (Export.relativeNerve.proj (D ⋙ opFunctor))

/-- A natural transformation of diagrams gives a map of families. -/
def restrictionFamilyMap {D D' : I ⥤ SSet.{w}} (α : D ⟶ D') :
    restrictionFamily D ⟶ restrictionFamily D' :=
  opFunctor.map (Monadicity.nerveMapNat (Functor.whiskerRight α opFunctor))

/-- The map of families lies over the base. -/
theorem restrictionFamilyMap_proj {D D' : I ⥤ SSet.{w}} (α : D ⟶ D') :
    restrictionFamilyMap α ≫ restrictionFamily.proj D' = restrictionFamily.proj D :=
  (opFunctor.map_comp _ _).symm.trans
    (congrArg opFunctor.map (Monadicity.nerveMapNat_proj _))

/-- A cone from `C` on a diagram gives a map from the constant family at `C`. -/
def restrictionFamilyCone {C : SSet.{w}} {D : I ⥤ SSet.{w}}
    (α : (Functor.const _).obj C ⟶ D) : C ⊗ (nerve I).op ⟶ restrictionFamily D :=
  opFunctorCompOpFunctorIso.inv.app C ▷ _ ≫ opTensor C.op (nerve I) ≫
    opFunctor.map (relativeNerveCone (G := D ⋙ opFunctor)
      { app := fun i => opFunctor.map (α.app i)
        naturality := fun i j f => by
          change 𝟙 _ ≫ opFunctor.map (α.app j) = opFunctor.map (α.app i) ≫ opFunctor.map (D.map f)
          rw [Category.id_comp, ← opFunctor.map_comp, ← α.naturality]
          simp })

/-- The map of a cone lies over the base. -/
theorem restrictionFamilyCone_proj {C : SSet.{w}} {D : I ⥤ SSet.{w}}
    (α : (Functor.const _).obj C ⟶ D) :
    restrictionFamilyCone α ≫ restrictionFamily.proj D = snd C (nerve I).op :=
  rfl

end Family

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

/-- Pullback of single sheaves along the identity changes nothing. -/
theorem underlyingPullback_id (Y : Prestack k) :
    Prestack.underlyingPullback (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (Prestack.QCoh Y).ι, Prestack.underlyingPullback, Subcomplex.lift_ι,
    Prestack.pullback_id, Category.id_comp, Category.comp_id]

/-- Pullback of single sheaves along a composite is the composite. -/
theorem underlyingPullback_comp {Y Y' Y'' : Prestack k} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    Prestack.underlyingPullback (f ≫ g) =
      Prestack.underlyingPullback g ≫ Prestack.underlyingPullback f := by
  rw [← cancel_mono (Prestack.QCoh Y).ι, Category.assoc, Prestack.underlyingPullback,
    Prestack.underlyingPullback, Prestack.underlyingPullback, Subcomplex.lift_ι,
    Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc, Prestack.pullback_comp]

/-- The diagram `I ↦ QCoh (W_{X^I})` with restriction to the diagonals of surjections; for
`W = pt/G` it is the diagram of the `Rep(G)_I`.  Here `W` is any prestack, `X` any scheme and `k`
any commutative `ℚ`-algebra; in the source `X` is a smooth projective curve over an algebraically
closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.33 ; gaitsgory-outline-gl2 p.31
Convention: the source has one category over the Ran space; here its terms at the finite sets are kept as a diagram, whose values are the underlying infinity-categories of sheaves; as Ran(X) is the colimit of the (X^I)_dR, the source's category is the limit of this diagram. -/
def spreadSheaves : AsSmall.{u + 1} FiniteSurjections.{u} ⥤ SSet.{u + 1} where
  obj I := (Prestack.QCoh (spreadPrestack X W (ULift.down I).carrier) : SSet.{u + 1})
  map f := Prestack.underlyingPullback (spreadDiagonal X W (ULift.down f).toFun)
  map_id I := by
    rw [show (ULift.down (𝟙 I)).toFun = id from rfl, spreadDiagonal_id, underlyingPullback_id]
  map_comp f g := by
    rw [show (ULift.down (f ≫ g)).toFun = (ULift.down g).toFun ∘ (ULift.down f).toFun from rfl,
      spreadDiagonal_comp, underlyingPullback_comp]

/-- The diagram `I ↦ QCoh (Maps(X_dR, W) × (X^I)_dR)` with restriction to the diagonals of
surjections.  Here `W` is any prestack, `X` any scheme and `k` any commutative `ℚ`-algebra; in the
source `X` is a smooth projective curve over an algebraically closed field of characteristic zero
and `W` is `pt/G`, so that `Maps(X_dR, W)` is the stack of local systems.

See more: gaitsgory-outline-gl2 p.33 ; gaitsgory-outline-gl2 p.31
Convention: the source has one category over the product with the Ran space; here its terms at the finite sets are kept as a diagram, whose values are the underlying infinity-categories of sheaves; as Ran(X) is the colimit of the (X^I)_dR, the source's category is the limit of this diagram. -/
def sheavesWithTuples : AsSmall.{u + 1} FiniteSurjections.{u} ⥤ SSet.{u + 1} where
  obj I := (Prestack.QCoh (localSystemsWithTuples X W (ULift.down I).carrier) : SSet.{u + 1})
  map f := Prestack.underlyingPullback (tupleChange X W (ULift.down f).toFun)
  map_id I := by
    rw [show (ULift.down (𝟙 I)).toFun = id from rfl, tupleChange_id, underlyingPullback_id]
  map_comp f g := by
    rw [show (ULift.down (f ≫ g)).toFun = (ULift.down g).toFun ∘ (ULift.down f).toFun from rfl,
      tupleChange_comp, underlyingPullback_comp]

end LanglandsStatement

end
