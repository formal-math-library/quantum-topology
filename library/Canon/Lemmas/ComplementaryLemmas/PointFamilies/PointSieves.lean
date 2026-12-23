import Canon.Lemmas.ComplementaryLemmas.PointFamilies.PointDescent
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Mathlib.CategoryTheory.ObjectProperty.Opposite
import Mathlib.CategoryTheory.Sites.Sieves

/-!
# Descent along sieves for families indexed by the points

Let `p` and `S` be objects of a category and `R` a sieve on `S` that contains all maps from `p`
to `S`.  The families indexed by the maps from `p` to the objects over `S` are determined by their
members at the objects of `R`.

## Main results

* `ComplementaryLemmas.PointFamilies.pointFamily.isEquivalence_restrict_sieve`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.PointFamilies.pointFamily

section FullSubcategory

variable {J : Type (u + 1)} [Category.{u} J] (Q : ObjectProperty J)

/-- The nerve of the opposite of a full subcategory is a simplicial subset. -/
instance mono_nerveMap_ι_op : Mono (nerveMap Q.ι.op : nerve Q.FullSubcategoryᵒᵖ ⟶ nerve Jᵒᵖ) :=
  have := mono_of_mono_fac (h := 𝟙 _) (show (nerveMap Q.opEquivalence.inverse ≫ nerveToFull Q.op) ≫
    fullToNerve Q.op ≫ nerveMap Q.opEquivalence.functor = 𝟙 _ from rfl)
  mono_comp (nerveMap Q.opEquivalence.inverse ≫ nerveToFull Q.op)
    (InfinityCat.fullSubcomplex (nerve Jᵒᵖ) (nerveVertices Q.op)).ι

/-- It consists of the chains of objects of the subcategory. -/
theorem range_nerveMap_ι_op : Subcomplex.range (nerveMap Q.ι.op : nerve Q.FullSubcategoryᵒᵖ ⟶ _) =
    InfinityCat.fullSubcomplex (nerve Jᵒᵖ) (nerveVertices Q.op) :=
  le_antisymm (range_le_fullSubcomplex _ fun x => (nerveEquiv x).unop.property) fun _ x hx =>
    ⟨(fullToNerve Q.op ≫ nerveMap Q.opEquivalence.functor).app _ ⟨x, hx⟩, rfl⟩

end FullSubcategory

variable {B : Type (u + 1)} [Category.{u} B] {D : SSet.{u + 1}} {p S : B}

/-- Maps between points of objects over `S` are compatible with the maps to `S`. -/
theorem point_hom {x y : CostructuredArrow (Over.forget S).op (op p)} (f : x ⟶ y) :
    x.hom.unop ≫ x.left.unop.hom = y.hom.unop ≫ y.left.unop.hom := by
  rw [← CostructuredArrow.w f, ← Over.w f.left.unop]
  exact Category.assoc _ _ _

variable (p S) in
/-- A point of an object over `S`, as the point over `S`. -/
def atPoint : CostructuredArrow (Over.forget S).op (op p) ⥤
    CostructuredArrow (Over.forget S).op (op p) where
  obj x := .mk (Y := op (Over.mk (x.hom.unop ≫ x.left.unop.hom))) (𝟙 (op p))
  map f := CostructuredArrow.homMk (Over.homMk (𝟙 p) ((Category.id_comp _).trans (point_hom f))).op
    (by exact Category.id_comp (𝟙 (op p)))
  map_comp _ _ := by
    exact CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (Over.OverMorphism.ext
      (Category.id_comp (𝟙 p)).symm))

variable (p S) in
/-- It lies over the given object. -/
def toAtPoint : 𝟭 (CostructuredArrow (Over.forget S).op (op p)) ⟶ atPoint p S where
  app x := CostructuredArrow.homMk (Over.homMk x.hom.unop).op
    (by exact Category.comp_id x.hom)
  naturality x y f := by
    exact CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (Over.OverMorphism.ext
      ((congrArg Quiver.Hom.unop (CostructuredArrow.w f)).trans (Category.id_comp _).symm)))

variable [Quasicategory D]

/-- Sections of the families indexed by the points descend along a sieve that contains all
points. -/
theorem descends_sieve (R : Sieve S)
    (hR : ∀ x : p ⟶ S, R x) : MarkedPair.Descends (proj D (op p)) (nerveMap (Over.forget S).op)
      (nerveMap (ObjectProperty.ι fun f : Over S => R f.hom).op) := by
  rw [MarkedPair.descends_iff_extends (isCoCartesianFibration_proj D _), range_nerveMap_ι_op]
  exact extends_of_deformation _ _ (toAtPoint p S) fun x => hR _

/-- The families over `S` indexed by the points are determined by their members at the objects of a
sieve that contains all points. -/
theorem isEquivalence_restrict_sieve (R : Sieve S) (hR : ∀ x : p ⟶ S, R x) :
    IsEquivalence (coCartesianSectionsRestrict (proj D (op p))
      (fst (nerve (Over S)ᵒᵖ) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (Over.forget S).op)
      (nerveMap (ObjectProperty.ι fun f : Over S => R f.hom).op)) := by
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  refine isEquivalence_coCartesianSectionsRestrict_of_descends (isCoCartesianFibration_proj D _) _ _
    fun t => ?_
  obtain rfl : t = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [MarkedPair.baseAt_fst]
  exact descends_sieve R hR

end ComplementaryLemmas.PointFamilies.pointFamily
