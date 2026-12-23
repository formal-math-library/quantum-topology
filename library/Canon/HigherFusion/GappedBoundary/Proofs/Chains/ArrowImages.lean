/-
Images of invertible arrows in homotopy bicategories of cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairPseudofunctor
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PinsNaturality
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.MarkedMap
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.WitnessTrivial
import Canon.Lemmas.HigherFusion.GappedBoundary.PairTransport
import Mathlib.CategoryTheory.Bicategory.EqToHom

/-!
# Squares with invertible sides as conjugations

A map of fold Segal spaces carries the 1-morphism of an arrow to that of its image.  So a square
from the image of an endomorphism `u` to an arrow `r`, with one invertible side on both ends, says
that the 1-morphism of `r` is a conjugate of the image of that of `u`, by one equivalence for all
of them.

* `HigherFusion.exists_equivalence_of_arrow`: the conjugation.
* `HigherFusion.isEquivalence_mapFunctor_pair`: pair spans are jointly equivalences on 1-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- 1-morphisms with one edge, between equal objects, are isomorphic. -/
theorem nonempty_iso_of_edge {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {k : IsMarked σ} {a b a' b' : MarkedBicat k} (f : a ⟶ b)
    (f' : a' ⟶ b') (ea : a = a') (eb : b = b') (e : f.edge = f'.edge) :
    Nonempty (f ≫ eqToHom eb ≅ eqToHom ea ≫ f') := by
  subst ea eb
  exact ⟨ρ_ f ≪≫ eqToIso (MarkedArr.ext' e) ≪≫ (λ_ f').symm⟩

/-- An equality of objects as an equivalence. -/
def eqEquivalence {B : Type*} [Bicategory B] {a b : B} (e : a = b) : a ≌ b :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := eqToHom e) (g := eqToHom e.symm)
    (Bicategory.eqToHomTransIso e e.symm) (Bicategory.eqToHomTransIso e.symm e).symm

variable {n : ℕ} {W V : NUpleSimplicialSpace.{u} (n + 2)} (φ : W ⟶ V)
  (hW : IsCompleteNFoldSegal W) (hV : IsCompleteNFoldSegal V)

/-- The image of an object. -/
theorem markedMap_obj_pt (t : W.Obj) :
    (markedMap φ hW hV).obj (pt hW t) = pt hV (objMap φ t) :=
  markedBicat_ext (mapPoint_objMark φ t)

/-- The image of the 1-morphism of an arrow is that of the image of the arrow. -/
theorem nonempty_mapHom_arr {t t' : W.Obj} (a : (W.homSpace t t').Obj) :
    Nonempty ((markedMap φ hW hV).mapHom (arr hW a) ≫ eqToHom (markedMap_obj_pt φ hW hV t') ≅
      eqToHom (markedMap_obj_pt φ hW hV t) ≫ arr hV (objMap (homSpaceMap φ t t') a)) :=
  nonempty_iso_of_edge _ _ _ _ (mapPoint_edge_arrFunctor φ rfl rfl hW hV a)

/-- The conjugate of a conjugate. -/
theorem nonempty_conj_iso {B : Type*} [Bicategory B] {x x' y z : B} {f : x ⟶ x} {g : x' ⟶ x'}
    {r : y ⟶ y} (e : x ≌ x') (a : x' ≌ y) (b : y ≌ z) (hf : f ≫ e.hom ≅ e.hom ≫ g)
    (hg : g ≫ a.hom ≅ a.hom ≫ r) :
    Nonempty ((b.inv ≫ a.inv ≫ e.inv) ≫ f ≫ e.hom ≫ a.hom ≫ b.hom ≅ b.inv ≫ r ≫ b.hom) :=
  ⟨(α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (α_ _ _ _)) ≪≫ Bicategory.whiskerLeftIso _
    (Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso hf _ ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso hg _ ≪≫
        α_ _ _ _)) ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso e.counit _ ≪≫ λ_ _) ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso a.counit _ ≪≫ λ_ _)⟩

include hW in
/-- **Squares over an invertible arrow are conjugations by one equivalence.** -/
theorem exists_equivalence_of_arrow (t : W.Obj) {p : V.Obj}
    (a : (V.homSpace (objMap φ t) p).Obj) [IsIso (hoCat.homMk a)]
    {z : MarkedBicat (isMarked_cells hV)} (b : pt hV p ≌ z) :
    ∃ E : (markedMap φ hW hV).obj (pt hW t) ≌ z, ∀ (v : (W.homSpace t t).Obj)
      (r : (V.homSpace p p).Obj),
      hoCat.homMk (objMap (homSpaceMap φ t t) v) ≫ hoCat.homMk a =
        hoCat.homMk a ≫ hoCat.homMk r →
      Nonempty (E.inv ≫ (markedMap φ hW hV).mapHom (arr hW v) ≫ E.hom ≅
        b.inv ≫ arr hV r ≫ b.hom) := by
  obtain ⟨ea, hea⟩ := isInvertible_iff_exists_equivalence.1
    (isInvertible_arr hV (asIso (hoCat.homMk a)) (a := a) rfl)
  let e₀ := eqEquivalence (markedMap_obj_pt φ hW hV t)
  let e : (markedMap φ hW hV).obj (pt hW t) ≌ z :=
    Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := e₀.hom ≫ ea.hom ≫ b.hom) (g := b.inv ≫ ea.inv ≫ e₀.inv)
      (e₀.unit ≪≫ Bicategory.whiskerLeftIso _ ((λ_ _).symm ≪≫
        Bicategory.whiskerRightIso (ea.unit ≪≫ Bicategory.whiskerLeftIso _ ((λ_ _).symm ≪≫
          Bicategory.whiskerRightIso b.unit _ ≪≫ α_ _ _ _)) _ ≪≫
        α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (α_ _ _ _ ≪≫
          Bicategory.whiskerLeftIso _ (α_ _ _ _))) ≪≫
        Bicategory.whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm)
      ((α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _
        ((α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso e₀.counit _ ≪≫ λ_ _) ≪≫
          (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso ea.counit _ ≪≫ λ_ _) ≪≫ b.counit)
  refine ⟨e, fun v r h => ?_⟩
  obtain ⟨i⟩ := nonempty_mapHom_arr φ hW hV v
  obtain ⟨c, hc, ⟨j⟩⟩ := exists_comp_arr_iso hV (objMap (homSpaceMap φ t t) v) a
  obtain ⟨c', hc', ⟨j'⟩⟩ := exists_comp_arr_iso hV a r
  obtain ⟨l⟩ := nonempty_arr_iso hV (hc.trans (h.trans hc'.symm))
  obtain ⟨k⟩ := nonempty_conj_iso e₀ ea b i
    (hea ▸ (j ≪≫ l ≪≫ j'.symm) : arr hV _ ≫ ea.hom ≅ ea.hom ≫ arr hV r)
  exact ⟨k⟩

variable {V' : NUpleSimplicialSpace.{u} (n + 2)} {α : W ⟶ V} {β : W ⟶ V'}

/-- The legs of a pair span are jointly equivalences on 1-morphisms. -/
theorem isEquivalence_mapFunctor_pair (hs : BraidedDualizability.Reading.IsPairSpan α β)
    (hV' : IsCompleteNFoldSegal V') (a a' : MarkedBicat (isMarked_cells hW)) :
    (((markedMap α hW hV).pseudofunctor.mapFunctor a a').prod'
      ((markedMap β hW hV').pseudofunctor.mapFunctor a a')).IsEquivalence :=
  hs.isEquivalence_cells a a'

end HigherFusion
