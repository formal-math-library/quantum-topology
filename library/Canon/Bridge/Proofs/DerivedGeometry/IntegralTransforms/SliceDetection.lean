import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectFibreProduct
import Canon.Lemmas.CategoryTheory.Monoidal.ExteriorDetection
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.PullbackDetection
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange
import Canon.Lemmas.InfinityCat.Operators.ZeroColours

/-!
# Exterior products detect zero sheaves over the slices, over any commutative ring

Let `π : Z ⟶ Y` and `f : X ⟶ Y` be maps of prestacks and let `Z` be covered by its slices `U`
under simplicial points.  Suppose pushforward to `Z` exists, restriction to each slice keeps it
zero, and pushforward from the fibre product over a slice to the path replacement of `f` is
conservative.  Then tensor products of pullbacks of dualisable generators from the two factors
detect zero sheaves on the fibre product (Ben-Zvi, Francis and Nadler, proof of Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.isZero_of_exterior_products_slices`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Every simplicial point of a fibre product comes from the fibre product over the slice under
its image. -/
theorem exists_simplicialPoint_mapLeft {X Y Z : Prestack k} (π : Z ⟶ Y) (f : X ⟶ Y)
    (w : (simplicialPointsOf (fibreProduct π f) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌) (w' : (simplicialPointsOf
        (fibreProduct (pointSlice.toBase Z z.1.1 ≫ π) f) : SSet.{u + 1}) _⦋0⦌),
      (simplicialPointsMap (fibreProduct.mapLeft (g := f) (pointSlice.toBase Z z.1.1)
        (rfl : pointSlice.toBase Z z.1.1 ≫ π = pointSlice.toBase Z z.1.1 ≫ π))).app _ w' = w := by
  let z := (simplicialPointsMap (fibreProduct.fst π f)).app _ w
  let t := pointSlice.toBase Z z.1.1
  let j := fibreProduct.mapLeft (g := f) t (rfl : t ≫ π = t ≫ π)
  have hpb : IsPullback (Hom.points j) (Hom.points (fibreProduct.fst (t ≫ π) f))
      (Hom.points (fibreProduct.fst π f)) (Hom.points t) := by
    refine IsPullback.of_right ?_ ?_ (isPullback_points_toPathReplacement π f)
    · change IsPullback (Hom.points (j ≫ fibreProduct.toPathReplacement π f)) _ _
        (Hom.points (t ≫ π))
      rw [fibreProduct.mapLeft_toPathReplacement]
      exact isPullback_points_toPathReplacement (t ≫ π) f
    · exact congrArg Hom.points (fibreProduct.mapLeft_fst (g := f) t rfl)
  obtain ⟨p, hp, -⟩ := Limits.Types.exists_of_isPullback
    (hpb.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) w.1.1
    (pointSlice.identityPoint Z z.1.1) (pointSlice.toBase_identityPoint Z z.1.1).symm
  refine ⟨z, ⟨(p, w.1.2), ?_⟩, Subtype.ext (Prod.ext hp rfl)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj j) _) p).symm.trans
    ((congrArg ((fibreProduct π f).proj.app _) hp).trans w.2)

variable (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))

/-- The colour functor of pullback carries a sheaf to its pullback. -/
theorem qcColourMap_obj_objColour {X Y : Prestack k} (f : X ⟶ Y)
    (v : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    (colourMap (C := qcMonoidal hq Y) (D := qcMonoidal hq X)
        (isSymmetricMonoidalFunctor_qcPullback hq f)).obj (objColour (C := qcMonoidal hq Y) v) =
      objColour (C := qcMonoidal hq X)
        ((fibreMap (qcPullback f) (qcPullback_proj f) (NFin.pt.{u + 1} 1)).app _ v) :=
  Subtype.ext rfl

/-- An adjunction of pullback gives one of the monoidal homotopy categories of sheaves. -/
theorem exists_adjunction_qcColourMap {X Y : Prestack k} (f : X ⟶ Y)
    {G : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) G) :
    ∃ r, Nonempty (colourMap (C := qcMonoidal hq Y) (D := qcMonoidal hq X)
        (isSymmetricMonoidalFunctor_qcPullback hq f) ⊣ r) ∧
      Nonempty (underlyingToColours (qcMonoidal hq X) ⋙ r ≅
        (hoFunctor.map G.hom).toFunctor ⋙ underlyingToColours (qcMonoidal hq Y)) :=
  exists_adjunction_homotopyColours (C := qcMonoidal hq Y) (D := qcMonoidal hq X)
    (F := qcPullback f) (isSymMonFunctor_qcPullback hq f) adj

variable {X Y Z : Prestack k} (f : X ⟶ Y) (π : Z ⟶ Y)
  {G : underlyingQCat (qcMonoidal hq (fibreProduct π f)) ⟶ underlyingQCat (qcMonoidal hq Z)}
  (adj : InfinityCat.Adjunction
    (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst π f))) G)
  (G' : ∀ z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌,
    underlyingQCat (qcMonoidal hq (fibreProduct (pointSlice.toBase Z z.1.1 ≫ π) f)) ⟶
      underlyingQCat (qcMonoidal hq (pointSlice Z z.1.1)))
  (adj' : ∀ (z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌), InfinityCat.Adjunction
    (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
      (fibreProduct.fst (pointSlice.toBase Z z.1.1 ≫ π) f))) (G' z))
  (hbc : ∀ (z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌)
    (s : (underlyingSSet (qcMonoidal hq (fibreProduct π f))) _⦋0⦌),
    IsZeroVertex (underlyingSSet (qcMonoidal hq Z)) (G.hom.app _ s) →
      IsZeroVertex (underlyingSSet (qcMonoidal hq (pointSlice Z z.1.1))) ((G' z).hom.app _
        ((InfinityCat.underlyingMap (qcPullback (fibreProduct.mapLeft (g := f)
          (pointSlice.toBase Z z.1.1)
          (rfl : pointSlice.toBase Z z.1.1 ≫ π = pointSlice.toBase Z z.1.1 ≫ π)))
            (qcPullback_proj _)).app _ s)))
  (Gv : ∀ z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌,
    underlyingQCat (qcMonoidal hq (fibreProduct (pointSlice.toBase Z z.1.1 ≫ π) f)) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement f)))
  (adjv : ∀ (z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌), InfinityCat.Adjunction
    (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
      (fibreProduct.toPathReplacement (pointSlice.toBase Z z.1.1 ≫ π) f))) (Gv z))
  (hGv : ∀ (z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌), IsConservative (Gv z).hom)

include adj adj' hbc adjv hGv in
/-- **Tensor products of pullbacks of dualisable generators detect zero sheaves** on a fibre
product, by its slices. -/
theorem isZero_of_exterior_products_slices {ι κ : Type u}
    (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq Z)))
    (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X)))
    (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hmdet : ∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W)
    (hndet : ∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W)
    (W : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (fibreProduct π f))))
    (hW : ∀ i j, Subsingleton
      ((homotopyColours (C := qcMonoidal hq Z) (D := qcMonoidal hq (fibreProduct π f))
          (F := qcPullback (fibreProduct.fst π f)) (isSymMonFunctor_qcPullback hq _)).obj (m i) ⊗
        (homotopyColours (C := qcMonoidal hq X) (D := qcMonoidal hq (fibreProduct π f))
          (F := qcPullback (fibreProduct.snd π f)) (isSymMonFunctor_qcPullback hq _)).obj (n j) ⟶
        W)) : Limits.IsZero W := by
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have hQ : ∀ V : Prestack k, Quasicategory (underlyingSSet (qcMonoidal hq V)) :=
    fun V => (qc_stable_cocomplete hq V).1.quasicategory
  have h₀ : ∀ V : Prestack k, ∃ z, IsZeroVertex (underlyingSSet (qcMonoidal hq V)) z :=
    fun V => (qc_stable_cocomplete hq V).1.exists_zero
  let hs := fun {A B : Prestack k} (q : A ⟶ B) => isSymmetricMonoidalFunctor_qcPullback hq q
  let t := fun z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌ => pointSlice.toBase Z z.1.1
  let j' := fun z => fibreProduct.mapLeft (g := f) (t z) (rfl : t z ≫ π = t z ≫ π)
  let Q := colourMap (C := qcMonoidal hq X) (D := qcMonoidal hq (fibreProduct π f))
    (hs (fibreProduct.snd π f))
  let g := fun z => colourMap (C := qcMonoidal hq (fibreProduct π f))
    (D := qcMonoidal hq (fibreProduct (t z ≫ π) f)) (hs (j' z))
  let S := colourMap (C := qcMonoidal hq X) (D := qcMonoidal hq (pathReplacement f))
    (hs (fibreProduct.snd (𝟙 Y) f))
  have : S.IsEquivalence :=
    isEquivalence_colourMap _ (isEquivalence_underlyingMap_qcPullback_snd f)
  let V := fun z => colourMap (C := qcMonoidal hq (pathReplacement f))
    (D := qcMonoidal hq (fibreProduct (t z ≫ π) f)) (hs (fibreProduct.toPathReplacement (t z ≫ π) f))
  have := fun z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌ =>
    (isLeftAdjoint_colourFunctor (hs (fibreProduct.toPathReplacement (t z ≫ π) f)) (adjv z) :
      (V z).IsLeftAdjoint)
  let adjV := fun z => Adjunction.ofIsLeftAdjoint (V z)
  let e : ∀ z, Q ⋙ g z ≅ S ⋙ V z := fun z =>
    colourMapComp (hs (fibreProduct.snd π f)) (hs (j' z)) (hs (j' z ≫ fibreProduct.snd π f))
      (qcPullback_comp _ _).symm ≪≫
    (colourMapComp (hs (fibreProduct.snd (𝟙 Y) f)) (hs (fibreProduct.toPathReplacement (t z ≫ π) f))
      (hs (j' z ≫ fibreProduct.snd π f))
      ((qcPullback_comp _ _).symm.trans (congrArg qcPullback
        ((fibreProduct.toPathReplacement_snd _ f).trans
          (fibreProduct.mapLeft_snd (t z) rfl).symm)))).symm
  obtain ⟨r, ⟨a⟩, ⟨er⟩⟩ := exists_adjunction_qcColourMap hq (fibreProduct.fst π f) adj
  choose r' ha' he' using fun z =>
    exists_adjunction_qcColourMap hq (fibreProduct.fst (t z ≫ π) f) (adj' z)
  refine isZero_of_tensor_map_detection Q a g (fun z => (ha' z).some)
    (fun z => (S.asEquivalence.toAdjunction.comp (adjV z)).ofNatIsoLeft (e z).symm)
    (fun z c hc => ?_) (fun z c hc => ?_) (fun c hc => ?_) m n hn hmdet hndet W hW
  · -- pushforward commutes with restriction to the slice
    exact isZero_obj_colourMap_of_zero_baseChange (hs (j' z)) (h₀ Z) (hbc z) er (he' z).some c hc
  · -- pushforward to the path replacement is conservative
    exact isZero_of_isZero_rightAdjoint_of_isConservative
      (hs (fibreProduct.toPathReplacement (t z ≫ π) f)) (adjv z) (hGv z) (h₀ _) (adjV z) c
      (Limits.IsZero.of_full_of_faithful_of_isZero S.inv _ hc)
  · -- sheaves on the fibre product are detected over the slices
    obtain ⟨v, hv⟩ := exists_fibreObj_eq (qcMonoidal hq (fibreProduct π f)) c.1 c.2
    obtain rfl : c = objColour v := Subtype.ext hv.symm
    refine isZero_objColour (isZeroVertex_of_forall_qcPullback hq j'
      (exists_simplicialPoint_mapLeft π f) fun z => ?_)
    exact isZeroVertex_of_isZero_objColour (C := qcMonoidal hq _) (h₀ _)
      ((congrArg Limits.IsZero (qcColourMap_obj_objColour hq (j' z) v)).mp (hc z))

end DerivedGeometry.Prestack
