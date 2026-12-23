import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors

/-!
# Maps of prestacks that keep the points over ordinary algebras

A map from a prestack in groupoids on ordinary algebras to a prestack on animated algebras keeps the
points over ordinary algebras when it is an equivalence onto the points of its target over them.
This is kept by equivalences and by products.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.KeepsPoints β`

## Main results

* `DerivedGeometry.ClassicalPrestack.KeepsPoints.isWeakEquivalence`: the maps of fibres.
* `DerivedGeometry.ClassicalPrestack.KeepsPoints.toPrestackMap_comp`: equivalent prestacks.
* `DerivedGeometry.ClassicalPrestack.KeepsPoints.prodLift`: products.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat LanglandsTheory.BunPicard
open SatakeTheory.DerivedFoundations

noncomputable section

namespace CategoryTheory.IsPullback

variable {C : Type u} [Category.{v} C] {N A Z Z' P P' T U : C} {a : N ⟶ A} {z : Z ⟶ A}
  {z' : Z' ⟶ A} {i : P ⟶ Z} {p : P ⟶ N} {i' : P' ⟶ Z'} {p' : P' ⟶ N} {f : T ⟶ Z} {s : T ⟶ Z'}
  {j : U ⟶ T} {q : U ⟶ N}

/-- The inverse image of a product over the base is the product of the inverse images. -/
theorem of_product (h : IsPullback i p z a) (h' : IsPullback i' p' z' a)
    (hT : IsPullback f s z z') (hU : IsPullback j q (s ≫ z') a) :
    IsPullback (h.lift (j ≫ f) q (by rw [Category.assoc, hT.w, hU.w]))
      (h'.lift (j ≫ s) q (by rw [Category.assoc, hU.w])) p p' := by
  have h₁ : IsPullback (h'.lift (j ≫ s) q (by rw [Category.assoc, hU.w])) j i' s :=
    IsPullback.of_right (h₁₂ := p') (h₂₂ := z') (v₁₃ := a)
      (by rw [h'.lift_snd]; exact hU.flip) (h'.lift_fst _ _ _) h'.flip
  refine IsPullback.of_right (h₁₂ := i) (h₂₂ := a) (v₁₃ := z) ?_
    ((h.lift_snd _ _ _).trans (h'.lift_snd _ _ _).symm) h
  rw [h.lift_fst, ← h'.w]
  exact h₁.flip.paste_horiz hT

end CategoryTheory.IsPullback

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k} {Z Z' : Prestack k}

/-- A map from a prestack in groupoids on ordinary algebras *keeps the points over ordinary
algebras* when it is an equivalence onto the points of the target over them. -/
def KeepsPoints (β : X.toPrestack ⟶ Z) : Prop :=
  InfinityCat.IsEquivalence (toClassicalPoints (X.toPrestackUnit ≫ β.hom))

/-- Maps to the points over ordinary algebras are equal when they are equal as maps to the
points and over ordinary algebras. -/
theorem classicalPoints_hom_ext {T : SSet.{u + 1}} {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {f g : T ⟶ (classicalPoints W).left}
    (h : f ≫ (classicalPointsInclusion W).left = g ≫ (classicalPointsInclusion W).left)
    (h' : f ≫ classicalPointsProjection W = g ≫ classicalPointsProjection W) : f = g :=
  isPullback_classicalPoints.hom_ext h h'

/-- The points over ordinary algebras under the map of a morphism of prestacks. -/
theorem toClassicalPoints_toPrestackMap_comp (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (β : Y.toPrestack ⟶ Z) : toClassicalPoints (X.toPrestackUnit ≫ (toPrestackMap F ≫ β).hom) =
      pointsMap F ≫ toClassicalPoints (Y.toPrestackUnit ≫ β.hom) := by
  refine classicalPoints_hom_ext ?_ (congrArg nerveMap F.w).symm
  refine Eq.trans (b := (X.toPrestackUnit ≫ (toPrestackMap F).hom ≫ β.hom).left) rfl ?_
  rw [← Category.assoc, toPrestackUnit_naturality, Category.assoc]
  rfl

namespace KeepsPoints

variable {β : Y.toPrestack ⟶ Z}

/-- **A map that keeps points** over ordinary algebras is a weak equivalence on their fibres. -/
theorem isWeakEquivalence (h : KeepsPoints β) (R : CommAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence (pullback.map Y.pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) Z.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
      (Y.toPrestackUnit ≫ β.hom).left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k)
      (Over.w (Y.toPrestackUnit ≫ β.hom)).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  have hp := Y.leftFibrations_pointsProjection
  have hq : leftFibrations (classicalPointsProjection Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) isPullback_classicalPoints
      Z.property
  have := hp.innerFibration
  have := hq.innerFibration
  have he : IsEquivalenceOver Y.pointsProjection (classicalPointsProjection Z.obj)
      (toClassicalPoints (Y.toPrestackUnit ≫ β.hom)) :=
    InfinityCat.IsEquivalence.isEquivalenceOver h hp.isCoCartesianFibration
      hq.isCoCartesianFibration rfl
  let c : (Δ[0] : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) := SSet.const (nerveEquiv.symm R)
  let v := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)
  have sq := isPullback_classicalPoints (Y := Z.obj)
  let l := sq.lift (pullback.fst Z.obj.hom (SSet.const (X := Δ[0]) v)) (pullback.snd _ _ ≫ c)
    (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) (SSet.const_comp _ _).symm).trans
      (Category.assoc _ _ _).symm))
  have hY : IsPullback l (pullback.snd _ _) (classicalPointsProjection Z.obj) c := by
    refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
    exact (congrArg₂ (fun a b => IsPullback a (pullback.snd Z.obj.hom (SSet.const (X := Δ[0]) v))
      Z.obj.hom b) (sq.lift_fst _ _ _) (SSet.const_comp _ _)).mpr (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  refine InfinityCat.IsEquivalence.isWeakEquivalence (he.isEquivalence_baseChange
    (IsPullback.of_hasPullback _ c) hY (classicalPoints_hom_ext ?_ ?_)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) ((pullback.lift_snd _ _ _).trans
        (Category.comp_id _))).trans pullback.condition.symm)))

/-- **Equivalent prestacks**: a map that keeps points keeps them after an equivalence. -/
theorem toPrestackMap_comp (h : KeepsPoints β) (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    [F.toFunctor.Full] [F.toFunctor.Faithful] (hF : ReachesPoints F) :
    KeepsPoints (toPrestackMap F ≫ β) := by
  have : F.toFunctor.IsEquivalence :=
    { essSurj := ⟨fun y => by
        obtain ⟨x, φ, hφ⟩ := hF y
        exact ⟨x, ⟨@asIso _ _ _ _ φ (isIso_of_isHomLift_id Y φ (R := Y.p.obj y))⟩⟩⟩ }
  rw [KeepsPoints, toClassicalPoints_toPrestackMap_comp]
  exact (isEquivalence_nerveMap_of_isEquivalence F.toFunctor).comp h

/-- **Products**: a pair of maps that keep points keeps points. -/
theorem prodLift {α : X.toPrestack ⟶ Z'} (hα : KeepsPoints α) (h : KeepsPoints β) :
    KeepsPoints (Prestack.prod.lift (toPrestackMap (fiberProductFst X.toFinal Y.toFinal) ≫ α)
      (toPrestackMap (fiberProductSnd X.toFinal Y.toFinal) ≫ β)) := by
  let e := toClassicalPoints (X.toPrestackUnit ≫ α.hom)
  let e' := toClassicalPoints (Y.toPrestackUnit ≫ β.hom)
  have hP (P : ClassicalPrestack k) := P.leftFibrations_pointsProjection
  have hW (W : Prestack k) : leftFibrations (classicalPointsProjection W.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) isPullback_classicalPoints
      W.property
  have he : IsEquivalenceOver X.pointsProjection (classicalPointsProjection Z'.obj) e :=
    InfinityCat.IsEquivalence.isEquivalenceOver hα (hP X).isCoCartesianFibration
      (hW Z').isCoCartesianFibration rfl
  have he' : IsEquivalenceOver Y.pointsProjection (classicalPointsProjection Z.obj) e' :=
    InfinityCat.IsEquivalence.isEquivalenceOver h (hP Y).isCoCartesianFibration
      (hW Z).isCoCartesianFibration rfl
  have hU := IsPullback.of_product (isPullback_classicalPoints (Y := Z'.obj))
    (isPullback_classicalPoints (Y := Z.obj)) (IsPullback.of_hasPullback Z'.proj Z.proj)
    (isPullback_classicalPoints (Y := (Prestack.prod Z' Z).obj))
  have hX := LanglandsTheory.isPullback_pointsMap_prod X Y
  have hT := IsPullback.of_hasPullback (classicalPointsProjection Z'.obj) Y.pointsProjection
  let f := hT.lift (pointsMap (fiberProductFst X.toFinal Y.toFinal) ≫ e)
    (pointsMap (fiberProductSnd X.toFinal Y.toFinal)) ((Category.assoc _ _ _).trans hX.w)
  let g := hU.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e')
    ((hT.w.trans (congrArg (pullback.snd _ _ ≫ ·) (toClassicalPoints_projection _).symm)).trans
      (Category.assoc _ _ _).symm)
  have : Quasicategory Y.points := inferInstanceAs (Quasicategory (nerve Y.obj))
  have hf : InfinityCat.IsEquivalence f :=
    have := (hP X).innerFibration
    have := (hW Z').innerFibration
    he.isEquivalence_baseChange hX hT (hT.lift_fst _ _ _) (hT.lift_snd _ _ _)
  have hg : InfinityCat.IsEquivalence g :=
    have := (hP Y).innerFibration
    have := (hW Z).innerFibration
    have := (hW Z').innerFibration
    have : Quasicategory (classicalPoints Z'.obj).left :=
      quasicategory_of_innerFibration (classicalPointsProjection Z'.obj)
    he'.isEquivalence_baseChange hT.flip hU.flip (hU.lift_snd _ _ _) (hU.lift_fst _ _ _)
  have hfg : toClassicalPoints ((X.prod Y).toPrestackUnit ≫ (Prestack.prod.lift
      (toPrestackMap (fiberProductFst X.toFinal Y.toFinal) ≫ α)
      (toPrestackMap (fiberProductSnd X.toFinal Y.toFinal) ≫ β)).hom) = f ≫ g := by
    refine hU.hom_ext ?_ ?_
    · refine Eq.trans ?_ (((toClassicalPoints_toPrestackMap_comp _ α).trans
        (hT.lift_fst _ _ _).symm).trans ((congrArg (f ≫ ·) (hU.lift_fst _ _ _).symm).trans
          (Category.assoc _ _ _).symm))
      refine classicalPoints_hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (toClassicalPoints _ ≫ ·)
          (isPullback_classicalPoints.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))
        exact (Category.assoc _ _ _).trans (congrArg ((X.prod Y).toPrestackUnit.left ≫ ·)
          (pullback.lift_fst _ _ _))
      · exact (Category.assoc _ _ _).trans (congrArg (toClassicalPoints _ ≫ ·)
          (isPullback_classicalPoints.lift_snd _ _ _))
    · refine Eq.trans ?_ (((toClassicalPoints_toPrestackMap_comp _ β).trans
        ((congrArg (· ≫ e') (hT.lift_snd _ _ _).symm).trans (Category.assoc _ _ _))).trans
          ((congrArg (f ≫ ·) (hU.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm))
      refine classicalPoints_hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (toClassicalPoints _ ≫ ·)
          (isPullback_classicalPoints.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))
        exact (Category.assoc _ _ _).trans (congrArg ((X.prod Y).toPrestackUnit.left ≫ ·)
          (pullback.lift_snd _ _ _))
      · exact (Category.assoc _ _ _).trans (congrArg (toClassicalPoints _ ≫ ·)
          (isPullback_classicalPoints.lift_snd _ _ _))
  rw [KeepsPoints, hfg]
  exact hf.comp hg

end KeepsPoints

end DerivedGeometry.ClassicalPrestack

end
