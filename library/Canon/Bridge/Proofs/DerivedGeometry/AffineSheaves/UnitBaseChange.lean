import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.ProductPoints
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleFinalObjects
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.ExchangeComposite
import Canon.Lemmas.InfinityCat.MarkedDescent.EquivalenceOverDescends
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeConjugate
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange

/-!
# Base change for a product of affine prestacks

Let `p : Spec C ⟶ Spec A` and `q : Spec C ⟶ Spec B` exhibit a product over the point.  Then the
exchange map from pushforward to the point followed by pullback to `Spec B` to pullback along `p`
followed by pushforward along `q` is invertible, for any choice of the right adjoints
(Ben-Zvi, Francis and Nadler, Proposition 3.10, in the affine case).

The proof reads sheaves as sections of single modules over dg points.  These have Cartesian
edges, stable under base change along pushout squares of dg algebras.

## Main results

* `DerivedGeometry.Prestack.isExchangeEquivalence_pullback_of_isProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S C : SSet.{u}}

/-- Reading sections over an equal map is an isomorphism. -/
theorem isIso_restriction_id (q : X ⟶ S) {u u' : C ⟶ S} (h : 𝟙 C ≫ u = u') :
    IsIso (restriction q (𝟙 C) h) := by
  obtain rfl : u = u' := by rwa [Category.id_comp] at h
  rw [restriction_id]
  infer_instance

end InfinityCat.MarkedPair

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Base change for a product of affine prestacks.** -/
theorem isExchangeEquivalence_pullback_of_isProduct
    {A B C : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (p : Spec C ⟶ Spec A) (q : Spec C ⟶ Spec B)
    (h : IsProduct p q) (hP : Quasicategory (QCoh (point k) : SSet.{u + 1}))
    (hA : Quasicategory (QCoh (Spec A) : SSet.{u + 1}))
    (hB : Quasicategory (QCoh (Spec B) : SSet.{u + 1}))
    (hC : Quasicategory (QCoh (Spec C) : SSet.{u + 1}))
    {GA : (⟨_, hA⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hP⟩}
    (adj : InfinityCat.Adjunction (C := ⟨_, hP⟩) (D := ⟨_, hA⟩)
      (ObjectProperty.homMk (underlyingPullback (toPoint (Spec A)))) GA)
    {Gq : (⟨_, hC⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hB⟩}
    (adj' : InfinityCat.Adjunction (C := ⟨_, hB⟩) (D := ⟨_, hC⟩)
      (ObjectProperty.homMk (underlyingPullback q)) Gq) :
    IsExchangeEquivalence adj adj'
      (ObjectProperty.homMk (underlyingPullback (toPoint (Spec B))))
      (ObjectProperty.homMk (underlyingPullback p))
      (fst _ Δ[1] ≫ underlyingPullback (toPoint (Spec B)) ≫ underlyingPullback q) := by
  have := quasicategory_dgAlgebra k
  have hT := isEquivalence_toAnimated k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  let v := dgPoints.algebra (point k)
  let zA := dgPointsMap (toPoint (Spec A))
  let zB := dgPointsMap (toPoint (Spec B))
  let fA := Limits.pullback.fst (dgPoints.algebra (Spec A)) (dgPoints.algebra (Spec B))
  let fB := Limits.pullback.snd (dgPoints.algebra (Spec A)) (dgPoints.algebra (Spec B))
  have hvA : zA ≫ v = dgPoints.algebra (Spec A) := dgPointsMap_algebra _
  have hvB : zB ≫ v = dgPoints.algebra (Spec B) := dgPointsMap_algebra _
  have hv := leftFibrations_dgPointsAlgebra (point k)
  have := hv.innerFibration
  have : Quasicategory (dgPoints (point k) : SSet.{u + 1}) :=
    SSet.quasicategory_of_innerFibration v
  have hlB := leftFibrations_dgPointsAlgebra (Spec B)
  have := hlB.innerFibration
  have : Quasicategory (dgPoints (Spec B) : SSet.{u + 1}) :=
    SSet.quasicategory_of_innerFibration (dgPoints.algebra (Spec B))
  have hZ := isPullback_dgPointsMap_toPoint (Spec A) (Spec B)
  obtain ⟨G₀, adj₀, G₁, adj₁, hex⟩ := LocalComma.exists_isExchangeEquivalence_restriction
    (v := v) hq hv (leftFibrations_dgPointsMap_toPoint (Spec A))
    (leftFibrations_dgPointsMap_toPoint (Spec B)) hZ exists_cartesianEdge_moduleOneProj
    (isCartesianEdge_end_of_isPushoutSquare hM)
    (exists_isStronglyInitial_triples_toPoint hT A)
  -- the equivalence of the dg points of the product with the fibre product
  let e := Limits.pullback.lift (dgPointsMap p) (dgPointsMap q)
    ((dgPointsMap_algebra p).trans (dgPointsMap_algebra q).symm)
  have heA : e ≫ fA = dgPointsMap p := pullback.lift_fst _ _ _
  have heB : e ≫ fB = dgPointsMap q := pullback.lift_snd _ _ _
  have he : e ≫ fB ≫ zB ≫ v = dgPoints.algebra (Spec C) := by
    rw [hvB, reassoc_of% heB, dgPointsMap_algebra]
  have hlZ : SSet.leftFibrations (fB ≫ zB ≫ v) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hZ
        (leftFibrations_dgPointsMap_toPoint (Spec A)))
      ((congrArg (fun t => SSet.leftFibrations t) hvB).mpr hlB)
  have hE : InfinityCat.IsEquivalence (restriction (moduleOneProj k) e he) :=
    (descends_iff_isEquivalence he).1 (descends_of_isEquivalenceOver hq.1
      ((isEquivalence_dgPoints_lift_of_isProduct hT h).isEquivalenceOver
        (isCoCartesianFibration_of_leftFibrations (leftFibrations_dgPointsAlgebra (Spec C)))
        (isCoCartesianFibration_of_leftFibrations hlZ) he))
  -- the dictionary with sheaves
  have hCq : Quasicategory (sectionsOver (moduleOneProj k) (dgPoints.algebra (Spec C))) :=
    quasicategory_sectionsOver hq.1 _
  let φP := (sectionsIso hM (point k)).hom
  let φA := restriction (moduleOneProj k) (u := dgPoints.algebra (Spec A)) (v := zA ≫ v) (𝟙 _)
    ((Category.id_comp _).trans hvA) ≫ (sectionsIso hM (Spec A)).hom
  let φB := restriction (moduleOneProj k) (u := dgPoints.algebra (Spec B)) (v := zB ≫ v) (𝟙 _)
    ((Category.id_comp _).trans hvB) ≫ (sectionsIso hM (Spec B)).hom
  let φC := (sectionsIso hM (Spec C)).hom
  have := isIso_restriction_id (moduleOneProj k) ((Category.id_comp (zA ≫ v)).trans hvA)
  have := isIso_restriction_id (moduleOneProj k) ((Category.id_comp (zB ≫ v)).trans hvB)
  have : IsIso φA := IsIso.comp_isIso
  have : IsIso φB := IsIso.comp_isIso
  let E : LocalComma.sectionsQCat hq (fB ≫ zB ≫ v) ⟶
      LocalComma.sectionsQCat hq (dgPoints.algebra (Spec C)) :=
    ObjectProperty.homMk (restriction (moduleOneProj k) e he)
  let F₁ : LocalComma.sectionsQCat hq (zB ≫ v) ⟶ LocalComma.sectionsQCat hq (fB ≫ zB ≫ v) :=
    ObjectProperty.homMk (restriction (moduleOneProj k) fB rfl)
  have hqv : dgPointsMap q ≫ zB ≫ v = dgPoints.algebra (Spec C) := by
    rw [hvB, dgPointsMap_algebra]
  have hF' : (F₁ ≫ E).hom ≫ φC = φB ≫ underlyingPullback q := by
    change (restriction _ fB rfl ≫ restriction _ e he) ≫ (sectionsIso hM (Spec C)).hom =
      (restriction (moduleOneProj k) (v := zB ≫ v) (𝟙 _) ((Category.id_comp _).trans hvB) ≫
        (sectionsIso hM (Spec B)).hom) ≫ underlyingPullback q
    rw [Category.assoc _ (sectionsIso hM (Spec B)).hom, sectionsIso_hom_comp_underlyingPullback,
      ← Category.assoc (restriction _ (𝟙 _) _),
      restriction_comp_eq _ he hqv heB,
      restriction_comp_eq _ (dgPointsMap_algebra q) hqv (Category.comp_id (dgPointsMap q))]
  obtain ⟨G₂, ⟨adj₂⟩⟩ := exists_adjunction_of_overObjects (F₁ ≫ E) fun d => by
    have hd : (inv φC).app _ (φC.app _ d) = d := by
      rw [← NatTrans.comp_app_apply, IsIso.hom_inv_id]
      rfl
    exact ⟨_, (adj'.isStronglyFinal_counitObject (φC.app _ d)).app_of_trivialFibration
      (overObjects.trivialFibrations_mapSquare (a := inv φB) (b := inv φC)
        (h := (IsIso.eq_inv_comp φB).2 ((Category.assoc _ _ _).symm.trans
          ((IsIso.comp_inv_eq φC).2 hF'.symm)))
        (hd := hd)
        (trivialFibrations_of_isIso _) (trivialFibrations_of_isIso _))⟩
  have hw : (restriction (moduleOneProj k) zA rfl) ≫ restriction (moduleOneProj k) fA
        (by rw [← Category.assoc, hZ.w, Category.assoc] : fA ≫ zA ≫ v = fB ≫ zB ≫ v) =
      restriction (moduleOneProj k) zB rfl ≫ restriction (moduleOneProj k) fB rfl :=
    (restriction_comp _ _).trans ((restriction_congr _ _ hZ.w).trans (restriction_comp _ _).symm)
  have hex' := adj₀.isExchangeEquivalence_comp_isEquivalence adj₁ adj₂
    (ObjectProperty.homMk (restriction (moduleOneProj k) zB rfl) :
      LocalComma.sectionsQCat hq v ⟶ LocalComma.sectionsQCat hq (zB ≫ v))
    (ObjectProperty.homMk (restriction (moduleOneProj k) fA
        (by rw [← Category.assoc, hZ.w, Category.assoc] : fA ≫ zA ≫ v = fB ≫ zB ≫ v)) :
      LocalComma.sectionsQCat hq (zA ≫ v) ⟶ LocalComma.sectionsQCat hq (fB ≫ zB ≫ v))
    hE hw hex
  refine InfinityCat.Adjunction.isExchangeEquivalence_of_isIso_square adj₀ adj₂ _ _ ?_ adj adj'
    _ _ ?_ φP φA φB φC ?_ hF' ?_ ?_ hex'
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.hom) hw)).trans
      (Category.assoc _ _ _)
  · change underlyingPullback _ ≫ underlyingPullback p =
      underlyingPullback _ ≫ underlyingPullback q
    rw [← underlyingPullback_comp, ← underlyingPullback_comp]
    refine congrArg underlyingPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))
    exact (Hom.points_proj p).trans (Hom.points_proj q).symm
  · change restriction _ zA rfl ≫ restriction (moduleOneProj k) (v := zA ≫ v) (𝟙 _)
        ((Category.id_comp _).trans hvA) ≫ (sectionsIso hM (Spec A)).hom =
      (sectionsIso hM (point k)).hom ≫ underlyingPullback (toPoint (Spec A))
    rw [sectionsIso_hom_comp_underlyingPullback, ← Category.assoc,
      restriction_comp_eq _ ((Category.id_comp _).trans hvA) hvA (Category.id_comp zA)]
  · change restriction _ zB rfl ≫ restriction (moduleOneProj k) (v := zB ≫ v) (𝟙 _)
        ((Category.id_comp _).trans hvB) ≫ (sectionsIso hM (Spec B)).hom =
      (sectionsIso hM (point k)).hom ≫ underlyingPullback (toPoint (Spec B))
    rw [sectionsIso_hom_comp_underlyingPullback, ← Category.assoc,
      restriction_comp_eq _ ((Category.id_comp _).trans hvB) hvB (Category.id_comp zB)]
  · change (restriction _ fA (by rw [← Category.assoc, hZ.w, Category.assoc] :
        fA ≫ zA ≫ v = fB ≫ zB ≫ v) ≫ restriction _ e he) ≫ (sectionsIso hM (Spec C)).hom =
      (restriction (moduleOneProj k) (v := zA ≫ v) (𝟙 _) ((Category.id_comp _).trans hvA) ≫
        (sectionsIso hM (Spec A)).hom) ≫ underlyingPullback p
    rw [Category.assoc _ (sectionsIso hM (Spec A)).hom, sectionsIso_hom_comp_underlyingPullback,
      ← Category.assoc (restriction _ (𝟙 _) _),
      restriction_comp_eq _ he (r'' := dgPointsMap p)
        (by rw [hvA, dgPointsMap_algebra]) heA,
      restriction_comp_eq _ (dgPointsMap_algebra p) (r'' := dgPointsMap p)
        (by rw [hvA, dgPointsMap_algebra]) (Category.comp_id (dgPointsMap p))]

end DerivedGeometry.Prestack
