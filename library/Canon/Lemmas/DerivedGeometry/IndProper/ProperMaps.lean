import Canon.DerivedGeometry.IndProperMap
import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineScheme
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.FibreProduct
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.UnderlyingMaps

/-!
# Proper maps are ind-proper

The points of a derived scheme over ordinary algebras are those of its underlying scheme, so over
reduced finitely generated algebras the base change of a proper map to an affine scheme `S` is the
scheme fibre product, which is proper over `S`.  For the identity of any prestack it is `S` itself.

## Main results

* `DerivedGeometry.isIndProperOnReduced_of_schemes`: maps whose base changes are proper schemes.
* `DerivedGeometry.isIndProperOnReduced_of_isProperMap`: proper maps.
* `DerivedGeometry.isIndProperOnReduced_id`: identities.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [CommRing k]

section Restricted

variable {X Y : Prestack k} (φ : X ⟶ Y) {N : SSet.{u + 1}} (g : N ⟶ animatedAlgebras k)

/-- The map on restricted points keeps the algebras. -/
theorem restrictedPointsMap_base :
    restrictedPointsMap φ g ≫ restrictedPoints.base Y g = restrictedPoints.base X g := by
  have h : restrictedPointsMap φ g ≫ (restrictedPoints Y g).ι = _ := Subcomplex.lift_ι _ _
  rw [restrictedPoints.base, reassoc_of% h, whiskerRight_snd]

/-- The restricted points over a quasicategory form a quasicategory. -/
theorem quasicategory_restrictedPoints [Quasicategory N] :
    Quasicategory (restrictedPoints X g : SSet.{u + 1}) :=
  have hl : SSet.leftFibrations (restrictedPoints.base X g) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (isPullback_fibreProduct _ _) X.property
  have := hl.innerFibration
  quasicategory_of_innerFibration (restrictedPoints.base X g)

/-- The map on restricted points is the restriction of the map on points. -/
theorem isPullback_restrictedPointsMap :
    IsPullback (restrictedPoints.point X g) (restrictedPointsMap φ g) (Hom.points φ)
      (restrictedPoints.point Y g) := by
  have h : restrictedPointsMap φ g ≫ (restrictedPoints Y g).ι = _ := Subcomplex.lift_ι _ _
  have h' : IsPullback (restrictedPoints.point X g)
      (restrictedPointsMap φ g ≫ restrictedPoints.base Y g) (Hom.points φ ≫ Y.proj) g := by
    rw [restrictedPointsMap_base, Hom.points_proj]
    exact isPullback_fibreProduct X.proj g
  refine IsPullback.of_bot h' ?_ (isPullback_fibreProduct Y.proj g)
  change _ = _ ≫ (restrictedPoints Y g).ι ≫ fst _ _
  rw [restrictedPoints.point, reassoc_of% h, whiskerRight_fst, Category.assoc]

end Restricted

/-- The points over a full subcategory of a scheme, seen as the colimit of a diagram with one
object. -/
def restrictedSchemePointsIso (P : ObjectProperty (CommAlgCat.{u} k))
    (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    (nerve (P.ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj W).Elements : SSet.{u + 1}) ≅
      nerve (P.ι ⋙ colimit ((Functor.const (Discrete PUnit.{u + 1})).obj W ⋙
        Scheme.schemePoints (CommRingCat.of k))).Elements where
  hom := nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι (schemePointsColimitIso W).hom))
  inv := nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι (schemePointsColimitIso W).inv))
  hom_inv_id := by
    change nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι
      ((schemePointsColimitIso W).hom ≫ (schemePointsColimitIso W).inv))) = _
    rw [Iso.hom_inv_id]
    rfl
  inv_hom_id := by
    change nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι
      ((schemePointsColimitIso W).inv ≫ (schemePointsColimitIso W).hom))) = _
    rw [Iso.inv_hom_id]
    rfl

variable {Y Z : Prestack k} {f : Y ⟶ Z}

/-- A map is ind-proper on reduced algebras if over these its base changes to affine schemes `S` are
schemes proper over `S`. -/
theorem isIndProperOnReduced_of_schemes
    (H : ∀ (R : (reducedFiniteType k).FullSubcategory)
      (s : Prestack.Spec ((reducedFiniteTypeAlgebras k).app _ (ComposableArrows.mk₀ R)) ⟶ Z),
      let h := Scheme.schemePoints (CommRingCat.of k)
      let S := (algSpec (CommRingCat.of k)).obj (op R.obj)
      ∃ (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (q : W ⟶ S), IsProper q.left ∧
        ∃ (e₀ : (restrictedPoints (Prestack.Spec ((reducedFiniteTypeAlgebras k).app _
              (ComposableArrows.mk₀ R))) (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶
            nerve ((reducedFiniteType k).ι ⋙ h.obj S).Elements)
          (e : (restrictedPoints (Prestack.fibreProduct f s) (reducedFiniteTypeAlgebras k) :
              SSet.{u + 1}) ⟶ nerve ((reducedFiniteType k).ι ⋙ h.obj W).Elements),
          InfinityCat.IsEquivalenceOver (restrictedPoints.base _ _) (elementsProjection (h.obj S))
            e₀ ∧
          e₀.app _ (identityRestrictedPoint R) = ComposableArrows.mk₀
            (Functor.elementsMk ((reducedFiniteType k).ι ⋙ h.obj S) R (𝟙 S)) ∧
          InfinityCat.IsEquivalence e ∧
          e ≫ elementsProjection (h.obj W) = restrictedPoints.base _ _ ∧
          e ≫ nerveMap (CategoryOfElements.map
            (Functor.whiskerLeft (reducedFiniteType k).ι (h.map q))) =
              restrictedPointsMap (fibreProduct.snd f s) _ ≫ e₀) :
    IsIndProperOnReduced f := by
  intro R s
  obtain ⟨W, q, hq, e₀, e, he₀, hev, he, he', hb⟩ := H R s
  let h := Scheme.schemePoints (CommRingCat.of k)
  let D := (Functor.const (Discrete PUnit.{u + 1})).obj W
  let q' : D ⟶ (Functor.const _).obj _ := (Functor.const (Discrete PUnit.{u + 1})).map q
  let i := restrictedSchemePointsIso (reducedFiniteType k) W
  have hl : SSet.leftFibrations (restrictedPoints.base (Prestack.fibreProduct f s)
      (reducedFiniteTypeAlgebras k)) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (isPullback_fibreProduct _ _) (Prestack.fibreProduct f s).property
  have : IsIso i.hom := Iso.isIso_hom _
  refine ⟨Discrete PUnit.{u + 1}, inferInstance, inferInstance, D, q', fun {a b} t => ?_,
    fun _ => hq, e₀, e ≫ i.hom, he₀, hev,
    (he.comp (InfinityCat.isEquivalence_of_isIso i.hom)).isEquivalenceOver
      (leftFibrations.isCoCartesianFibration hl)
      (leftFibrations.isCoCartesianFibration (leftFibrations_nerveMap_π_small _))
      ((Category.assoc _ _ _).trans he'), ?_⟩
  · dsimp [D]
    infer_instance
  · have hd : (schemePointsColimitIso W).hom ≫ colimit.desc (D ⋙ h) (h.mapCocone (Cocone.mk _ q')) =
        h.map q := colimit.ι_desc _ _
    rw [← hb, Category.assoc, ← hd]
    rfl

/-- The points of a prestack over a full subcategory of algebras are those of the underlying scheme.
-/
theorem exists_isEquivalenceOver_underlyingScheme (P : ObjectProperty (CommAlgCat.{u} k))
    {X : Prestack k} {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀} (he : IsUnderlyingScheme X.obj X₀ e)
    {t : (restrictedPoints X (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
      (classicalPoints X.obj).left}
    (ht : IsPullback t (restrictedPoints.base X _) (classicalPointsAlgebra X.obj) (nerveMap P.ι)) :
    ∃ e' : (restrictedPoints X (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) :
          SSet.{u + 1}) ⟶
        (nerve (P.ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements : SSet.{u + 1}),
      e' ≫ nerveMap (InfinityCat.elementsBaseMap P.ι
          ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)) = t ≫ e ∧
        InfinityCat.IsEquivalenceOver (restrictedPoints.base X _)
          (nerveMap (CategoryOfElements.π
            (P.ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X₀))) e' ∧
        InfinityCat.IsEquivalence e' := by
  have hp := leftFibrations.isCoCartesianFibration
    (ClosedSupport.leftFibrations_classicalPointsAlgebra X)
  have hq := leftFibrations.isCoCartesianFibration
    (leftFibrations_nerveMap_π_small ((Scheme.schemePoints (CommRingCat.of k)).obj X₀))
  obtain ⟨e', h₁, h₂⟩ := (he.2.isEquivalenceOver hp hq he.1).exists_baseChange hp hq ht
    (InfinityCat.isPullback_nerve_elementsBaseMap P.ι _).flip
  have := quasicategory_restrictedPoints (X := X)
    (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)
  exact ⟨e', h₁, h₂, h₂.isEquivalence⟩

/-- The spectrum of an ordinary algebra underlies its affine prestack, the identity point being the
identity. -/
theorem exists_isUnderlyingScheme_ofAlgebra {R : CommAlgCat.{u} k}
    {x : (classicalPoints (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R))).obj).left _⦋0⦌}
    (hx : (classicalPointsInclusion _).left.app _ x = Prestack.Spec.identityPoint _)
    (hR : (classicalPointsAlgebra _).app _ x = ComposableArrows.mk₀ R) :
    ∃ e, IsUnderlyingScheme (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ R))).obj ((algSpec (CommRingCat.of k)).obj (op R)) e ∧
      e.app _ x = spectrumIdentity R := by
  have hv : InfinityCat.IsStronglyInitial x := isStronglyInitial_specPoint x hx
  have hq := leftFibrations_nerveMap_π_small ((Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)))
  obtain ⟨e, he, hev⟩ := hq.exists_map_of_isStronglyInitial (classicalPointsAlgebra _) hv
    (spectrumIdentity R) ((ComposableArrows.ext₀ rfl : (schemePointsProjection _).app (op ⦋0⦌)
      (spectrumIdentity R) = ComposableArrows.mk₀ R).trans hR.symm)
  exact ⟨e, ⟨he, SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    (ClosedSupport.leftFibrations_classicalPointsAlgebra _) hq e he hv
      ((congrArg InfinityCat.IsStronglyInitial hev).mpr (isStronglyInitial_spectrumIdentity R))⟩,
    hev⟩

/-- **Proper maps are ind-proper on reduced algebras.** -/
theorem isIndProperOnReduced_of_isProperMap (hf : IsProperMap f.hom) : IsIndProperOnReduced f := by
  refine isIndProperOnReduced_of_schemes fun R s => ?_
  obtain ⟨Y₀, Z₀, eY, eZ, f₀, hY, hZ, hf₀, hp⟩ := hf
  let P := reducedFiniteType k
  have T (X : Prestack k) : ∃ t : (restrictedPoints X (reducedFiniteTypeAlgebras k) :
      SSet.{u + 1}) ⟶ (classicalPoints X.obj).left,
      t ≫ (classicalPointsInclusion X.obj).left = restrictedPoints.point X _ ∧
        IsPullback t (restrictedPoints.base X _) (classicalPointsAlgebra X.obj) (nerveMap P.ι) :=
    exists_isPullback_restrictedPoints X (nerveMap P.ι) (animatedAlgebras.ofAlgebraFunctor k)
  choose t ht hT using T
  let U := Prestack.Spec ((reducedFiniteTypeAlgebras k).app _ (ComposableArrows.mk₀ R))
  obtain ⟨eS, hS, hx⟩ := exists_isUnderlyingScheme_ofAlgebra (R := R.obj)
    (x := (t U).app _ (identityRestrictedPoint R))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ht U) (op ⦋0⦌)) (identityRestrictedPoint R))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hT U).w (op ⦋0⦌)) (identityRestrictedPoint R))
  obtain ⟨s₀, hs₀, -⟩ := FurtherNotions.DerivedAlgebras.existsUnique_isUnderlyingMap s hS hZ
  obtain ⟨e, he, -, hsnd⟩ := exists_isUnderlyingScheme_fibreProduct hY hS hZ hf₀ hs₀
    (IsPullback.of_hasPullback f₀ s₀)
  obtain ⟨e₀, he₀, he₀', -⟩ := exists_isEquivalenceOver_underlyingScheme P hS (hT U)
  obtain ⟨e', he', he'', hE⟩ := exists_isEquivalenceOver_underlyingScheme P he
    (hT (Prestack.fibreProduct f s))
  let b := restrictedPointsMap (fibreProduct.snd f s) (reducedFiniteTypeAlgebras k)
  have hb : b ≫ restrictedPoints.base _ _ = restrictedPoints.base _ _ :=
    restrictedPointsMap_base _ _
  have hc := (isPullback_restrictedPointsMap (fibreProduct.snd f s) (reducedFiniteTypeAlgebras k)).w
  refine ⟨pullback f₀ s₀, pullback.snd f₀ s₀, MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback f₀ s₀).map (Over.forget _)) hp, e₀, e', he₀', ?_, hE, he''.1, ?_⟩
  · refine InfinityCat.app_ext_of_isPullback
      (InfinityCat.isPullback_nerve_elementsBaseMap P.ι (Functor.obj _ _)) ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app he₀'.1 (op ⦋0⦌)) _).trans
        (ComposableArrows.ext₀ rfl)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app he₀ (op ⦋0⦌)) _).trans
        (hx.trans (ComposableArrows.ext₀ rfl))
  · let m := nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map (pullback.snd f₀ s₀)))
    refine (InfinityCat.isPullback_nerve_elementsBaseMap P.ι (Functor.obj _ _)).hom_ext ?_ ?_
    · exact ((Category.assoc _ _ _).trans he''.1).trans ((hb.symm.trans
        (congrArg (b ≫ ·) he₀'.1).symm).trans (Category.assoc _ _ _).symm)
    · refine Eq.trans (b := (e' ≫ nerveMap (InfinityCat.elementsBaseMap P.ι _)) ≫ m) rfl ?_
      refine (congrArg (· ≫ m) he').trans ((Category.assoc _ _ _).trans
        ((congrArg (t _ ≫ ·) hsnd).symm.trans ?_))
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eS) ?_)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (b ≫ ·) he₀).symm.trans (Category.assoc _ _ _).symm))
      refine (isPullback_fibreProduct U.proj (animatedAlgebras.ofAlgebraFunctor k)).hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (t _ ≫ ·)
          (classicalPointsMap_inclusion_left (fibreProduct.snd f s))).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ht _)).trans ?_)))
        exact hc.trans ((congrArg (b ≫ ·) (ht U)).symm.trans (Category.assoc _ _ _).symm)
      · refine (Category.assoc _ _ _).trans ((congrArg (t _ ≫ ·)
          (classicalPointsMap_algebra (fibreProduct.snd f s).hom)).trans ((hT _).w.trans ?_))
        exact (congrArg (· ≫ nerveMap P.ι) hb).symm.trans ((Category.assoc _ _ _).trans
          ((congrArg (b ≫ ·) (hT U).w).symm.trans (Category.assoc _ _ _).symm))

variable (Z) in
/-- **Identities are ind-proper on reduced algebras.** -/
theorem isIndProperOnReduced_id : IsIndProperOnReduced (𝟙 Z) := by
  refine isIndProperOnReduced_of_schemes fun R s => ?_
  obtain ⟨e₀, h₀, he₀, hev⟩ := exists_isEquivalenceOver_specPoints R (identityRestrictedPoint R)
    rfl rfl
  let b := restrictedPointsMap (fibreProduct.snd (𝟙 Z) s) (reducedFiniteTypeAlgebras k)
  have hb : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp b := MorphismProperty.of_isPullback
    (isPullback_restrictedPointsMap (fibreProduct.snd (𝟙 Z) s) (reducedFiniteTypeAlgebras k))
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id s.hom Z.property)
  have (X : Prestack k) := quasicategory_restrictedPoints (X := X) (reducedFiniteTypeAlgebras k)
  refine ⟨_, 𝟙 _, ?_, e₀, b ≫ e₀, he₀, hev, (InfinityCat.isEquivalence_of_trivialFibration b
    fun _ => hb _ (MorphismProperty.monomorphisms.infer_property _)).comp h₀, ?_, ?_⟩
  · rw [Over.id_left]
    infer_instance
  · exact (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) he₀.1).trans (restrictedPointsMap_base _ _))
  · rw [CategoryTheory.Functor.map_id]
    rfl

end DerivedGeometry

end
