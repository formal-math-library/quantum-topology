import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ColimitPoints

/-!
# De Rham prestacks from points over reduced algebras

The de Rham prestack of a prestack and that of a functor to sets are pullbacks of their points
over reduced algebras along `A ↦ (π₀ A)_red`.  So a map from the first points to the second
gives a map of de Rham prestacks, naturally, and a weak equivalence on all fibres gives one on
the points over every animated algebra.

## Main definitions and results

* `ReducedPoints.deRhamOfReduced η hη`: the map, with
  `ReducedPoints.deRhamMap_deRhamOfReduced`: its naturality.
* `ReducedPoints.reducedSquare_of_finiteType`: squares are determined on finite type.
* `ReducedPoints.isWeakEquivalence_fibre_deRhamOfReduced`: equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open DerivedGeometry InfinityCat

noncomputable section

namespace ReducedPoints

variable (k : Type u) [CommRing k]

/-- The functor `A ↦ (π₀ A)_red` to reduced algebras. -/
def toReduced : animatedAlgebras k ⟶ nerve (RedAlg k) :=
  animatedAlgebras.piZero k ≫ nerveMap ((reducedAlgebras k).lift
    (CommAlgCat.nilradicalReduction k) fun _ => isReduced_quotient_nilradical)

/-- As ordinary algebras it is the reduced quotient of `π₀`. -/
theorem toReduced_comp :
    toReduced k ≫ nerveMap (reducedAlgebras k).ι = animatedAlgebras.reducedPiZero k := by
  rw [toReduced, Category.assoc]
  rfl

/-- As animated algebras it is the reduced points. -/
theorem toReduced_comp_ofAlgebraFunctor :
    toReduced k ≫ nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k =
      animatedAlgebras.reducedPoints k := by
  rw [← Category.assoc, toReduced_comp]
  rfl

variable {k}

/-- A point of a de Rham prestack as a point over a reduced algebra. -/
def deRhamToReduced (X : Prestack k) : (Prestack.deRham X).points ⟶ redPoints X :=
  (isPullback_fibreProduct X.proj _).lift
    ((DerivedGeometry.fibreProduct X.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _)
    ((Prestack.deRham X).proj ≫ toReduced k)
    ((isPullback_fibreProduct X.proj (animatedAlgebras.reducedPoints k)).w.trans
      ((congrArg ((Prestack.deRham X).proj ≫ ·) (toReduced_comp_ofAlgebraFunctor k).symm).trans
        (Category.assoc _ _ _).symm))

/-- It keeps the point. -/
theorem deRhamToReduced_point (X : Prestack k) :
    deRhamToReduced X ≫ Prestack.restrictedPoints.point X _ =
      (DerivedGeometry.fibreProduct X.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ :=
  IsPullback.lift_fst _ _ _ _

/-- A de Rham prestack is the pullback of the points over reduced algebras. -/
theorem isPullback_deRhamToReduced (X : Prestack k) :
    IsPullback (deRhamToReduced X) (Prestack.deRham X).proj (redBase X) (toReduced k) :=
  IsPullback.of_right
    ((congrArg (fun m => IsPullback m (Prestack.deRham X).proj X.proj
      (toReduced k ≫ nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k))
      (deRhamToReduced_point X)).mpr
      ((congrArg (IsPullback _ (Prestack.deRham X).proj X.proj)
        (toReduced_comp_ofAlgebraFunctor k)).mpr (isPullback_fibreProduct _ _)))
    (IsPullback.lift_snd _ _ _ _) (isPullback_fibreProduct _ _)

/-- A point of the de Rham prestack of a functor as an element over a reduced algebra. -/
def functorDeRhamToReduced (G : CommAlgCat.{u} k ⥤ Type u) :
    ((functorDeRham k).obj G).points ⟶
      (nerve ((reducedAlgebras k).ι ⋙ G).Elements : SSet.{u + 1}) :=
  (isPullback_nerve_elementsBaseMap (reducedAlgebras k).ι G).flip.lift
    ((DerivedGeometry.fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
      (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _)
    (((functorDeRham k).obj G).proj ≫ toReduced k)
    ((isPullback_fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
      (animatedAlgebras.reducedPiZero k)).w.trans
      ((congrArg (((functorDeRham k).obj G).proj ≫ ·) (toReduced_comp k).symm).trans
        (Category.assoc _ _ _).symm))

/-- It keeps the element. -/
theorem functorDeRhamToReduced_element (G : CommAlgCat.{u} k ⥤ Type u) :
    functorDeRhamToReduced G ≫ nerveMap (elementsBaseMap (reducedAlgebras k).ι G) =
      (DerivedGeometry.fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ :=
  IsPullback.lift_fst _ _ _ _

/-- The de Rham prestack of a functor is the pullback of its elements over reduced algebras. -/
theorem isPullback_functorDeRhamToReduced (G : CommAlgCat.{u} k ⥤ Type u) :
    IsPullback (functorDeRhamToReduced G) ((functorDeRham k).obj G).proj
      (nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G))) (toReduced k) :=
  IsPullback.of_right
    ((congrArg (fun m => IsPullback m ((functorDeRham k).obj G).proj
      (nerveMap (CategoryOfElements.π G)) (toReduced k ≫ nerveMap (reducedAlgebras k).ι))
      (functorDeRhamToReduced_element G)).mpr
      ((congrArg (IsPullback _ ((functorDeRham k).obj G).proj _) (toReduced_comp k)).mpr
        (isPullback_fibreProduct _ _)))
    (IsPullback.lift_snd _ _ _ _)
    (isPullback_nerve_elementsBaseMap (reducedAlgebras k).ι G).flip

/-- On points over reduced algebras the map of de Rham prestacks of a map is that map. -/
theorem points_deRhamMap {X X' : Prestack k} (φ : X ⟶ X') :
    Prestack.Hom.points (Prestack.deRhamMap φ) ≫ deRhamToReduced X' =
      deRhamToReduced X ≫ Prestack.restrictedPointsMap φ _ := by
  have hp : Prestack.restrictedPointsMap φ
        (nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k) ≫
      Prestack.restrictedPoints.point X' _ =
        Prestack.restrictedPoints.point X _ ≫ Prestack.Hom.points φ := rfl
  refine (isPullback_fibreProduct X'.proj _).hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deRhamToReduced_point X')).trans
      (((congrArg (· ≫ Prestack.Hom.points φ) (deRhamToReduced_point X)).symm.trans
        (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) hp.symm).trans
          (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (isPullback_deRhamToReduced X').w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toReduced k)
        (Prestack.Hom.points_proj (Prestack.deRhamMap φ))).trans
          ((isPullback_deRhamToReduced X).w.symm.trans (Category.assoc _ _ _).symm))))

/-- On elements over reduced algebras the map of de Rham prestacks of a natural transformation
is that of elements. -/
theorem points_functorDeRham {G G' : CommAlgCat.{u} k ⥤ Type u} (α : G ⟶ G') :
    Prestack.Hom.points ((functorDeRham k).map α) ≫ functorDeRhamToReduced G' =
      functorDeRhamToReduced G ≫
        nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι α)) := by
  have hp : nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι α)) ≫
      nerveMap (elementsBaseMap (reducedAlgebras k).ι G') =
        nerveMap (elementsBaseMap (reducedAlgebras k).ι G) ≫
          nerveMap (CategoryOfElements.map α) := rfl
  refine (isPullback_nerve_elementsBaseMap (reducedAlgebras k).ι G').flip.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (functorDeRhamToReduced_element G')).trans
      (((congrArg (· ≫ nerveMap (CategoryOfElements.map α))
        (functorDeRhamToReduced_element G)).symm.trans (Category.assoc _ _ _)).trans
          ((congrArg (_ ≫ ·) hp.symm).trans (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (isPullback_functorDeRhamToReduced G').w).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toReduced k)
          (Prestack.Hom.points_proj ((functorDeRham k).map α))).trans
            ((isPullback_functorDeRhamToReduced G).w.symm.trans
              ((congrArg (functorDeRhamToReduced G ≫ ·) (rfl : _ =
                nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι α)) ≫
                  nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G')))).trans
                    (Category.assoc _ _ _).symm)))))

section Map

variable {X X' : Prestack k} {G G' : CommAlgCat.{u} k ⥤ Type u}
  (η : redPoints X ⟶ (nerve ((reducedAlgebras k).ι ⋙ G).Elements : SSet.{u + 1}))
  (hη : η ≫ nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G)) = redBase X)

/-- The map of de Rham prestacks of a map of points over reduced algebras. -/
def deRhamOfReduced : Prestack.deRham X ⟶ (functorDeRham k).obj G :=
  ObjectProperty.homMk (Over.homMk
    ((isPullback_functorDeRhamToReduced G).lift (deRhamToReduced X ≫ η) (Prestack.deRham X).proj
      (by rw [Category.assoc, hη, (isPullback_deRhamToReduced X).w]))
    (IsPullback.lift_snd _ _ _ _))

/-- On points over reduced algebras it is the given map. -/
theorem points_deRhamOfReduced :
    Prestack.Hom.points (deRhamOfReduced η hη) ≫ functorDeRhamToReduced G =
      deRhamToReduced X ≫ η :=
  IsPullback.lift_fst _ _ _ _

/-- **Naturality.**  A square on points over reduced algebras gives one of de Rham prestacks. -/
theorem deRhamMap_deRhamOfReduced (φ : X ⟶ X') (α : G ⟶ G')
    (η' : redPoints X' ⟶ (nerve ((reducedAlgebras k).ι ⋙ G').Elements : SSet.{u + 1}))
    (hη' : η' ≫ nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G')) = redBase X')
    (h : η ≫ nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι α)) =
      Prestack.restrictedPointsMap φ _ ≫ η') :
    Prestack.deRhamMap φ ≫ deRhamOfReduced η' hη' =
      deRhamOfReduced η hη ≫ (functorDeRham k).map α := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isPullback_functorDeRhamToReduced G').hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (points_deRhamOfReduced η' hη')).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η') (points_deRhamMap φ)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
              (points_deRhamOfReduced η hη).symm).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) (points_functorDeRham α).symm).trans
                    (Category.assoc _ _ _).symm)))))))))
  · exact (Over.w (Prestack.deRhamMap φ ≫ deRhamOfReduced η' hη').hom).trans
      (Over.w (deRhamOfReduced η hη ≫ (functorDeRham k).map α).hom).symm

/-- A map over reduced algebras that is a weak equivalence at every reduced algebra gives one
on the points of de Rham prestacks over every animated algebra. -/
theorem isWeakEquivalence_fibre_deRhamOfReduced
    (h : ∀ (A : CommAlgCat.{u} k) [IsReduced A], HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap η hη (SSet.const (X := Δ[0]) (nerveEquiv.symm (redObj A)))))
    (A : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap
      (Prestack.Hom.points (deRhamOfReduced η hη))
      (Prestack.Hom.points_proj (deRhamOfReduced η hη)) (SSet.const (X := Δ[0]) A)) := by
  let c : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const A
  let R : CommAlgCat.{u} k :=
    (CommAlgCat.nilradicalReduction k).obj (nerveEquiv ((animatedAlgebras.piZero k).app _ A))
  have : IsReduced R := isReduced_quotient_nilradical
  have hc : c ≫ toReduced k = SSet.const (nerveEquiv.symm (redObj R)) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have sq := (IsPullback.of_hasPullback (Prestack.deRham X).proj c).paste_horiz
    (isPullback_deRhamToReduced X)
  have sq' := (IsPullback.of_hasPullback ((functorDeRham k).obj G).proj c).paste_horiz
    (isPullback_functorDeRhamToReduced G)
  have e : SSet.pullbackFibreMap (Prestack.Hom.points (deRhamOfReduced η hη))
      (Prestack.Hom.points_proj (deRhamOfReduced η hη)) c = sq.isoPullback.hom ≫
        SSet.pullbackFibreMap η hη (c ≫ toReduced k) ≫ sq'.isoPullback.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst, sq'.isoPullback_hom_fst,
        sq.isoPullback_hom_fst_assoc]
      exact (SSet.pullbackFibreMap_fst_assoc _ _ c _).trans
        (congrArg (pullback.fst _ c ≫ ·) (points_deRhamOfReduced η hη))
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  refine (HigherCat.isWeakEquivalence_of_isIso _).comp
    (HigherCat.IsWeakEquivalence.comp ?_ (HigherCat.isWeakEquivalence_of_isIso _))
  have key : ∀ d, d = c ≫ toReduced k → HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap η hη d) → HigherCat.IsWeakEquivalence
        (SSet.pullbackFibreMap η hη (c ≫ toReduced k)) := by
    rintro d rfl hd
    exact hd
  exact key _ hc.symm (h R)

end Map

/-- **Squares over reduced algebras are determined on those of finite type.** -/
theorem reducedSquare_of_finiteType {X X' : Prestack k} {G G' : CommAlgCat.{u} k ⥤ Type u}
    (hw : ∀ (A : CommAlgCat.{u} k) [IsReduced A], HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (redBase X) (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀))
    (φ : X ⟶ X') (α : G ⟶ G')
    {η : redPoints X ⟶ (nerve ((reducedAlgebras k).ι ⋙ G).Elements : SSet.{u + 1})}
    (hη : η ≫ nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G)) = redBase X)
    {η' : redPoints X' ⟶ (nerve ((reducedAlgebras k).ι ⋙ G').Elements : SSet.{u + 1})}
    (hη' : η' ≫ nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G')) = redBase X')
    {e : (Prestack.restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶
      nerve ((reducedFiniteType k).ι ⋙ G).Elements}
    (hr : toRedPoints X ≫ η =
      e ≫ nerveMap (elementsBaseMap (finiteTypeToRed k) ((reducedAlgebras k).ι ⋙ G)))
    {e' : (Prestack.restrictedPoints X' (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶
      nerve ((reducedFiniteType k).ι ⋙ G').Elements}
    (hr' : toRedPoints X' ≫ η' =
      e' ≫ nerveMap (elementsBaseMap (finiteTypeToRed k) ((reducedAlgebras k).ι ⋙ G')))
    (hsq : e ≫ nerveMap (CategoryOfElements.map
        (Functor.whiskerLeft (reducedFiniteType k).ι α)) =
      Prestack.restrictedPointsMap φ _ ≫ e') :
    η ≫ nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι α)) =
      Prestack.restrictedPointsMap φ _ ≫ η' := by
  have hb : Prestack.restrictedPointsMap φ _ ≫ redBase X' = redBase X :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  refine hom_ext_of_finiteType (leftFibrations_redBase X)
    hw hη
    (by rw [Category.assoc, hη', hb]) fun B hB x hx => ?_
  let z : (Prestack.restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(x.1.1, nerveEquiv.symm ⟨B.obj, hB, B.property⟩),
      x.2.trans ((congrArg _ hx).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)))⟩
  have hB' : (nerveMap (finiteTypeToRed k)).app (op ⦋0⦌)
      (nerveEquiv.symm (⟨B.obj, hB, B.property⟩ : (reducedFiniteType k).FullSubcategory)) =
        nerveEquiv.symm B := ComposableArrows.ext₀ rfl
  have hz : (toRedPoints X).app _ z = x := Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toRedPoints_point X) (op ⦋0⦌)) z :)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_toRedPoints X).w (op ⦋0⦌))
      z :).trans (hB'.trans hx.symm)))
  have hnat : (toRedPoints X').app _ ((Prestack.restrictedPointsMap φ _).app _ z) =
      (Prestack.restrictedPointsMap φ _).app _ ((toRedPoints X).app _ z) := Subtype.ext (Prod.ext
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (toRedPoints_point X') (op ⦋0⦌)) _).trans
      (congrArg ((Prestack.Hom.points φ).app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (toRedPoints_point X) (op ⦋0⦌)) z)).symm)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_toRedPoints X').w (op ⦋0⦌))
      _).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (isPullback_toRedPoints X).w (op ⦋0⦌)) z).symm))
  rw [← hz]
  refine Eq.trans ?_ (congrArg (η'.app _) hnat)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hr' (op ⦋0⦌))
    ((Prestack.restrictedPointsMap φ _).app _ z)).symm
  refine (congrArg ((nerveMap (CategoryOfElements.map
      (Functor.whiskerLeft (reducedAlgebras k).ι α))).app _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) z)).trans ?_
  refine Eq.trans ?_ (congrArg
    ((nerveMap (elementsBaseMap (finiteTypeToRed k) ((reducedAlgebras k).ι ⋙ G'))).app _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋0⦌)) z))
  exact ComposableArrows.ext₀ rfl

end ReducedPoints

end
