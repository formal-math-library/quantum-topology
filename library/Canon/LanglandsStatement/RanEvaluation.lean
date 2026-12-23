import Canon.LanglandsStatement.LocalSystemsWithTuples

/-!
# Restriction of local systems to formal neighbourhoods of points

For a prestack `W` the points of `Maps(X_dR, W) × (X^ι)_dR` are maps from `X_dR` to `W` with a
tuple of points; restricting such a map to the de Rham stack of the formal neighbourhood of the
tuple gives a point of `W_{X^ι}`.

## Main definitions

* `LanglandsStatement.tupleChange X W φ`: the map of `Maps(X_dR, W) × (X^κ)_dR` to
  `Maps(X_dR, W) × (X^ι)_dR` along the diagonal of `φ : ι → κ`.
* `LanglandsStatement.restrictToTuple X W ι`: the restriction to `W_{X^ι}`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))
  {ι κ μ : Type u} (W : Prestack k)

/-- The point of `X` of an incidence, as a functor on categories of elements. -/
def incidencePointFunctor (ι : Type u) :
    (incidenceFunctor X ι).Elements ⥤
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements where
  obj a := ⟨a.1, a.2.down.1.2⟩
  map {a b} f := ⟨f.1, congrArg (fun p => p.down.1.2) f.2⟩

/-- The point of `X` of a de Rham incidence, as a map to the pairs defining `X_dR`. -/
def incidencePointPairs (ι : Type u) :
    (incidenceDeRham X ι).left ⟶
      ((ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)).points ⊗ animatedAlgebras k) :=
  CartesianMonoidalCategory.lift (pullback.snd _ _ ≫ nerveMap (incidencePointFunctor X ι))
    (pullback.fst _ _)

/-- These pairs lie over the same algebras. -/
theorem range_incidencePointPairs_le (ι : Type u) :
    SSet.Subcomplex.range (incidencePointPairs X ι) ≤
      fibreProduct (ClassicalPrestack.ofFunctor
          ((Scheme.schemePoints (CommRingCat.of k)).obj X)).pointsProjection
        (animatedAlgebras.reducedPiZero k) := by
  rintro d _ ⟨z, rfl⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := animatedAlgebras.reducedPiZero k)
    (g := nerveMap (CategoryOfElements.π (incidenceFunctor X ι)))) d) z).symm

/-- The point of `X` of a de Rham incidence, as a map to `X_dR` over animated algebras. -/
def incidencePoint (ι : Type u) :
    (Over.map (tuplesDeRham X ι).proj).obj (incidenceDeRham X ι) ⟶ (schemeDeRham X).obj :=
  Over.homMk (SSet.Subcomplex.lift _ (range_incidencePointPairs_le X ι))
    ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((lift_snd _ _).trans
      (Over.w (elementsOverMap (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι))).symm))

/-- The point of an incidence does not change when the incidence is restricted along a
diagonal. -/
theorem incidenceRestrict_incidencePoint (φ : ι → κ) :
    (incidenceRestrict X φ).left ≫ (incidencePoint X κ).left =
      pullback.fst (incidenceDeRham X ι).hom _ ≫ (incidencePoint X ι).left := by
  have := isIso_elementPairsComparison (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι)
    (tupleDiagonal X φ)
  refine (cancel_epi (elementPairsComparison (animatedAlgebras.reducedPiZero k)
    (incidenceTuple X ι) (tupleDiagonal X φ))).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (comparison_incidenceRestrict X φ)).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (elementPairsComparison_fst _ _ _))).symm))
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ (range_incidencePointPairs_le X κ))).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·)
      (SSet.Subcomplex.lift_ι _ (range_incidencePointPairs_le X ι))).symm)
  refine (comp_lift _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
  refine congrArg₂ CartesianMonoidalCategory.lift ?_ ?_
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (elementsOverMap_snd _ _)).trans
      (Eq.trans ?_ ((congrArg (· ≫ _) (elementsOverMap_snd _ _)).symm.trans (Category.assoc _ _ _))))
    rfl
  · exact (elementsOverMap_fst _ _).trans (elementsOverMap_fst _ _).symm

/-- The map of `Maps(X_dR, W) × (X^κ)_dR` to `Maps(X_dR, W) × (X^ι)_dR` along the diagonal of
`φ : ι → κ`.

See more: gaitsgory-outline-gl2 p.31
Convention: over the terms (X^ι)_dR of Ran(X) = colim (X^I)_dR; φ may be any map of labels. -/
def tupleChange (φ : ι → κ) :
    localSystemsWithTuples X W κ ⟶ localSystemsWithTuples X W ι :=
  ObjectProperty.homMk (Over.homMk (pullback.lift
      (pullback.fst (localSystems X W).proj (tuplesDeRham X κ).proj)
      (pullback.snd _ _ ≫ Prestack.Hom.points (tuplesDiagonal X φ))
      (pullback.condition.trans ((congrArg (_ ≫ ·)
        (Prestack.Hom.points_proj (tuplesDiagonal X φ)).symm).trans (Category.assoc _ _ _).symm)))
    ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (tuplesDiagonal X φ))))))

/-- The diagonals do not change the map out of `X_dR`. -/
theorem tupleChange_forgetTuple (φ : ι → κ) :
    tupleChange X W φ ≫ forgetTuple X W ι = forgetTuple X W κ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- Along the identity of labels the map is the identity. -/
theorem tupleChange_id : tupleChange X W (id : ι → ι) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
    ((pullback.lift_snd _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg Prestack.Hom.points (tuplesDiagonal_id X))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))))

/-- The maps along diagonals compose. -/
theorem tupleChange_comp (φ : ι → κ) (ψ : κ → μ) :
    tupleChange X W (ψ ∘ φ) = tupleChange X W ψ ≫ tupleChange X W φ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))).symm
    exact (congrArg (_ ≫ ·) (congrArg Prestack.Hom.points (tuplesDiagonal_comp X φ ψ))).trans
      (Category.assoc _ _ _).symm

/-- Restriction of a map `X_dR ⟶ W` to the de Rham stack of the formal neighbourhood of a tuple
of points: the map `ev_ι : Maps(X_dR, W) × (X^ι)_dR ⟶ W_{X^ι}`.

See more: gaitsgory-outline-gl2 p.33 ; gaitsgory-outline-gl2 p.31
Convention: this is the source's ev restricted along (X^ι)_dR ⟶ Ran(X), a term of the colimit of 4.1.2 that gives Ran(X). -/
def restrictToTuple (ι : Type u) : localSystemsWithTuples X W ι ⟶ spreadPrestack X W ι :=
  ObjectProperty.homMk ((Over.map (tuplesDeRham X ι).proj).map
    (mappingFibration.comap (tuplesDeRham X ι).proj (incidencePoint X ι) W.obj))

/-- Restriction commutes with the diagonals. -/
theorem restrictToTuple_spreadDiagonal (φ : ι → κ) :
    restrictToTuple X W κ ≫ spreadDiagonal X W φ =
      tupleChange X W φ ≫ restrictToTuple X W ι :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (mappingFibration.comap_pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
      (Prestack.Hom.points_proj (tuplesDiagonal X φ)).symm (incidenceRestrict X φ)
      (incidencePoint X ι) (incidencePoint X κ) (incidenceRestrict_incidencePoint X φ)
      (targetRestrict X W φ) rfl))

end LanglandsStatement

end
