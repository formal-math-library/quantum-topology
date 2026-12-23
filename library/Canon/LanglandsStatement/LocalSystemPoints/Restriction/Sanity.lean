import Canon.LanglandsStatement.LocalSystemPoints.KeptTuples.Sanity
import Canon.LanglandsStatement.LocalSystemPoints.Restriction
import Canon.LanglandsStatement.LocalSystemPoints.Sanity
import Canon.Lemmas.LanglandsStatement.TwoPointSheaves
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.ColourPoints

/-!
# Tests for the comparison of spectral spaces over colours

* The tuple of a point, its operation and its algebra stay.
* The map on the formal neighbourhood stays: at every support of the tuple the image of a point has
  the value of the point at the incidence with the same point of `X`.
* Over the tuples of the factorisation operad the map is an equivalence onto the spectral spaces of
  Hecke actions.
* Where one colour acts on the module and another is the output, the two constant maps of a
  neighbourhood to two points have different images.
-/

namespace LanglandsStatement.RepresentationRestrictionSanity

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad SSet

noncomputable section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- A marked point of a Hecke colour counts. -/
theorem marked_supports (κ : ColourOperation.{u + 1})
    (hκ : (FactorisationOperation.colour κ.kept).isHecke = true) (R : CommAlgCat.{u} k)
    (x : HeckeTuple X ((colourToHecke (k := k)).obj (κ, R)))
    (i : Fin (outputSlot κ.whole').labels) :
    colourSupportProperty X ⟨(κ, R), ⟨(x, x.1 i)⟩⟩ := by
  refine (colourSupport_iff X _).2 ⟨hκ, fun _ => ⟨κ.labelEquiv i, ?_⟩⟩
  refine (congrArg (fun l => _ ≫ Over.Hom.left (x.1 l))
    (κ.labelEquiv.symm_apply_apply i)).trans ?_
  exact congrArg (_ ≫ ·) (Category.id_comp _).symm

/-- Over a base colour nothing counts. -/
theorem base_no_support (κ : ColourOperation.{u + 1})
    (hκ : (FactorisationOperation.colour κ.kept).isHecke = false) (R : CommAlgCat.{u} k)
    (x : HeckeTuple X ((colourToHecke (k := k)).obj (κ, R))) (y : testScheme R ⟶ X) :
    ¬ colourSupportProperty X ⟨(κ, R), ⟨(x, y)⟩⟩ := fun h =>
  Bool.false_ne_true (hκ.symm.trans ((colourSupport_iff X _).1 h).1)

section Evaluation

variable {S S' : SSet.{u}} {s : S' ⟶ S} (hs : IsDiscreteLeftFibration s)

/-- Constant arrows commute with maps. -/
theorem constantArrows_map (f : S' ⟶ S) :
    constantArrows S' ≫ (ihom (Δ[1] : SSet.{u})).map f = f ≫ constantArrows S := by
  rw [constantArrows, constantArrows, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]

/-- The lift of a constant arrow is constant. -/
theorem arrowsLift_constant {K : SSet.{u}} (σ : K ⟶ S') :
    pullback.lift σ (σ ≫ s ≫ constantArrows S) (by simp) ≫ hs.arrowsLift =
      σ ≫ constantArrows S' := by
  refine hs.arrows_hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs.arrowsLift_source).trans
      ((pullback.lift_fst _ _ _).trans ?_))
    exact ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (constantArrows_evalAt _ _)).trans
      (Category.comp_id σ))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs.arrowsLift_map).trans
      ((pullback.lift_snd _ _ _).trans ?_))
    exact ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) (constantArrows_map s))).symm

variable {N : Over S} {N' : Over S'}

/-- Constant triples go to constant triples along lifts. -/
theorem constantTriple_triplesLift (g : (Over.pullback s).obj N ⟶ N') {K : SSet.{u}} (σ : K ⟶ S')
    (τ : K ⟶ S) (h : σ ≫ s = τ) (z : K ⟶ N.left) (hz : z ≫ N.hom = τ) :
    pullback.lift (𝟙 K) z (by simp [hz]) ≫ constantTriple N τ ≫
        mappingFibration.triplesLift hs g σ τ h =
      pullback.lift (𝟙 K) (pullback.lift z σ (hz.trans h.symm) ≫ g.left)
        (by
          rw [Category.assoc]
          erw [Over.w g]
          exact (Category.id_comp σ).trans (pullback.lift_snd _ _ _).symm) ≫
        constantTriple N' σ := by
  subst h
  have e : pullback.lift (𝟙 K) z (by simp [hz]) ≫ constantTriple N (σ ≫ s) ≫
      mappingFibration.liftedArrow hs N σ (σ ≫ s) rfl = σ ≫ constantArrows S' := by
    rw [← arrowsLift_constant hs σ, mappingFibration.liftedArrow]
    simp only [← Category.assoc]
    refine congrArg (· ≫ hs.arrowsLift) (pullback.hom_ext ?_ ?_) <;>
      simp only [constantTriple, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, Category.id_comp]
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · rw [mappingFibration.triplesLift]
    simp only [constantTriple, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · rw [mappingFibration.triplesLift]
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    refine e.trans ?_
    simp only [constantTriple, pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp]
  · simp only [mappingFibration.triplesLift, Category.assoc, pullback.lift_snd]
    rw [show constantTriple N' σ ≫ pullback.snd _ _ = pullback.snd _ _ from pullback.lift_snd _ _ _,
      pullback.lift_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ g.left) (pullback.hom_ext ?_ ?_)
    · simp only [constantTriple, Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [reassoc_of% e, constantArrows_arrowTarget, Category.comp_id]


variable {T : SSet.{u}} {t : S' ⟶ T} {M : Over T}

/-- Constant triples go to constant triples along a square. -/
theorem constantTriple_triplesAlong (g : (Over.map t).obj N' ⟶ M) {K : SSet.{u}} (σ : K ⟶ S')
    (τ : K ⟶ T) (h : σ ≫ t = τ) (z : K ⟶ N'.left) (hz : z ≫ N'.hom = σ) :
    pullback.lift (𝟙 K) z (by simp [hz]) ≫ constantTriple N' σ ≫
        mappingFibration.triplesAlong t g σ τ h =
      pullback.lift (𝟙 K) (z ≫ g.left)
        (by rw [Category.assoc]; erw [Over.w g]; simp [reassoc_of% hz, h]) ≫
          constantTriple M τ := by
  subst h
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · rw [mappingFibration.triplesAlong]
    simp only [constantTriple, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · rw [mappingFibration.triplesAlong]
    simp only [constantTriple, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
    rw [constantArrows_map]
  · rw [mappingFibration.triplesAlong]
    simp only [constantTriple, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

end Evaluation

/-- The supports at colours as supports of Hecke actions. -/
def toHeckeSupport : (colourSupport X).left ⟶ (heckeSupport X).left :=
  pullback.lift (pullback.fst _ _ ≫ colourBaseToHecke)
    (pullback.snd _ _ ≫ nerveMap ((heckeSupportProperty X).lift ((colourSupportProperty X).ι ⋙
      Functor.Elements.precomp colourToHecke (heckePairFunctor X)) fun e => e.property))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) reducedColourChains_toHecke.symm).trans
      ((pullback.condition_assoc _).trans (Category.assoc _ _ _).symm)))

theorem toHeckeSupport_hom :
    toHeckeSupport X ≫ (heckeSupport X).hom = (colourSupport X).hom ≫ colourTuples.toHecke X := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
    exact (pullback.lift_fst_assoc _ _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm
    rfl

/-- A support at a colour is recovered from the support of Hecke actions. -/
theorem heckeSupportToColourSupport_toHeckeSupport :
    pullback.lift (toHeckeSupport X) (colourSupport X).hom (toHeckeSupport_hom X) ≫
      (heckeSupportToColourSupport X).left = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine (isPullback_colourSupport X).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((isPullback_colourSupport X).lift_fst _ _ _)).trans ?_)
      exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
    · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((isPullback_colourSupport X).lift_snd _ _ _)).trans ?_)
      refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans ?_)
      exact ((pullback.lift_fst_assoc _ _ _ _).trans pullback.condition)

/-- The map on the formal neighbourhood stays: a support of the tuple of a point gives one of the
tuple of its image and an incidence of the tuple of the point, and the values there are the
same. -/
theorem eval_image (W : Prestack k) {n : SimplexCategoryᵒᵖ}
    (p : (pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W)).obj n)
    (z : SSet.stdSimplex.obj n.unop ⟶ (colourSupport X).left)
    (hz : z ≫ (colourSupport X).hom = SSet.yonedaEquiv.symm ((keptPointTuple X W).app n p)) :
    ∃ hH hO,
      (pullback.fst W.obj.hom (heckeTuples.toAlgebras X)).app n
        (mappingFibration.evalSimplex (N := heckeSupport X)
          (W := (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj)
          ((representationPointsToLocalSystemPoints X W).app n p) (z ≫ toHeckeSupport X) hH) =
      (pullback.fst W.obj.hom (operationTuples.toAlgebras X)).app n
        (mappingFibration.evalSimplex (N := operationIncidence X)
          (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj)
          ((pullback.snd _ (representationPoints.toOperation X W)).app n p)
          (z ≫ (colourSupportToOperationIncidence X).left) hO) := by
  let σ := SSet.yonedaEquiv.symm ((keptPointTuple X W).app n p)
  let x : MappingSimplex (operationIncidence X)
      ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj) n :=
    (pullback.snd _ (representationPoints.toOperation X W)).app n p
  have hσ : σ ≫ colourTuples.toOperationTuples X = x.base :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (keptPointTuple_toOperationTuples X W) n) p)
  let y := mappingFibration.pushSimplex (colourTuples.isDiscreteLeftFibration_toHecke X)
    (heckeSupportToColourSupport X) (colourTarget X W)
    (mappingFibration.comapSimplex (colourTuples.toOperationTuples X)
      (colourSupportToOperationIncidence X) σ x hσ)
  have hy : (representationPointsToLocalSystemPoints X W).app n p = y := by
    rw [representationPointsToLocalSystemPoints_eq]
    refine congrArg (mappingFibration.pushSimplex (colourTuples.isDiscreteLeftFibration_toHecke X)
      (heckeSupportToColourSupport X) (colourTarget X W))
      (mappingFibration.comapSimplex_congr _ _ ?_ ?_)
    · exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_snd (pullback.snd _ _) (keptPointTuple X W)
          (keptPointTuple_toOperationTuples X W).symm) n) p)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst (pullback.snd _ _) (keptPointTuple X W)
          (keptPointTuple_toOperationTuples X W).symm) n) p
  have hzS : (z ≫ toHeckeSupport X) ≫ (heckeSupport X).hom = σ ≫ colourTuples.toHecke X := by
    rw [Category.assoc, toHeckeSupport_hom, reassoc_of% hz]
  refine ⟨hzS.trans (congrArg MappingSimplex.base hy).symm,
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
      (Over.w (colourSupportToOperationIncidence X))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans hσ))), ?_⟩
  have key : pullback.lift (𝟙 _) (z ≫ toHeckeSupport X) (by simp [hzS]) ≫
      constantTriple (heckeSupport X) (σ ≫ colourTuples.toHecke X) ≫
        mappingFibration.triplesLift (colourTuples.isDiscreteLeftFibration_toHecke X)
          (heckeSupportToColourSupport X) σ _ rfl ≫
        mappingFibration.triplesAlong (colourTuples.toOperationTuples X)
          (colourSupportToOperationIncidence X) σ x.base hσ =
      pullback.lift (𝟙 _) (z ≫ (colourSupportToOperationIncidence X).left)
          (by
            rw [Category.id_comp, Category.assoc, Over.w (colourSupportToOperationIncidence X)]
            exact hσ.symm.trans ((congrArg (· ≫ _) hz.symm).trans (Category.assoc _ _ _))) ≫
        constantTriple (operationIncidence X) x.base := by
    rw [reassoc_of% (constantTriple_triplesLift (colourTuples.isDiscreteLeftFibration_toHecke X)
      (heckeSupportToColourSupport X) σ _ rfl (z ≫ toHeckeSupport X) hzS)]
    have ez : pullback.lift (z ≫ toHeckeSupport X) σ hzS ≫
        (heckeSupportToColourSupport X).left = z := by
      rw [show pullback.lift (z ≫ toHeckeSupport X) σ hzS = z ≫ pullback.lift (toHeckeSupport X)
        (colourSupport X).hom (toHeckeSupport_hom X) from pullback.hom_ext
          (((pullback.lift_fst _ _ _).trans (congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).symm).trans
            (Category.assoc _ _ _).symm)
          (((pullback.lift_snd _ _ _).trans
            (hz.symm.trans (congrArg (z ≫ ·) (pullback.lift_snd _ _ _)).symm)).trans
              (Category.assoc _ _ _).symm), Category.assoc,
        heckeSupportToColourSupport_toHeckeSupport, Category.comp_id]
    simp only [ez]
    exact constantTriple_triplesAlong (colourSupportToOperationIncidence X) σ x.base hσ z hz
  rw [mappingFibration.evalSimplex_congr hy rfl (h' := hzS)]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _))
  refine congrArg SSet.yonedaEquiv ?_
  simp only [Category.assoc]
  refine Eq.trans ?_ (congrArg (· ≫ x.map.left ≫ pullback.fst _ _) key |>.trans (by simp; rfl))
  simp only [Category.assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  change (_ ≫ pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- A support at a colour keeps its point of the curve. -/
theorem toHeckeSupport_points :
    toHeckeSupport X ≫ LanglandsTheory.SpectralFibration.supportPoints X = colourSupportPoints X := by
  have h : toHeckeSupport X ≫ pullback.snd _ _ = pullback.snd _ _ ≫ _ := pullback.lift_snd _ _ _
  refine (congrArg (toHeckeSupport X ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

/-- The supports at colours are those of Hecke actions. -/
theorem heckeSupportToColourSupport_comp :
    (heckeSupportToColourSupport X).left ≫ toHeckeSupport X =
      pullback.fst (heckeSupport X).hom (colourTuples.toHecke X) := by
  have h : (heckeSupportToColourSupport X).left ≫ (colourSupport X).hom = pullback.snd _ _ :=
    Over.w _
  refine LanglandsTheory.SpectralFibration.support_hom_ext ?_ ?_
  · rw [Category.assoc, toHeckeSupport_hom, reassoc_of% h]
    exact pullback.condition.symm
  · rw [Category.assoc, toHeckeSupport_points]
    exact heckeSupportToColourSupport_points X

/-- The base change of a map to a product along a map to the first factor. -/
theorem isPullback_product {A B B' M : SSet.{u}} {f : M ⟶ B ⊗ A} {q : M ⟶ B} {r : M ⟶ A}
    (hq : f ≫ fst _ _ = q) (hr : f ≫ snd _ _ = r) (g : B' ⟶ B) :
    IsPullback (pullback.snd g q) (lift (pullback.fst g q) (pullback.snd g q ≫ r)) f
      (lift (fst _ _ ≫ g) (snd _ _)) := by
  subst hq hr
  refine ⟨⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s =>
    pullback.lift (s.snd ≫ fst _ _) s.fst ?_) (fun s => pullback.lift_snd _ _ _) (fun s => ?_)
      fun s m h₁ h₂ => ?_⟩⟩
  · simpa using! pullback.condition.symm
  · simp
  · have h := s.condition =≫ fst _ _
    simp only [Category.assoc, lift_fst] at h
    simpa using h.symm
  · have h := s.condition =≫ snd _ _
    simp only [Category.assoc, lift_snd] at h
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (pullback.lift_fst _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans h))
  · refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, ← h₂]
      simp
    · rw [pullback.lift_snd, ← h₁]

variable (W : Prestack k)

/-- The points over the operations that an operation of Hecke actions with a colour as output
gives. -/
abbrev keptPoints : SSet.{u + 1} :=
  pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
    (representationPoints.toOperation X W)

/-- The tuple of a point. -/
def keptPoints.tuple : keptPoints X W ⟶ keptTuples X :=
  pullback.lift (lift (pullback.fst _ _) (pullback.snd _ _ ≫ representationPoints.toAlgebras X W))
    (pullback.snd _ _ ≫ (representationPoints X W).hom)
    (CartesianMonoidalCategory.hom_ext _ _
      (by simpa [colourBaseToFactorisation] using! pullback.condition)
      (by simp [colourBaseToFactorisation, representationPoints.toAlgebras]))

/-- The tuples at colours are those of the factorisation operad. -/
theorem keptPointTuple_iso :
    keptPointTuple X W ≫ (colourTuples.isPullback_toOperationTuples X).isoPullback.hom =
      keptPoints.tuple X W := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, keptPoints.tuple, pullback.lift_fst]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, keptPoints.tuple, pullback.lift_snd]
    exact keptPointTuple_toOperationTuples X W

/-- **The tuple stays.** -/
theorem image_tuple :
    representationPointsToLocalSystemPoints X W ≫ (localSystemPoints X W).hom =
      keptPoints.tuple X W ≫ keptTuples.toHecke X := by
  rw [representationPointsToLocalSystemPoints_hom, ← keptPointTuple_iso, keptTuples.toHecke,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- **The operation stays**: the image of a point lies over the operation of Hecke actions. -/
theorem image_toOperation :
    representationPointsToLocalSystemPoints X W ≫ localSystemPoints.toOperation X W =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole algebraEmbedding.{u + 1}) :=
  representationPointsToLocalSystemPoints_toOperation X W

/-- The simplex `y` is a support of the tuple of the point `p`. -/
def IsSupportOf {n : SimplexCategoryᵒᵖ} (p : (keptPoints X W).obj n)
    (y : SSet.stdSimplex.obj n.unop ⟶ pullback (heckeSupport X).hom (keptTuples.toHecke X)) :
    Prop :=
  y ≫ pullback.snd _ _ = SSet.yonedaEquiv.symm ((keptPoints.tuple X W).app n p)

/-- The point `q` of the spaces of Hecke actions has the value `w` at the support `z`. -/
def HasHeckeValue {n : SimplexCategoryᵒᵖ} (q : (localSystemPoints X W).left.obj n)
    (z : SSet.stdSimplex.obj n.unop ⟶ (heckeSupport X).left) (w : W.obj.left.obj n) : Prop :=
  ∃ hz, (pullback.fst W.obj.hom (heckeTuples.toAlgebras X)).app n
    (mappingFibration.evalSimplex (N := heckeSupport X)
      (W := (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) q z hz) = w

/-- The point `q` of the spaces of the factorisation operad has the value `w` at the
incidence `z`. -/
def HasOperationValue {n : SimplexCategoryᵒᵖ} (q : (representationPoints X W).left.obj n)
    (z : SSet.stdSimplex.obj n.unop ⟶ (operationIncidence X).left) (w : W.obj.left.obj n) : Prop :=
  ∃ hz, (pullback.fst W.obj.hom (operationTuples.toAlgebras X)).app n
    (mappingFibration.evalSimplex (N := operationIncidence X)
      (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj) q z hz) = w

/-- **The values stay**: at a support of the tuple the image of a point has the value of the point
at the incidence with the same point of `X`. -/
theorem value_image {n : SimplexCategoryᵒᵖ} {p : (keptPoints X W).obj n}
    {y : SSet.stdSimplex.obj n.unop ⟶ pullback (heckeSupport X).hom (keptTuples.toHecke X)}
    (hy : IsSupportOf X W p y) :
    ∃ w, HasHeckeValue X W ((representationPointsToLocalSystemPoints X W).app n p)
        (y ≫ pullback.fst _ _) w ∧
      HasOperationValue X W ((pullback.snd _ (representationPoints.toOperation X W)).app n p)
        (y ≫ (keptIncidence X).left) w := by
  let I := (colourTuples.isPullback_toOperationTuples X).isoPullback
  let L : pullback (heckeSupport X).hom (keptTuples.toHecke X) ⟶
      pullback (heckeSupport X).hom (colourTuples.toHecke X) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ I.inv)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have e₁ : (y ≫ L ≫ (heckeSupportToColourSupport X).left) ≫ toHeckeSupport X =
      y ≫ pullback.fst _ _ := by
    rw [Category.assoc, Category.assoc, heckeSupportToColourSupport_comp]
    exact congrArg (y ≫ ·) (pullback.lift_fst _ _ _)
  have e₂ : (y ≫ L ≫ (heckeSupportToColourSupport X).left) ≫
      (colourSupportToOperationIncidence X).left = y ≫ (keptIncidence X).left := by
    rw [keptIncidence_eq, Category.assoc, Category.assoc]
    rfl
  have hz : (y ≫ L ≫ (heckeSupportToColourSupport X).left) ≫ (colourSupport X).hom =
      SSet.yonedaEquiv.symm ((keptPointTuple X W).app n p) := by
    have h : (heckeSupportToColourSupport X).left ≫ (colourSupport X).hom = pullback.snd _ _ :=
      Over.w _
    have hL : L ≫ pullback.snd _ _ = pullback.snd _ _ ≫ I.inv := pullback.lift_snd _ _ _
    rw [IsSupportOf] at hy
    rw [Category.assoc, Category.assoc, h, hL, reassoc_of% hy, ← keptPointTuple_iso]
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Category.assoc _ _ _).trans ((congrArg (keptPointTuple X W ≫ ·) I.hom_inv_id).trans
        (Category.comp_id _))) n) p
  obtain ⟨hH, hO, h⟩ := eval_image X W p _ hz
  exact ⟨_, ⟨e₁.symm ▸ hH, rfl⟩, e₂.symm ▸ hO,
    ((congrArg _ (mappingFibration.evalSimplex_congr rfl e₁.symm)).trans
      (h.trans (congrArg _ (mappingFibration.evalSimplex_congr rfl e₂)))).symm⟩

/-- The points over these operations are those over their tuples. -/
theorem isPullback_keptPointTuple :
    IsPullback (pullback.snd _ _) (keptPointTuple X W) (representationPoints X W).hom
      (colourTuples.toOperationTuples X) := by
  refine IsPullback.of_bot (v₂₁ := (colourTuples X).hom) (v₂₂ := (operationTuples X).hom)
    (h₃₁ := colourBaseToFactorisation) ?_ (keptPointTuple_toOperationTuples X W).symm
    (colourTuples.isPullback_toOperationTuples X).flip
  have e : keptPointTuple X W ≫ (colourTuples X).hom =
      lift (pullback.fst _ _) (pullback.snd _ _ ≫ representationPoints.toAlgebras X W) :=
    pullback.lift_fst _ _ _
  rw [e]
  exact isPullback_product (Category.assoc _ _ _) (Category.assoc _ _ _) _

/-- Maps on the neighbourhood of a tuple of the factorisation operad form a left fibration. -/
theorem leftFibrations_representationPoints : leftFibrations (representationPoints X W).hom := by
  have hA : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve FactorisationOperation.{u + 1})
    (animatedAlgebras k)
  have hT : leftFibrations (operationTuples X).hom :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have := quasicategory_of_leftFibrations hT
  exact mappingFibration.leftFibrations_hom (MorphismProperty.pullback_snd
    (P := leftHornInclusions.{u + 1}.rlp) W.obj.hom (operationTuples.toAlgebras X) W.property)

/-- Maps on the neighbourhood of a tuple of Hecke actions form a left fibration. -/
theorem leftFibrations_localSystemPoints : leftFibrations (localSystemPoints X W).hom := by
  have hA : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve HeckeOperation.{u}) (animatedAlgebras k)
  have hH : leftFibrations (heckeTuples X).hom :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have := quasicategory_of_leftFibrations hH
  exact mappingFibration.leftFibrations_hom (MorphismProperty.pullback_snd
    (P := leftHornInclusions.{u + 1}.rlp) W.obj.hom (heckeTuples.toAlgebras X) W.property)

/-- Over the tuples at colours the spaces agree. -/
theorem isEquivalenceOver_keptPointTuple :
    IsEquivalenceOver (keptPointTuple X W)
      (pullback.snd (localSystemPoints X W).hom (colourTuples.toHecke X))
      (pullback.lift (representationPointsToLocalSystemPoints X W) (keptPointTuple X W)
        (representationPointsToLocalSystemPoints_hom X W)) := by
  have hA : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve FactorisationOperation.{u + 1})
    (animatedAlgebras k)
  have := InfinityCat.quasicategory_tensorObj (nerve HeckeOperation.{u}) (animatedAlgebras k)
  have hT : leftFibrations (operationTuples X).hom :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have hH : leftFibrations (heckeTuples X).hom :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have := quasicategory_of_leftFibrations hT
  have := quasicategory_of_leftFibrations hH
  let s := colourTuples.toOperationTuples X
  let E := mappingFibration.comap s (colourSupportToOperationIncidence X)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)
  have hM := leftFibrations_representationPoints X W
  have hL := leftFibrations_localSystemPoints X W
  have h₁ := isPullback_keptPointTuple X W
  have h₂ := SatakeTheory.isPullback_colourMaps X W
  let P := (Over.pullback s).obj (representationPoints X W)
  let Q := (Over.pullback (colourTuples.toHecke X)).obj (localSystemPoints X W)
  let i₁ : Over.mk (keptPointTuple X W) ≅ P :=
    Over.isoMk h₁.isoPullback (IsPullback.isoPullback_hom_snd _)
  let i₂ : SatakeTheory.colourMaps X W ≅ Q :=
    Over.isoMk h₂.isoPullback (IsPullback.isoPullback_hom_snd _)
  have hP : leftFibrations P.hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hM
  have hQ : leftFibrations Q.hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hL
  have hK : leftFibrations (keptPointTuple X W) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) h₁ hM
  have hN : leftFibrations (SatakeTheory.colourMaps X W).hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) h₂ hL
  have key := ((isEquivalenceOver_of_overIso (X := Over.mk (keptPointTuple X W)) hK hP i₁).trans
    hK hN (SatakeTheory.isEquivalenceOver_comap_colourSupport X W)).trans hK hQ
      (isEquivalenceOver_of_overIso hN hQ i₂)
  refine Eq.mp (congrArg _ (pullback.hom_ext ?_ ?_)) key
  · refine Eq.trans ?_ ((pullback.lift_fst _ _ _).trans
      (representationPointsToLocalSystemPoints_eq X W)).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsPullback.isoPullback_hom_fst _ : i₂.hom.left ≫ _ = _)).trans
        ((Category.assoc _ _ _).trans ?_))
    refine congrArg (· ≫ E.left ≫ _) (pullback.hom_ext ?_ ?_)
    · exact (IsPullback.isoPullback_hom_fst _).trans (pullback.lift_fst _ _ _).symm
    · exact (IsPullback.isoPullback_hom_snd _).trans (pullback.lift_snd _ _ _).symm
  · exact key.1.trans (pullback.lift_snd _ _ _).symm

/-- **The map on the formal neighbourhood stays**, up to equivalence: over the tuples of the
factorisation operad its spaces are those of Hecke actions. -/
theorem isEquivalenceOver_image :
    IsEquivalenceOver (keptPoints.tuple X W)
      (pullback.snd (localSystemPoints X W).hom (keptTuples.toHecke X))
      (pullback.lift (representationPointsToLocalSystemPoints X W) (keptPoints.tuple X W)
        (image_tuple X W)) := by
  have hA : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve ColourOperation.{u + 1}) (animatedAlgebras k)
  have hT : leftFibrations (pullback.fst (colourBaseToFactorisation (k := k))
      (operationTuples X).hom) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _
      (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have := quasicategory_of_leftFibrations hT
  have hL := leftFibrations_localSystemPoints X W
  let I := (colourTuples.isPullback_toOperationTuples X).isoPullback
  have hI : I.hom ≫ keptTuples.toHecke X = colourTuples.toHecke X := Iso.hom_inv_id_assoc _ _
  have hJ : IsPullback (pullback.fst (localSystemPoints X W).hom (colourTuples.toHecke X))
      (pullback.snd _ _ ≫ I.hom) (localSystemPoints X W).hom (keptTuples.toHecke X) := by
    have h := (IsPullback.of_hasPullback (localSystemPoints X W).hom
      (colourTuples.toHecke X)).paste_vert (IsPullback.of_vert_isIso
        (fst := colourTuples.toHecke X) (snd := I.hom) (f := 𝟙 _) (g := keptTuples.toHecke X)
        ⟨(Category.comp_id _).trans hI.symm⟩)
    rwa [Category.comp_id] at h
  let Q := (Over.pullback (keptTuples.toHecke X)).obj (localSystemPoints X W)
  let j : Over.mk (pullback.snd (localSystemPoints X W).hom (colourTuples.toHecke X) ≫ I.hom) ≅ Q :=
    Over.isoMk hJ.isoPullback (IsPullback.isoPullback_hom_snd _)
  have hQ : leftFibrations Q.hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hL
  have hq : leftFibrations (pullback.snd (localSystemPoints X W).hom (colourTuples.toHecke X) ≫
      I.hom) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) hJ hL
  have hp : leftFibrations (keptPointTuple X W ≫ I.hom) :=
    (MorphismProperty.cancel_right_of_respectsIso leftHornInclusions.{u + 1}.rlp _ I.hom).2
      (MorphismProperty.of_isPullback (isPullback_keptPointTuple X W)
        (leftFibrations_representationPoints X W))
  have key := ((isEquivalenceOver_keptPointTuple X W).compBase (w := I.hom) hp hq).trans hp hQ
    (isEquivalenceOver_of_overIso hq hQ j)
  have e := keptPointTuple_iso X W
  rw [e] at key
  refine Eq.mp (congrArg _ (pullback.hom_ext ?_ ?_)) key
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsPullback.isoPullback_hom_fst _ : j.hom.left ≫ _ = _)).trans ?_)
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact key.1.trans (pullback.lift_snd _ _ _).symm

/-- Over a Hecke colour every tuple has a support. -/
theorem exists_support (κ : ColourOperation.{u + 1})
    (hκ : (FactorisationOperation.colour κ.kept).isHecke = true) (A : (animatedAlgebras k) _⦋0⦌)
    (P : (heckeTuples X).left _⦋0⦌)
    (hP : (heckeTuples X).hom.app _ P = (ComposableArrows.mk₀ κ.whole', A)) :
    ∃ Q : (heckeSupport X).left _⦋0⦌, (heckeSupport X).hom.app _ Q = P := by
  obtain ⟨σ, a, ha⟩ := exists_elementsOverMk reducedHeckeChains P
  obtain rfl : σ = (ComposableArrows.mk₀ κ.whole', A) := by
    rw [← hP, ha]
    exact (fst_elementsOverMk reducedHeckeChains σ a).symm
  let i := κ.labelEquiv.symm 0
  obtain ⟨Q, hQ⟩ := (LocalSystemPointsSanity.counts_iff a.down (a.down.1 i)).2
    (marked_supports X κ hκ _ a.down i)
  exact ⟨Q, (LocalSystemPointsSanity.hom_eq_tuplePoint_iff.2 ⟨_, hQ⟩).trans ha.symm⟩

open CentralTwistFixtures KeptTuplesSanity RepresentationFamilyFixtures

/-- The constant map of the neighbourhood of a tuple to one of two points. -/
def constantValue (κ : ColourOperation.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (x : OperationTuple X (κ.kept, reducedAlgebra A)) (b : Bool) :
    (representationPoints X (twoPoints k)).left _⦋0⦌ :=
  constantPoint (operationIncidence X) (operationTuples.toAlgebras X)
    (yonedaEquiv.symm (operationPoint X κ A x)) b

/-- The point `v` is the constant map of the neighbourhood of the tuple `x` to the point `b`. -/
def IsConstantAt (κ : ColourOperation.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (x : OperationTuple X (κ.kept, reducedAlgebra A)) (b : Bool)
    (v : (keptPoints X (twoPoints k)) _⦋0⦌) : Prop :=
  (pullback.fst (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X (twoPoints k))).app _ v = ComposableArrows.mk₀ κ ∧
    (pullback.snd (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X (twoPoints k))).app _ v = constantValue X κ A x b

/-- There is such a point. -/
theorem exists_constant (κ : ColourOperation.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (x : OperationTuple X (κ.kept, reducedAlgebra A)) (b : Bool) :
    ∃ v, IsConstantAt X κ A x b v := by
  have h₁ : (representationPoints X (twoPoints k)).hom.app _ (constantValue X κ A x b) =
      operationPoint X κ A x := Equiv.apply_symm_apply yonedaEquiv (operationPoint X κ A x)
  have h₂ : (operationTuples X).hom.app _ (operationPoint X κ A x) = colourBaseToFactorisation.app _
      (colourPoint κ A) := fst_elementsOverMk reducedChains (F := operationTupleFunctor X)
        (colourBaseToFactorisation.app _ (colourPoint κ A)) (ULift.up x)
  refine exists_pullback_app (r₁ := nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
    (r₂ := representationPoints.toOperation X (twoPoints k)) (n := 0) (ComposableArrows.mk₀ κ) _ ?_
  rw [representationPoints.toOperation, NatTrans.comp_app_apply, NatTrans.comp_app_apply, h₁, h₂]
  exact ComposableArrows.ext₀ rfl

/-- The vertex `w` lies over the point `b` of the two points. -/
def IsPoint (b : Bool) (w : (twoPoints k).obj.left _⦋0⦌) : Prop :=
  whichPoint.app (op ⦋0⦌) w = ⟨b⟩

/-- The value at a support of the image of a constant map is its constant. -/
theorem value_image_constant {κ : ColourOperation.{u + 1}} {A : (animatedAlgebras k) _⦋0⦌}
    {x : OperationTuple X (κ.kept, reducedAlgebra A)} {b : Bool}
    {v : (keptPoints X (twoPoints k)) _⦋0⦌} (hv : IsConstantAt X κ A x b v)
    {y : SSet.stdSimplex.obj ⦋0⦌ ⟶ pullback (heckeSupport X).hom (keptTuples.toHecke X)}
    (hy : IsSupportOf X (twoPoints k) v y) :
    ∃ w, IsPoint b w ∧ HasHeckeValue X (twoPoints k)
      ((representationPointsToLocalSystemPoints X _).app _ v) (y ≫ pullback.fst _ _) w := by
  obtain ⟨w, hw, hO, e⟩ := value_image X (twoPoints k) hy
  have hO' := hO.trans (congrArg MappingSimplex.base hv.2)
  refine ⟨w, (congrArg (whichPoint.app (op ⦋0⦌)) (e.symm.trans ((congrArg _
    (mappingFibration.evalSimplex_congr (h' := hO') hv.2 rfl)).trans
      (evalSimplex_constantPoint (operationIncidence X) (operationTuples.toAlgebras X)
        (yonedaEquiv.symm (operationPoint X κ A x)) _ _ b)))).trans (whichPoint_pointSection b _),
    hw⟩

/-- Its tuple is the given one. -/
theorem tuple_constant {κ : ColourOperation.{u + 1}} {A : (animatedAlgebras k) _⦋0⦌}
    {x : OperationTuple X (κ.kept, reducedAlgebra A)} {b : Bool}
    {v : (keptPoints X (twoPoints k)) _⦋0⦌} (hv : IsConstantAt X κ A x b v) :
    IsTupleAt X κ A x ((keptPoints.tuple X (twoPoints k)).app _ v) := by
  obtain ⟨h₁, h₂⟩ := hv
  have h₃ : (representationPoints X (twoPoints k)).hom.app _ (constantValue X κ A x b) =
      operationPoint X κ A x := Equiv.apply_symm_apply yonedaEquiv (operationPoint X κ A x)
  have h₄ : (operationTuples X).hom.app _ (operationPoint X κ A x) = colourBaseToFactorisation.app _
      (colourPoint κ A) := fst_elementsOverMk reducedChains (F := operationTupleFunctor X)
        (colourBaseToFactorisation.app _ (colourPoint κ A)) (ULift.up x)
  have h₅ : (pullback.snd (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X (twoPoints k)) ≫
        representationPoints.toAlgebras X (twoPoints k)).app _ v = A := by
    rw [representationPoints.toAlgebras, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply, h₂, h₃, h₄]
    rfl
  refine ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    keptPoints.tuple X (twoPoints k) ≫ pullback.fst _ _ = _) _) v).trans ?_,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      keptPoints.tuple X (twoPoints k) ≫ pullback.snd _ _ = _) _) v).trans ?_⟩
  · exact congrArg₂ Prod.mk h₁ h₅
  · rw [NatTrans.comp_app_apply, h₂, h₃]

/-- **Different maps stay different**: the two constant maps of the neighbourhood of a tuple at a
Hecke colour to two points have one tuple and different images. -/
theorem exists_image_ne {κ : ColourOperation.{u + 1}}
    (hκ : (FactorisationOperation.colour κ.kept).isHecke = true) {A : (animatedAlgebras k) _⦋0⦌}
    (x : OperationTuple X (κ.kept, reducedAlgebra A)) :
    ∃ v v' : (keptPoints X (twoPoints k)) _⦋0⦌,
      (keptPoints.tuple X (twoPoints k)).app _ v = (keptPoints.tuple X (twoPoints k)).app _ v' ∧
        (representationPointsToLocalSystemPoints X (twoPoints k)).app _ v ≠
          (representationPointsToLocalSystemPoints X (twoPoints k)).app _ v' := by
  obtain ⟨v, hv⟩ := exists_constant X κ A x false
  obtain ⟨v', hv'⟩ := exists_constant X κ A x true
  have t := tuple_constant X hv
  have t' := tuple_constant X hv'
  have ht : (keptPoints.tuple X (twoPoints k)).app _ v =
      (keptPoints.tuple X (twoPoints k)).app _ v' :=
    pullback_app_ext (t.1.trans t'.1.symm) (t.2.trans t'.2.symm)
  obtain ⟨Q, hQ⟩ := exists_support X κ hκ A
    ((keptTuples.toHecke X).app _ ((keptPoints.tuple X (twoPoints k)).app _ v))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (keptTuples.toHecke_hom X) _) _).trans
        ((congrArg (fun p => colourBaseToHecke.app _ p) t.1).trans
          (congrArg₂ Prod.mk (ComposableArrows.ext₀ rfl) rfl)))
  let y : SSet.stdSimplex.obj ⦋0⦌ ⟶ pullback (heckeSupport X).hom (keptTuples.toHecke X) :=
    pullback.lift (yonedaEquiv.symm Q)
      (yonedaEquiv.symm ((keptPoints.tuple X (twoPoints k)).app _ v))
      ((yonedaEquiv_symm_comp _ _).trans ((congrArg _ hQ).trans (yonedaEquiv_symm_comp _ _).symm))
  have hy : y ≫ pullback.snd _ _ = yonedaEquiv.symm ((keptPoints.tuple X (twoPoints k)).app _ v) :=
    pullback.lift_snd _ _ _
  obtain ⟨_, e, _, rfl⟩ := value_image_constant X hv hy
  obtain ⟨_, e', _, rfl⟩ := value_image_constant X hv' (hy.trans (congrArg _ ht))
  refine ⟨v, v', ht, fun h => Bool.false_ne_true (congrArg ULift.down
    (e.symm.trans (Eq.trans ?_ e')))⟩
  exact congrArg (whichPoint.app (op ⦋0⦌)) (congrArg _ (mappingFibration.evalSimplex_congr h rfl))

end

end LanglandsStatement.RepresentationRestrictionSanity
