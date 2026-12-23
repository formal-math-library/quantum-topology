import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.Sanity
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassifyingPairs
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.Hopf.GeometricPoints
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.LevelClasses
import Canon.Lemmas.LanglandsTheory.RepresentationObject.EquivalentValues
import Canon.Lemmas.LanglandsTheory.RepresentationObject.FibreBijection
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Pullback
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures
import Canon.Lemmas.LanglandsStatement.SpreadOfPoint
import Canon.Lemmas.LanglandsStatement.TwoPointSheaves
import Canon.Lemmas.LanglandsStatement.Whittaker.SingleModuleSections

/-!
# Tests for the objects given by representations

* The free sheaf of rank two is given by the plane with trivial action.
* The structure sheaf is given by the trivial line and, for a constant map to the prestack with
  two points, not by a zero representation, and over that map no object is given by the weight
  one of the multiplicative group, as `-1` would act by `1`; objects over another colour are not
  given by a representation: over a base colour, or over a
  Hecke colour with another number of labels.
* For the constant map to one of two points the trivial line gives the sheaf that is the structure
  sheaf where the bundle at the marked point is that point, and zero elsewhere; a sheaf that is zero
  there is given by no nonzero representation.
* The marked point with the label `i` of a tuple `(a₀, …, aₙ)` of points of the line is `aᵢ`, so on
  `(0, 1)` the two marked points differ.  Over this tuple the factor `i` of the evaluation of the
  identity of the de Rham prestack is `aᵢ`; over distinct points the evaluation identifies the fibre
  with the product, and where marked points coincide its factors do.
* The evaluation of a map from the de Rham prestack of the curve, restricted to the neighbourhoods
  of tuples, has its values at the marked points.
* On the constant maps to a prestack with two points the evaluation is the constant.
* The marked point with the label `i` is over the power of the curve and takes a tuple `x` to
  `(x, xᵢ)`; for the point as prestack the spaces of maps are the power itself, with a dg algebra.
* The bundles at the marked points have the algebra of the point, and at each label are the bundle
  at the point with that label; the map to a power of a prestack is the map of each factor.
* The projection of `Gᵐ` to a factor keeps the element of that factor, and distinguishes the
  factors of `𝔾ₘ²`.
* On the classifying stack every representation gives an object.  The object given by `V` restricts
  to a map from the de Rham prestack of the curve as a sheaf of `V` at its values at the marked
  points.  Where the marked points coincide it is a sheaf of `V` with the diagonal action at the
  common value, for one character at each point that of their product.
-/

namespace LanglandsStatement.RepresentationObjectSanity

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat AlgebraicGeometry ClassicalLanglands RepresentationPointsFixtures
open scoped LaurentPolynomial

noncomputable section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k}

/-! ## The colour -/

section Colour

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (η : classifyingPoints k H ⟶ BG.obj) (n : ℕ) (V : PowerRepresentation k H (n + 1))
  (F : (sheafFamily (representationPoints.toOperation X BG)
    (representationPoints.toAlgebras X BG)) _⦋0⦌)

/-- Over another tuple of colours nothing is given by a representation. -/
theorem not_isGivenByRepresentation (h : F.1 ≠ wholeVertex n) :
    ¬ IsGivenByRepresentation X η n V F :=
  fun ⟨e, _⟩ => h e

/-- Over a base colour nothing is given by a representation. -/
theorem not_isGivenByRepresentation_base (m : ℕ)
    (h : F.1 = ComposableArrows.mk₀ ⟨FinPtd.of 1, fun _ => FactorisationColour.whole m false⟩) :
    ¬ IsGivenByRepresentation X η n V F :=
  not_isGivenByRepresentation X η n V F fun e => by
    have e' := congrArg (fun z : ComposableArrows FactorisationOperad.{u + 1} 0 =>
      ∀ p, ((z.obj 0).colour p).isHecke = true) (h.symm.trans e)
    exact Bool.false_ne_true ((cast e'.symm fun _ => rfl) (0 : Fin 1))

end Colour

/-! ## Evaluation at a label -/

/-- The copy of `T` with a given label. -/
def labelPoint {m : ℕ} (i : Fin m) (T : SSet.{u + 1}) : T ⟶ labelSet m ⊗ T where
  app _ := ↾fun x => (⟨i⟩, x)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A family at a label is its member. -/
theorem labelPoint_labelFamily {m : ℕ} {T Y : SSet.{u + 1}} (f : Fin m → (T ⟶ Y)) (i : Fin m) :
    labelPoint i T ≫ labelFamily f = f i := by
  ext d x
  rfl

/-- Labels are natural. -/
theorem comp_labelPoint {m : ℕ} (i : Fin m) {T T' : SSet.{u + 1}} (f : T ⟶ T') :
    f ≫ labelPoint i T' = labelPoint i T ≫ labelSet m ◁ f := by
  ext d x <;> rfl

/-- The value at a label of a point of a power. -/
def powerEval (W : Prestack k) {m : ℕ} (i : Fin m) : (prestackPower W m).points ⟶ W.points :=
  labelPoint i _ ≫ fibrewisePower.ev (labelSet m) W.obj

/-- A family of maps, as a map to the power, has its members at the labels. -/
theorem lift_powerEval (W : Prestack k) {m : ℕ} {T : Over (animatedAlgebras k)}
    (f : Fin m → (T.left ⟶ W.points)) (h : labelFamily f ≫ W.obj.hom = snd _ _ ≫ T.hom)
    (i : Fin m) :
    (fibrewisePower.lift (labelFamily f) h).left ≫ powerEval W i = f i := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (comp_labelPoint i _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (labelPoint i _ ≫ ·) (fibrewisePower.lift_ev _ h)).trans ?_
  exact labelPoint_labelFamily f i

/-- At each label the map to a power is the map of that factor. -/
theorem powerClassifyingMap_eval {H : Type u} [CommRing H] [HopfAlgebra k H]
    (η : classifyingPoints k H ⟶ BG.obj) {m : ℕ} (i : Fin m) :
    (powerClassifyingMap η m).left ≫ powerEval BG i = (powerClassifyingProj i ≫ η).left :=
  lift_powerEval BG _ _ i

/-- At each label the bundles at the marked points are the bundle at the point with that label. -/
theorem markedEvaluation_eval (n : ℕ) (i : Fin (n + 1)) :
    markedEvaluation X BG n ≫ (Prestack.dgPoints (prestackPower BG (n + 1))).ι ≫ fst _ _ ≫
        powerEval BG i = markedValue X BG n i := by
  simp only [markedEvaluation, toDgPoints]
  erw [SSet.Subcomplex.lift_ι_assoc]
  erw [lift_fst_assoc]
  exact lift_powerEval BG _ _ i

/-- The bundles at the marked points have the algebra of the point. -/
theorem markedEvaluation_algebra (n : ℕ) :
    markedEvaluation X BG n ≫ Prestack.dgPoints.algebra (prestackPower BG (n + 1)) =
      wholePartPoints.algebra X BG n :=
  by
  simp only [markedEvaluation, toDgPoints]
  erw [SSet.Subcomplex.lift_ι_assoc]
  exact lift_snd _ _

/-- On the constant maps to the prestack with two points the evaluation is the constant. -/
theorem markedEvaluation_constant [CharZero k] (b : Bool) :
    RepresentationFamilyFixtures.whichPoint.app (op ⦋0⦌)
      ((markedEvaluation (CentralTwistFixtures.spectrum k) (CentralTwistFixtures.twoPoints k) 0 ≫
        (Prestack.dgPoints (prestackPower (CentralTwistFixtures.twoPoints k) (0 + 1))).ι ≫
          fst _ _ ≫ powerEval (CentralTwistFixtures.twoPoints k) 0).app _
            (SSet.yonedaEquiv (RepresentationFamilyFixtures.partVertex k b))) = ⟨b⟩ := by
  rw [markedEvaluation_eval]
  exact RepresentationFamilyFixtures.whichPoint_markedValue k b

/-! ## The power of the curve -/

section Power

/-- With values in the point the spaces of maps are the tuples. -/
theorem isIso_representationPoints_point :
    IsIso (representationPoints X (Prestack.point k)).hom := by
  have key {U : Over (operationTuples X).left}
      (a : U ⟶ (Over.pullback (operationTuples.toAlgebras X)).obj (Prestack.point k).obj) :
      a.left ≫ pullback.fst _ _ = U.hom ≫ operationTuples.toAlgebras X :=
    (congrArg (a.left ≫ ·) (Category.comp_id _).symm).trans
      ((congrArg (a.left ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w a))))
  exact isIso_mappingFibration_hom _ (fun a b => Over.OverMorphism.ext (pullback.hom_ext
    ((key a).trans (key b).symm) ((Over.w a).trans (Over.w b).symm)))
    (Over.homMk (pullback.lift (operationTuples.toAlgebras X) (𝟙 _) rfl) (pullback.lift_snd _ _ _))

/-- The algebra of a tuple. -/
abbrev wholePower.algebra (n : ℕ) : wholePower X n ⟶ animatedAlgebras k :=
  pullback.fst _ _ ≫ snd _ _

/-- Maps to the power are determined by the parts, the algebras and the tuples. -/
theorem wholeTuples_hom_ext {n : ℕ} {K : SSet.{u + 1}} {s t : K ⟶ wholePower X n}
    (h₁ : s ≫ pullback.fst _ _ = t ≫ pullback.fst _ _)
    (h₂ : s ≫ pullback.snd _ _ ≫
        nerveMap (elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X)) =
      t ≫ pullback.snd _ _ ≫
        nerveMap (elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X))) : s = t := by
  have := isIso_nerveElementsPrecomp (wholePartChains (k := k) n) (wholePartOperation k n)
    (operationTupleFunctor X)
  rw [← cancel_mono (nerveElementsPrecomp (wholePartChains n) (wholePartOperation k n)
    (operationTupleFunctor X))]
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (congrArg (s ≫ ·) (nerveElementsPrecomp_fst _ _ _)).trans
      (h₁.trans (congrArg (t ≫ ·) (nerveElementsPrecomp_fst _ _ _)).symm)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (congrArg (s ≫ ·) (nerveElementsPrecomp_snd _ _ _)).trans
      (h₂.trans (congrArg (t ≫ ·) (nerveElementsPrecomp_snd _ _ _)).symm)

/-- The tuple of a point has its algebra. -/
theorem wholePartTuple_algebra (n : ℕ) :
    wholePartTuple X BG n ≫ wholePower.algebra X n =
      wholePartPoints.algebra X BG n ≫ toAnimated k := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (wholePartTuple_fst X BG n)).trans ?_)
  rw [lift_snd, Category.assoc]
  refine (congrArg (pullback.snd _ _ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm

/-- The power of the curve among the tuples over operations. -/
def wholePower.toTuples (n : ℕ) : wholePower X n ⟶ (operationTuples X).left :=
  pullback.lift (pullback.fst _ _ ≫ (nerveMap (SubOperation.toOperation (wholeVertex n)) ▷ _))
    (pullback.snd _ _ ≫
      nerveMap (elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X)))
    (by
      ext d p
      exact congrArg (fun z : ComposableArrows (WholePartWithAlgebra k n) _ =>
        z ⋙ wholePartOperation k n) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := wholePartChains (k := k) n)
            (g := nerveMap (CategoryOfElements.π
              (wholePartOperation k n ⋙ operationTupleFunctor X)))) d) p))

/-- The tuple of a point is the one over which it lies. -/
theorem wholePartTuple_toTuples (n : ℕ) :
    wholePartTuple X BG n ≫ wholePower.toTuples X n =
      wholePartPoints.point X BG n ≫ (representationPoints X BG).hom := by
  refine pullback.hom_ext (f := reducedChains (k := k))
    (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (wholePartTuple_fst X BG n)).trans ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc]
      exact (pullback.condition.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)).trans rfl
    · rw [Category.assoc, whiskerRight_snd, lift_snd]
      rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (wholePartTuple_snd X BG n).trans (Category.assoc _ _ _).symm

/-- With values in the point a map to the spaces is determined by its tuple and its algebra. -/
theorem wholePartPoints_hom_ext {n : ℕ} {K : SSet.{u + 1}}
    {a b : K ⟶ wholePartPoints X (Prestack.point k) n}
    (h₁ : a ≫ wholePartTuple X (Prestack.point k) n = b ≫ wholePartTuple X (Prestack.point k) n)
    (h₂ : a ≫ wholePartPoints.algebra X (Prestack.point k) n =
      b ≫ wholePartPoints.algebra X (Prestack.point k) n) : a = b := by
  have := isIso_representationPoints_point X
  refine pullback.hom_ext ?_ (pullback.hom_ext ?_ ?_)
  · have h := congrArg (· ≫ pullback.fst _ _ ≫ fst _ _) h₁
    simp only [Category.assoc] at h
    erw [← Category.assoc (wholePartTuple X (Prestack.point k) n), wholePartTuple_fst,
      lift_fst] at h
    exact h
  · rw [← cancel_mono (representationPoints X (Prestack.point k)).hom]
    have h := congrArg (· ≫ wholePower.toTuples X n) h₁
    simp only [Category.assoc, wholePartTuple_toTuples] at h
    simpa only [Category.assoc] using h
  · simpa only [Category.assoc] using h₂

/-- **The power of the curve itself** is the case of the point as prestack: there a point of the
spaces over the one-colour tuple is a tuple with a dg algebra. -/
theorem isPullback_wholePartTuple (n : ℕ) :
    IsPullback (wholePartTuple X (Prestack.point k) n)
      (wholePartPoints.algebra X (Prestack.point k) n)
      (wholePower.algebra X n) (toAnimated k) := by
  have hP := isIso_representationPoints_point X
  have key : ∀ {K : SSet.{u + 1}} (t : K ⟶ wholePower X n) (a : K ⟶ DGAlgebra k)
      (_ : t ≫ wholePower.algebra X n = a ≫ toAnimated k),
      ∃ p : K ⟶ wholePartPoints X (Prestack.point k) n, p ≫ wholePartTuple X _ n = t ∧
        p ≫ wholePartPoints.algebra X _ n = a := by
    intro K t a h
    let r := t ≫ wholePower.toTuples X n ≫ inv (representationPoints X (Prestack.point k)).hom
    have hr : r ≫ (representationPoints X (Prestack.point k)).hom =
        t ≫ wholePower.toTuples X n := by simp [r]
    have hT : (t ≫ wholePower.toTuples X n) ≫ (operationTuples X).hom =
        t ≫ pullback.fst _ _ ≫ (nerveMap (SubOperation.toOperation (wholeVertex n)) ▷ _) :=
      (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (pullback.lift_fst _ _ _))
    have hr₁ : r ≫ representationPoints.toAlgebras X (Prestack.point k) = a ≫ toAnimated k := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hT).trans ?_)
      rw [Category.assoc, Category.assoc, whiskerRight_snd]
      exact h
    have hr₂ : (t ≫ pullback.fst _ _ ≫ fst _ _) ≫
        nerveMap (SubOperation.toOperation (wholeVertex n)) =
          r ≫ representationPoints.toOperation X (Prestack.point k) := by
      refine Eq.symm ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans ?_))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hT).trans ?_)
      rw [Category.assoc, Category.assoc, whiskerRight_fst]
      simp only [Category.assoc]
    let p : K ⟶ wholePartPoints X (Prestack.point k) n :=
      pullback.lift (t ≫ pullback.fst _ _ ≫ fst _ _) (pullback.lift r a hr₁) (by
        rw [← Category.assoc (pullback.lift r a hr₁), pullback.lift_fst]
        exact hr₂)
    have hp : p ≫ wholePartPoints.point X (Prestack.point k) n = r :=
      (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
    refine ⟨p, wholeTuples_hom_ext X ?_ ?_, (pullback.lift_snd_assoc _ _ _ _).trans
      (pullback.lift_snd _ _ _)⟩
    · refine (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (wholePartTuple_fst X _ n)).trans ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.assoc]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, lift_snd, ← Category.assoc, hp, hr₁, ← h, Category.assoc]
    · refine (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (wholePartTuple_snd X _ n)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (pullback.lift_snd _ _ _))
  exact ⟨⟨wholePartTuple_algebra X n⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (key s.fst s.snd s.condition).choose)
    (fun s => (key s.fst s.snd s.condition).choose_spec.1)
    (fun s => (key s.fst s.snd s.condition).choose_spec.2)
    (fun s m h₁ h₂ => wholePartPoints_hom_ext X
      (h₁.trans (key s.fst s.snd s.condition).choose_spec.1.symm)
      (h₂.trans (key s.fst s.snd s.condition).choose_spec.2.symm))⟩⟩

/-- The marked points are over the power of the curve. -/
theorem markedPoint_toTuples (n : ℕ) (i : Fin (n + 1)) :
    markedPoint X n i ≫ (operationIncidence X).hom = wholePower.toTuples X n := by
  refine pullback.hom_ext (f := reducedChains (k := k))
    (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))) ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- The marked point with the label `i` takes a tuple `x` to the pair `(x, xᵢ)`. -/
theorem markedPoint_app {n : ℕ} (i : Fin (n + 1)) (t : (wholePower X n).obj (op ⦋0⦌))
    {e : (wholePartOperation k n ⋙ operationTupleFunctor X).Elements}
    (he : ((pullback.snd _ _ : wholePower X n ⟶ _).app _ t).obj 0 = e) :
    (((markedPoint X n i ≫ pullback.snd _ _).app _ t).obj 0).obj =
      ⟨(wholePartOperation k n).obj e.1, ⟨(e.2.down, e.2.down.1 i)⟩⟩ := by
  subst he
  simp only [markedPoint]
  erw [pullback.lift_snd]
  rfl

end Power

/-! ## The values over rational tuples of the line -/

section RationalTuples

open LanglandsTheory.RepresentationObject

/-- The factor of the bundles at the marked points with a given label, at a vertex. -/
def markedFactor (n : ℕ) (i : Fin (n + 1)) : wholePartPoints X BG n ⟶ BG.points :=
  markedEvaluation X BG n ≫ (Prestack.dgPoints (prestackPower BG (n + 1))).ι ≫ fst _ _ ≫
    powerEval BG i

/-- The tuple `(a₀, …, aₙ)` of points of the line, as a point of the power. -/
def lineTuple {n : ℕ} (a : Fin (n + 1) → k) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePower (line k) n :=
  pullback.lift
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n), groundAlgebraVertex k))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀
      (⟨(wholePart n, groundResidue k), ⟨rationalTuple a⟩⟩ :
        (wholePartOperation k n ⋙ operationTupleFunctor (line k)).Elements)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- The marked point with the label `i` of the tuple `(a₀, …, aₙ)` of the line is `aᵢ`. -/
theorem markedPoint_lineTuple {n : ℕ} (a : Fin (n + 1) → k) (i : Fin (n + 1)) :
    SSet.yonedaEquiv (lineTuple a ≫ markedPoint (line k) n i ≫
      operationIncidencePoint (line k)) = deRhamPoint (a i) := by
  have h₁ : lineTuple a ≫ markedPoint (line k) n i ≫ pullback.snd _ _ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ((markedIncidenceFunctor (line k) n i).obj
        ⟨(wholePart n, groundResidue k), ⟨rationalTuple a⟩⟩)) := by
    refine (congrArg (lineTuple a ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)
  have h₂ : lineTuple a ≫ markedPoint (line k) n i ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀
        ((SubOperation.toOperation (wholeVertex n)).obj (wholePart n)), groundAlgebraVertex k) := by
    refine (congrArg (lineTuple a ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
    exact congrArg SSet.yonedaEquiv.symm (Prod.ext (ComposableArrows.ext₀ rfl) rfl)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (congrArg (fun z => SSet.yonedaEquiv (z ≫ nerveMap (operationIncidencePointFunctor _)))
      h₁).trans ((congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_comp _ _)).trans
        ((Equiv.apply_symm_apply _ _).trans (ComposableArrows.ext₀ rfl)))
  · exact (congrArg (fun z => SSet.yonedaEquiv (z ≫ snd _ _)) h₂).trans
      ((congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_comp _ _)).trans
        (Equiv.apply_symm_apply _ _))

/-- On `(0, 1)` the marked points are different: labels matter. -/
theorem markedPoint_ordered [CharZero k] :
    lineTuple (k := k) ![0, 1] ≫ markedPoint (line k) 1 0 ≠
      lineTuple ![0, 1] ≫ markedPoint (line k) 1 1 := fun h => by
  have e (i) := (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans
    (markedPoint_lineTuple (k := k) ![0, 1] i)
  exact zero_ne_one (α := k) (deRhamPoint_injective ((e 0).symm.trans ((congrArg (fun z =>
    SSet.yonedaEquiv (z ≫ operationIncidencePoint (line k))) h).trans (e 1))))

/-- For a map from the de Rham prestack of the line, restricted to the neighbourhood of the tuple
`(a₀, …, aₙ)`, the marked point with the label `i` is `aᵢ`. -/
theorem markedPoint_rationalTuple {W : Prestack k} (g : schemeDeRham (line k) ⟶ W) {n : ℕ}
    (a : Fin (n + 1) → k) (i : Fin (n + 1)) :
    SSet.yonedaEquiv (rationalVertex g a ≫ pointMark (line k) W n i ≫
      operationIncidencePoint (line k)) = deRhamPoint (a i) :=
  markedPoint_rationalVertex g a i

/-- At the identity of the de Rham prestack of the line the factor `i` of the evaluation over
`(a₀, …, aₙ)` is `aᵢ`. -/
theorem markedEvaluation_rationalTuple {n : ℕ} (a : Fin (n + 1) → k) (i : Fin (n + 1)) :
    (markedFactor (line k) (BG := schemeDeRham (line k)) n i).app _
      (SSet.yonedaEquiv (rationalVertex (𝟙 _) a)) = deRhamPoint (a i) := by
  rw [markedFactor, markedEvaluation_eval]
  exact markedValue_rationalVertex_id a i

/-- On `(0, 1)` the first factor is `0` and the second is not. -/
theorem markedEvaluation_ordered [CharZero k] :
    (markedFactor (line k) (BG := schemeDeRham (line k)) 1 0).app _
        (SSet.yonedaEquiv (rationalVertex (𝟙 _) ![0, 1])) = deRhamPoint 0 ∧
      (markedFactor (line k) (BG := schemeDeRham (line k)) 1 1).app _
        (SSet.yonedaEquiv (rationalVertex (𝟙 _) ![0, 1])) ≠ deRhamPoint 0 := by
  refine ⟨markedEvaluation_rationalTuple _ 0, ?_⟩
  rw [markedEvaluation_rationalTuple]
  exact fun e => one_ne_zero (α := k) (deRhamPoint_injective e)

/-- The points over the one-colour tuple, the ground algebra and the tuple `a` of the line, of
the de Rham prestack of the line. -/
abbrev RationalFibre {n : ℕ} (a : Fin (n + 1) → k) : Type (u + 1) :=
  {p : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) (schemeDeRham (line k)) n //
    p ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)) ∧
    p ≫ wholePartPoints.algebra (line k) (schemeDeRham (line k)) n =
      SSet.yonedaEquiv.symm (algebraVertex (groundSemifree k)) ∧
    p ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
      (representationPoints (line k) (schemeDeRham (line k))).hom = rationalTupleVertex a}

/-- The points of the de Rham prestack of the line over the ground algebra. -/
abbrev GroundPoints (k : Type u) [Field k] : Type (u + 1) :=
  {P : (schemeDeRham (line k)).points _⦋0⦌ //
    (schemeDeRham (line k)).proj.app _ P = groundAlgebraVertex k}

/-- **Over distinct rational points the evaluation identifies the fibre with the product** of
one copy of the prestack for each label. -/
theorem markedEvaluation_bijective [CharZero k] {n : ℕ} (a : Fin (n + 1) → k)
    (ha : Function.Injective a) :
    Function.Bijective fun (p : RationalFibre a) (i : Fin (n + 1)) =>
      (⟨(markedFactor (line k) n i).app _ (SSet.yonedaEquiv p.1), by
        rw [markedFactor, markedEvaluation_eval, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
          Category.assoc, markedValue_proj, ← Category.assoc, p.2.2.1, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]⟩ : GroundPoints k) := by
  convert bijective_markedValue a ha using 3 with p i
  simp only [markedFactor, markedEvaluation_eval]

/-- **Local systems**: at each label the evaluation of the restriction of a map `g` from the de Rham
prestack of `X` to the neighbourhoods of tuples is the value of `g` at the marked point. -/
theorem markedEvaluation_neighbourhoodRestriction (g : schemeDeRham X ⟶ BG) {n : ℕ}
    {K : SSet.{u + 1}} (p : K ⟶ wholePartPoints X BG n) (t : K ⟶ (operationTuples X).left)
    (h : p ≫ wholePartPoints.point X BG n = t ≫ neighbourhoodRestriction g) (i : Fin (n + 1)) :
    p ≫ markedFactor X n i =
      p ≫ pointMark X BG n i ≫ operationIncidencePoint X ≫ Prestack.Hom.points g := by
  rw [markedFactor, markedEvaluation_eval]
  exact markedValue_neighbourhoodRestriction g p t h i

/-- Where two marked points coincide the factors do. -/
theorem markedEvaluation_congr {n : ℕ} {K : SSet.{u + 1}} (p : K ⟶ wholePartPoints X BG n)
    (i j : Fin (n + 1)) (h : p ≫ pointMark X BG n i = p ≫ pointMark X BG n j) :
    p ≫ markedFactor X n i = p ≫ markedFactor X n j := by
  rw [markedFactor, markedFactor, markedEvaluation_eval, markedEvaluation_eval]
  exact markedValue_congr p i j h

end RationalTuples

/-! ## An object given by a representation -/

section Example

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The structure sheaf on the spaces over the one-colour tuple. -/
def unitObject (n : ℕ) : (sheafFamily (representationPoints.toOperation X BG)
    (representationPoints.toAlgebras X BG)) _⦋0⦌ :=
  ⟨wholeVertex n, wholePartPoints.algebra X BG n ≫ unitSection k, by
    refine ⟨?_, fun e _ => isCoCartesianEdge_unitSection _⟩
    rw [Category.assoc, moduleFamilyProj, comp_lift, unitSection_algebra, unitSection_toNFin,
      comp_lift, Category.comp_id, partPoints.base]
    refine congrArg (lift _) ?_
    rw [SSet.comp_const, RepresentationFamilyFixtures.toFinPtd_vertex]
    ext d x
    rfl⟩

/-- The structure sheaf is given by the trivial line. -/
theorem isGivenByRepresentation_unitObject (η : classifyingPoints k H ⟶ BG.obj) (n : ℕ) :
    IsGivenByRepresentation X η n
      (RepresentationSheafSanity.characterRepresentation (k := k) (H := H) (n := n + 1)
        (fun _ => 1) fun _ => .one)
      (unitObject X (BG := BG) n) := by
  refine ⟨rfl, Prestack.structureSheaf _,
    RepresentationSheafSanity.isRepresentationSheaf_trivialCharacter (powerClassifyingMap η _),
    ?_⟩
  have hs : Prestack.sectionMap (prestackPower BG (n + 1)) (Prestack.structureSheaf _) =
      Prestack.dgPoints.algebra (prestackPower BG (n + 1)) ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  rw [hs, ← Category.assoc, markedEvaluation_algebra]
  exact (Category.id_comp (wholePartPoints.algebra X BG n ≫ unitSection k)).symm ▸
    CatTransfer.areNaturallyEquivalentOver_rfl (q := moduleFamilyProj k) _

/-- The free sheaf of rank two on the spaces over the one-colour tuple. -/
def planeObject (n : ℕ) : (sheafFamily (representationPoints.toOperation X BG)
    (representationPoints.toAlgebras X BG)) _⦋0⦌ :=
  ⟨wholeVertex n, wholePartPoints.algebra X BG n ≫
      RanContractible.baseChangeSection (LanglandsTheory.FreeSheafClasses.freeComplex k 2), by
    refine ⟨?_, fun e _ => RanContractible.isCoCartesianEdge_baseChangeSection _ _⟩
    rw [Category.assoc, moduleFamilyProj, comp_lift, RanContractible.baseChangeSection_algebra,
      RanContractible.baseChangeSection_toNFin, comp_lift, Category.comp_id, partPoints.base]
    refine congrArg (lift _) ?_
    rw [SSet.comp_const, RepresentationFamilyFixtures.toFinPtd_vertex]
    ext d x
    rfl⟩

/-- **Example**: the free sheaf of rank two is given by the plane with trivial action. -/
theorem isGivenByRepresentation_planeObject (η : classifyingPoints k H ⟶ BG.obj) (n : ℕ) :
    IsGivenByRepresentation X η n (RepresentationSheafSanity.trivialPlane k H (n + 1))
      (planeObject X (BG := BG) n) := by
  refine ⟨rfl, LanglandsTheory.FreeSheafClasses.freeSheaf _ 2,
    (RepresentationSheafSanity.isRepresentationSheaf_trivialPlane (powerClassifyingMap η _)).1, ?_⟩
  have hs := LanglandsTheory.FreeSheafClasses.sectionMap_freeSheaf (prestackPower BG (n + 1)) 2
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  rw [hs, ← Category.assoc, markedEvaluation_algebra]
  exact (Category.id_comp (wholePartPoints.algebra X BG n ≫ RanContractible.baseChangeSection
      (LanglandsTheory.FreeSheafClasses.freeComplex k 2))).symm ▸
    CatTransfer.areNaturallyEquivalentOver_rfl (q := moduleFamilyProj k) _

/-- An object equivalent to one given by a representation is given by it. -/
theorem isGivenByRepresentation_of_equivalent {η : classifyingPoints k H ⟶ BG.obj} {n : ℕ}
    {V : PowerRepresentation k H (n + 1)} {σ : ComposableArrows FactorisationOperad.{u + 1} 0}
    {s s' : partPoints (pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
      representationPoints.toOperation X BG) σ ⟶ moduleFamily k} (hs hs')
    (h : IsGivenByRepresentation X η n V ⟨σ, s, hs⟩)
    (e : AreNaturallyEquivalentOver (moduleFamilyProj k) s' s) :
    IsGivenByRepresentation X η n V ⟨σ, s', hs'⟩ := by
  obtain ⟨hw, E, hE, hF⟩ := h
  change σ = wholeVertex n at hw
  subst hw
  have hq := isCoCartesianFibration_moduleFamilyProj k
  refine ⟨rfl, E, hE, CatTransfer.areNaturallyEquivalentOver_trans hq ?_ hF⟩
  exact (Category.id_comp s').symm ▸ (Category.id_comp s).symm ▸ e

end Example

/-! ## An object not given by a representation -/

section NonExample

open CentralTwistFixtures RepresentationFamilyFixtures

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The constant map with value the true point from the classifying prestack. -/
def constantClassifying : classifyingPoints k H ⟶ (twoPoints k).obj :=
  Over.homMk ((classifyingPoints k H).hom ≫ pointSection k true)
    (by rw [Category.assoc, pointSection_proj]; exact Category.comp_id _)

variable (k) in
/-- The constant family with value the true point, over animated algebras. -/
def constantPower : Over.mk (𝟙 (animatedAlgebras k)) ⟶ (prestackPower (twoPoints k) (0 + 1)).obj :=
  fibrewisePower.lift (labelFamily fun _ => pointSection k true)
    (labelFamily_comp _ _ _ fun _ => pointSection_proj true)

omit [CharZero k] in
/-- Maps to a power with the same value at every label are equal. -/
theorem power_hom_ext (W : Prestack k) {m : ℕ} {T : Over (animatedAlgebras k)}
    {f g : T ⟶ (prestackPower W m).obj}
    (h : ∀ i, f.left ≫ powerEval W i = g.left ≫ powerEval W i) : f = g := by
  refine fibrewisePower.hom_ext ?_
  ext d ⟨⟨i⟩, x⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) d) x

omit [CharZero k] in
/-- A vertex of a base with one of two values over a nerve is determined by both. -/
theorem elementsVertex_ext {C : Type (u + 1)} [Category.{u} C] {S : SSet.{u + 1}}
    {c : S ⟶ nerve C}
    {P Q : (pullback c (nerveMap (CategoryOfElements.π
      ((Functor.const C).obj (ULift.{u + 1} Bool))))) _⦋0⦌}
    (hp : (pullback.fst c _).app _ P = (pullback.fst c _).app _ Q)
    (hw : (((pullback.snd c _).app _ P).obj 0).2.down =
      (((pullback.snd c _).app _ Q).obj 0).2.down) :
    P = Q := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm hp).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm)
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans (congrArg SSet.yonedaEquiv.symm
      (ComposableArrows.ext₀ ?_)) (SSet.yonedaEquiv_symm_comp _ _).symm)
    have e : ∀ R, (c.app _ ((pullback.fst c _).app _ R)).obj 0 =
        (((pullback.snd c (nerveMap (CategoryOfElements.π
          ((Functor.const C).obj (ULift.{u + 1} Bool))))).app (op ⦋0⦌) R).obj 0).1 := fun R =>
      congrArg (fun z : ComposableArrows C 0 => z.obj 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := c) (g := nerveMap
          (CategoryOfElements.π ((Functor.const C).obj (ULift.{u + 1} Bool))))) (op ⦋0⦌)) R)
    change ((pullback.snd c _).app (op ⦋0⦌) P).obj 0 = ((pullback.snd c _).app (op ⦋0⦌) Q).obj 0
    have h₁ := ((e P).symm.trans (congrArg (fun A => (c.app (op ⦋0⦌) A).obj 0) hp)).trans (e Q)
    revert h₁ hw
    rcases ((pullback.snd c _).app (op ⦋0⦌) P).obj 0 with ⟨R, x⟩
    rcases ((pullback.snd c _).app (op ⦋0⦌) Q).obj 0 with ⟨R', x'⟩
    intro hw h₁
    obtain rfl : R = R' := h₁
    exact congrArg (Sigma.mk R) (ULift.ext x x' hw)

omit [CharZero k] in
/-- A point of the prestack with two points is its algebra and which of the two it is. -/
theorem twoPoints_vertex_ext {P Q : (twoPoints k).points _⦋0⦌}
    (hp : (twoPoints k).proj.app _ P = (twoPoints k).proj.app _ Q)
    (hw : whichPoint.app _ P = whichPoint.app _ Q) : P = Q :=
  elementsVertex_ext (c := animatedAlgebras.reducedPiZero k) hp (congrArg ULift.down hw)

/-- The constant map with value the true point has it as value at the marked point. -/
theorem markedValue_partVertex :
    (markedValue (spectrum k) (twoPoints k) 0 0).app _ (SSet.yonedaEquiv (partVertex k true)) =
      (pointSection k true).app _ (groundAnimated k) := by
  refine twoPoints_vertex_ext (((ConcreteCategory.congr_hom (NatTrans.congr_app
    (markedValue_proj (spectrum k) (twoPoints k) 0 0) (op ⦋0⦌)) _).trans ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSection_proj true) (op ⦋0⦌)) _).symm)
    ((whichPoint_markedValue k true).trans (whichPoint_pointSection true _).symm)
  refine congrArg ((toAnimated k).app (op ⦋0⦌)) ?_
  refine (SSet.yonedaEquiv_comp (partVertex k true) _).symm.trans ?_
  unfold partVertex
  erw [pullback.lift_snd_assoc, pullback.lift_snd]
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- The evaluation of the constant map is the constant family. -/
theorem markedEvaluation_partVertex :
    ((markedEvaluation (spectrum k) (twoPoints k) 0).app _
        (SSet.yonedaEquiv (partVertex k true))).1.1 =
      (constantPower k).left.app _ (groundAnimated k) := by
  let T : Over (animatedAlgebras k) :=
    Over.mk (SSet.yonedaEquiv.symm (groundAnimated k) : SSet.stdSimplex.obj ⦋0⦌ ⟶ _)
  let e := (markedEvaluation (spectrum k) (twoPoints k) 0 ≫
    (Prestack.dgPoints (prestackPower (twoPoints k) (0 + 1))).ι ≫ fst _ _)
  have he : (partVertex k true ≫ e) ≫ (prestackPower (twoPoints k) (0 + 1)).proj = T.hom := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
    refine (congrArg ((prestackPower (twoPoints k) (0 + 1)).proj.app (op ⦋0⦌))
      (SSet.yonedaEquiv_comp _ _)).trans ?_
    refine (((markedEvaluation (spectrum k) (twoPoints k) 0).app _
      (SSet.yonedaEquiv (partVertex k true))).2).trans ?_
    refine congrArg ((toAnimated k).app (op ⦋0⦌)) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (markedEvaluation_algebra (spectrum k) 0) (op ⦋0⦌)) _).trans ?_
    refine (SSet.yonedaEquiv_comp (partVertex k true) _).symm.trans ?_
    unfold partVertex
    erw [pullback.lift_snd_assoc, pullback.lift_snd]
    exact SSet.yonedaEquiv.apply_symm_apply _
  have hc : (T.hom ≫ (constantPower k).left) ≫ (prestackPower (twoPoints k) (0 + 1)).proj =
      T.hom := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (constantPower k))).trans
        (Category.comp_id _))
  have key : (Over.homMk (partVertex k true ≫ e) he : T ⟶ (prestackPower _ _).obj) =
      Over.homMk (T.hom ≫ (constantPower k).left) hc := by
    refine power_hom_ext (twoPoints k) fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (partVertex k true ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        (markedEvaluation_eval (spectrum k) 0 0)))).trans ?_
    refine Eq.trans ?_ (congrArg (T.hom ≫ ·) (lift_powerEval (twoPoints k) _ _ 0)).symm
    exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (markedValue_partVertex.trans (SSet.yonedaEquiv_symm_comp _ _ |>.trans rfl |> fun h =>
        ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)).symm)))
  have h := congrArg (fun f : T ⟶ (prestackPower (twoPoints k) (0 + 1)).obj =>
    SSet.yonedaEquiv f.left) key
  refine Eq.trans ?_ (h.trans ((congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_comp _ _)).trans
    (Equiv.apply_symm_apply _ _)))
  exact (SSet.yonedaEquiv_comp _ _).symm

omit [CharZero k] in
/-- The map to the power is the constant family after the projection to the algebras. -/
theorem powerClassifyingMap_constant :
    powerClassifyingMap (constantClassifying k H) (0 + 1) =
      Over.homMk (powerClassifying k H (0 + 1)).hom (Category.comp_id _) ≫ constantPower k := by
  refine power_hom_ext (twoPoints k) fun i => ?_
  refine (powerClassifyingMap_eval _ i).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (lift_powerEval (twoPoints k) _ _ i))).symm)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pointSection k true) (Over.w (powerClassifyingProj i)))

/-- The evaluation of the constant map has a frame. -/
theorem nonempty_torsorFrame_partVertex :
    Nonempty (TorsorFrame (powerClassifyingMap (constantClassifying k H) (0 + 1))
      ((markedEvaluation (spectrum k) (twoPoints k) 0).app _
        (SSet.yonedaEquiv (partVertex k true)))) := by
  obtain ⟨e⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
  let o := RepresentationSheafSanity.groundTorsor k H (0 + 1)
  have hsrc : (powerClassifyingMap (constantClassifying k H) (0 + 1)).left.app (op ⦋0⦌)
      (ComposableArrows.mk₀ o) = (constantPower k).left.app _
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (CommAlgCat.of k k))) := by
    rw [powerClassifyingMap_constant]
    exact congrArg ((constantPower k).left.app (op ⦋0⦌))
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  exact ⟨⟨o, SSet.Edge.mk (e.map (constantPower k).left).edge
    ((e.map (constantPower k).left).src_eq.trans hsrc.symm)
    ((e.map (constantPower k).left).tgt_eq.trans markedEvaluation_partVertex.symm)⟩⟩

/-- The homology in degree zero of the structure sheaf over the ground field does not vanish. -/
theorem not_homologyVanishes_unit (j : Fin (unitTuple (groundSemifree k)).index.card) :
    ¬ ((unitTuple (groundSemifree k)).obj j).toDGModule.HomologyVanishes 0 := fun h => by
  obtain ⟨v, hv⟩ := LanglandsTheory.exists_levelCycle_eq (unitTuple (groundSemifree k)) j
    (UnitTupleClasses.unitCycle (groundSemifree k) j)
  have h0 : (QuotientAddGroup.mk v : ((unitTuple (groundSemifree k)).obj j).toDGModule.homology 0)
      = 0 := (QuotientAddGroup.eq_zero_iff _).2 (h v.2)
  have h1 := (LanglandsTheory.levelClass_mk (unitTuple (groundSemifree k)) j v).symm.trans
    ((congrArg _ h0).trans (map_zero _))
  rw [hv] at h1
  refine one_ne_zero (α := k) (RepresentationSheafSanity.coeff_eq_zero _
    ((RepresentationSheafSanity.isFreelyGenerated_single_iff_isFrame _ _).2
      (UnitTupleClasses.isFrame_unitCycle (groundSemifree k) j)) (fun _ => 1) ?_ 0)
  rw [Fin.sum_univ_one, map_one, one_smul]
  exact h1

omit [CharZero k] in
/-- A module with no generators has no homology. -/
theorem homologyVanishes_of_isFreelyGenerated_empty (M : SemifreeTuple k) (j : Fin M.index.card)
    {m : ℕ} (hm : m = 0) {w : Fin m → (levelModule M j).cycles 0}
    (hw : IsFreelyGenerated (levelModule M j) w) : (M.obj j).toDGModule.HomologyVanishes 0 := by
  subst hm
  intro z hz
  obtain ⟨r, -, hr⟩ := (hw 0).1 (levelCycle M j ⟨z, hz⟩).1 (levelCycle M j ⟨z, hz⟩).2
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, neg_mem_iff] at hr
  let v : (M.obj j).toDGModule.cycles 0 := ⟨z, hz⟩
  have h1 : (QuotientAddGroup.mk (levelCycle M j v) : (levelModule M j).homology 0) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 hr
  have h2 : (QuotientAddGroup.mk v : (M.obj j).toDGModule.homology 0) = 0 :=
    (SemifreePair.homologyMapAlong_toLevel_bijective (M.obj j) 0).1
      (((LanglandsTheory.levelClass_mk M j v).trans h1).trans (map_zero _).symm)
  exact (QuotientAddGroup.eq_zero_iff v).1 h2

/-- **Non-example**: the structure sheaf is not given by a zero representation. -/
theorem not_isGivenByRepresentation_zero (V : PowerRepresentation k H (0 + 1))
    [Subsingleton V.carrier] :
    ¬ IsGivenByRepresentation (spectrum k) (constantClassifying k H) 0 V
      (unitObject (spectrum k) (BG := twoPoints k) 0) := by
  rintro ⟨_, E, hV, hE⟩
  obtain ⟨Φ, _, hfree, -⟩ := LanglandsTheory.isRepresentationSheaf_iff.1 hV
  obtain ⟨e⟩ := nonempty_torsorFrame_partVertex (k := k) (H := H)
  replace hE : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (wholePartPoints.algebra (spectrum k) (twoPoints k) 0 ≫ unitSection k)
      (markedEvaluation (spectrum k) (twoPoints k) 0 ≫ Prestack.sectionMap _ E) :=
    (Category.id_comp (wholePartPoints.algebra (spectrum k) (twoPoints k) 0 ≫ unitSection k)) ▸ hE
  have ha : (wholePartPoints.algebra (spectrum k) (twoPoints k) 0).app _
      (SSet.yonedaEquiv (partVertex k true)) = groundPoint k := by
    refine (SSet.yonedaEquiv_comp (partVertex k true) _).symm.trans ?_
    unfold partVertex
    erw [pullback.lift_snd_assoc, pullback.lift_snd]
    exact SSet.yonedaEquiv.apply_symm_apply _
  have hT : tupleOf ((wholePartPoints.algebra (spectrum k) (twoPoints k) 0 ≫ unitSection k).app _
      (SSet.yonedaEquiv (partVertex k true))) = unitTuple (groundSemifree k) :=
    (congrArg (fun v => tupleOf ((unitSection k).app (op ⦋0⦌) v)) ha).trans (tupleOf_unitSection _)
  have key := LanglandsTheory.RepresentationObject.forall_tupleOf_of_areNaturallyEquivalentOver hE
    (SSet.yonedaEquiv (partVertex k true))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unitSection_toNFin k) (op ⦋0⦌)) _)
    (fun M => M.HomologyVanishes 0) (fun g g' hg hN => hN.of_maps g g' hg)
    (fun a => homologyVanishes_of_isFreelyGenerated_empty _ a
      (Module.finrank_zero_of_subsingleton (R := k) (M := V.carrier))
      (hfree _ _ rfl a e (Module.finBasis k V.carrier)
        (fun i => (QuotientAddGroup.mk_surjective (Φ _ _ rfl a e _)).choose)
        fun i => (QuotientAddGroup.mk_surjective (Φ _ _ rfl a e _)).choose_spec))
  generalize hT' : tupleOf ((wholePartPoints.algebra (spectrum k) (twoPoints k) 0 ≫
    unitSection k).app _ (SSet.yonedaEquiv (partVertex k true))) = M at key
  obtain rfl : M = unitTuple (groundSemifree k) := hT'.symm.trans hT
  exact not_homologyVanishes_unit (0 : Fin 1) (key (0 : Fin 1))


omit [CharZero k] in
/-- A loop over a degenerate edge goes to one that fixes the edges out of its source. -/
theorem nonempty_compStruct_of_degenerate {S T U : SSet.{u + 1}} (f : S ⟶ T) (g : T ⟶ U)
    {x : S _⦋0⦌} (l : SSet.Edge x x) (hl : f.app _ l.edge = T.σ 0 (f.app _ x))
    {y : U _⦋0⦌} (e : SSet.Edge ((f ≫ g).app _ x) y) :
    Nonempty (SSet.Edge.CompStruct (l.map (f ≫ g)) e e) := by
  have h : l.map (f ≫ g) = SSet.Edge.id _ :=
    SSet.Edge.ext ((congrArg (g.app _) hl).trans
      (SSet.σ_naturality_apply g (0 : Fin 1) (f.app _ x)))
  rw [h]
  exact ⟨SSet.Edge.CompStruct.idComp e⟩

omit [CharZero k] in
/-- Over a map that forgets the torsors a rational point carries each frame to itself. -/
theorem nonempty_compStruct_loop {m : ℕ} {Y : Prestack k}
    (s : Over.mk (𝟙 (animatedAlgebras k)) ⟶ Y.obj) {o : PowerTorsor k H m} (g : o ⟶ o)
    (hg : g.base = 𝟙 _)
    {y : Y.points _⦋0⦌}
    (e : SSet.Edge (((powerClassifying k H m).hom ≫ s.left).app _ (ComposableArrows.mk₀ o)) y) :
    Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk g).map ((powerClassifying k H m).hom ≫ s.left))
      e e) :=
  nonempty_compStruct_of_degenerate _ s.left (nerve.edgeMk g)
    (RepresentationSheafSanity.hom_loop g hg) e

open RepresentationSheafSanity in
/-- For a map that forgets the torsors no sheaf is that of the weight one of the multiplicative
group: `-1` would act by `1`. -/
theorem not_isRepresentationSheaf_weightOne {Y : Prestack ℚ}
    (s : Over.mk (𝟙 (animatedAlgebras ℚ)) ⟶ Y.obj) (E : (Prestack.QCoh Y : SSet.{1}) _⦋0⦌) :
    ¬ IsRepresentationSheaf
      (Over.homMk (powerClassifying ℚ (AddMonoidAlgebra ℚ ℤ) 1).hom (Category.comp_id _) ≫ s)
      (characterRepresentation (fun _ => weight 1) fun _ => isGroupLikeElem_weight 1) E := by
  set η := Over.homMk (powerClassifying ℚ (AddMonoidAlgebra ℚ ℤ) 1).hom (Category.comp_id _) ≫ s
  set V := characterRepresentation (k := ℚ) (n := 1) (fun _ => weight 1) fun _ =>
    isGroupLikeElem_weight 1
  intro hE
  obtain ⟨Φ, hΦ, hfree, hchange, -⟩ := LanglandsTheory.isRepresentationSheaf_iff.1 hE
  obtain ⟨p, hp, ⟨q⟩⟩ := exists_torsorFrame η
  let y : (Prestack.dgPoints Y : SSet.{1}) _⦋0⦌ := ⟨(p, algebraVertex (groundSemifree ℚ)), hp⟩
  let e : TorsorFrame η y := ⟨_, q⟩
  let g : e.torsor ⟶ e.torsor := ⟨𝟙 _, fun _ => torusPoint (-1), rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, tupleOf ((Prestack.sectionMap Y E).app _ y) = M := ⟨_, rfl⟩
  have hA : M.alg.1 = (groundSemifree ℚ).1 := by
    rw [← hM]
    exact congrArg (fun σ => (simplexAlgebra σ 0).1)
      (show (moduleFamilyToAlgebra ℚ).app _ ((Prestack.sectionMap Y E).app _ y) = y.1.2 from
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (sectionMap_moduleFamilyToAlgebra E) _) y)
  obtain ⟨c, hc, -⟩ := existsUnique_isScalars e hM
  have hz : ∀ j v, Φ y M hM j e v + Φ y M hM j e v = 0 := fun j v => by
    have h := hchange y M hM j e e g
      (nonempty_compStruct_loop s g rfl q) c hc v
    have hv : V.frameChange g v = (-1 : e.torsor.base) ⊗ₜ[ℚ] v := by
      refine (action_character (k := ℚ) (n := 1) (fun _ => weight 1)
        (fun _ => isGroupLikeElem_weight 1) e.torsor.base g.elem (1 : e.torsor.base) v).trans ?_
      rw [Fin.prod_univ_one]
      congr 1
      exact (congrArg ((1 : ℚ) * ·) (torusPoint_weight (-1) 1)).trans (by simp)
    rw [hv, scalarExtension_tmul, map_neg, map_one, neg_one_smul] at h
    exact eq_neg_iff_add_eq_zero.1 h
  have hcard : M.index.card = 1 := by
    rw [← hM]
    exact congrArg (fun o : ComposableArrows FinPtd.{1} 0 => (o.obj 0).card)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Prestack.sectionMap_comp_toNFin E) (op ⦋0⦌)) y)
  let j : Fin M.index.card := Fin.cast hcard.symm 0
  let b := Module.finBasis ℚ V.carrier
  choose w hw using fun i => QuotientAddGroup.mk_surjective (Φ y M hM j e (b i))
  have hgen := hfree y M hM j e b w hw
  have hrel : ∑ i, algebraMap ℚ ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology (2 : ℚ) •
      (QuotientAddGroup.mk (w i) : (levelModule M j).homology 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hw, map_ofNat, two_smul, hz]
  have h0 : 0 < Module.finrank ℚ V.carrier := (Module.finrank_self ℚ).symm ▸ Nat.one_pos
  obtain ⟨⟨R, hR⟩, ix, obj⟩ := M
  change R = (groundSemifree ℚ).1 at hA
  subst hA
  exact two_ne_zero (coeff_eq_zero _ hgen (fun _ => (2 : ℚ)) hrel ⟨0, h0⟩)

open RepresentationSheafSanity in
/-- **Non-example**: over the constant map to the prestack with two points no object is given by
the weight one of the multiplicative group, so the action matters and not only the dimension. -/
theorem not_isGivenByRepresentation_weightOne
    (F : (sheafFamily (representationPoints.toOperation (spectrum ℚ) (twoPoints ℚ))
      (representationPoints.toAlgebras (spectrum ℚ) (twoPoints ℚ))) _⦋0⦌) :
    ¬ IsGivenByRepresentation (spectrum ℚ) (constantClassifying ℚ (AddMonoidAlgebra ℚ ℤ)) 0
      (characterRepresentation (fun _ => weight 1) fun _ => isGroupLikeElem_weight 1) F := by
  rintro ⟨_, E, hE, -⟩
  rw [powerClassifyingMap_constant] at hE
  exact not_isRepresentationSheaf_weightOne (constantPower ℚ) E hE

/-! ## The dependence on the bundle at the marked point -/

variable (k) in
/-- The sheaf that is the structure sheaf where the value at the marked point is `b`, and zero
elsewhere. -/
def supportObject (b : Bool) :
    (sheafFamily (representationPoints.toOperation (spectrum k) (twoPoints k))
      (representationPoints.toAlgebras (spectrum k) (twoPoints k))) _⦋0⦌ :=
  ⟨wholeVertex 0, lift (wholePartPoints.algebra (spectrum k) (twoPoints k) 0) (markedBool k) ≫
      supportSection k b, by
    refine ⟨?_, fun e _ => isCoCartesianEdge_supportSection b _⟩
    rw [Category.assoc, moduleFamilyProj, comp_lift, supportSection_toAlgebra,
      supportSection_toNFin, comp_lift, lift_fst, partPoints.base]
    refine congrArg (lift _) ?_
    rw [SSet.comp_const, toFinPtd_vertex]
    ext d x
    rfl⟩

/-- **Example**: over the constant map to one of two points the trivial line gives the sheaf that is
the structure sheaf where the bundle at the marked point is that point, and zero elsewhere. -/
theorem isGivenByRepresentation_supportObject :
    IsGivenByRepresentation (spectrum k) (constantClassifying k H) 0
      (RepresentationSheafSanity.characterRepresentation (k := k) (H := H) (n := 0 + 1)
        (fun _ => 1) fun _ => .one) (supportObject k true) := by
  refine ⟨rfl, supportSheaf _ (powerEval (twoPoints k) 0 ≫ whichPoint) true,
    isRepresentationSheaf_supportSheaf
      (RepresentationSheafSanity.isRepresentationSheaf_trivialCharacter _) _ fun o => ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (powerClassifyingMap_eval (constantClassifying k H) (0 : Fin 1)) (op ⦋0⦌))
      (ComposableArrows.mk₀ o)
    exact (congrArg (whichPoint.app (op ⦋0⦌)) h).trans (whichPoint_pointSection true _)
  · have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
    have hb : markedEvaluation (spectrum k) (twoPoints k) 0 ≫
        (Prestack.dgPoints (prestackPower (twoPoints k) (0 + 1))).ι ≫ fst _ _ ≫
          powerEval (twoPoints k) 0 ≫ whichPoint = markedBool k := by
      rw [markedBool, ← markedEvaluation_eval]
      simp only [Category.assoc]
    rw [sectionMap_supportSheaf, ← Category.assoc, comp_lift, markedEvaluation_algebra, hb]
    exact (Category.id_comp (lift (wholePartPoints.algebra (spectrum k) (twoPoints k) 0)
      (markedBool k) ≫ supportSection k true)).symm ▸
        CatTransfer.areNaturallyEquivalentOver_rfl (q := moduleFamilyProj k) _

omit [CharZero k] in
/-- Where the homology of a module vanishes its classes at level zero are zero. -/
theorem mk_eq_zero_of_homologyVanishes [Algebra ℚ k] {M : SemifreeTuple k} {j : Fin M.index.card}
    (h : (M.obj j).toDGModule.HomologyVanishes 0) (w : (levelModule M j).cycles 0) :
    (QuotientAddGroup.mk w : (levelModule M j).homology 0) = 0 := by
  obtain ⟨v, rfl⟩ := LanglandsTheory.exists_levelCycle_eq M j w
  have h0 : (QuotientAddGroup.mk v : (M.obj j).toDGModule.homology 0) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (h v.2)
  exact (LanglandsTheory.levelClass_mk M j v).symm.trans ((congrArg _ h0).trans (map_zero _))

/-- **Non-example**: the sheaf that is zero where the bundle at the marked point is the value of the
constant map, and the structure sheaf elsewhere, is not given by a nonzero representation. -/
theorem not_isGivenByRepresentation_supportObject (V : PowerRepresentation k H (0 + 1))
    [Nontrivial V.carrier] :
    ¬ IsGivenByRepresentation (spectrum k) (constantClassifying k H) 0 V
      (supportObject k false) := by
  rintro ⟨_, E, hV, hE⟩
  obtain ⟨Φ, _, hfree, -⟩ := LanglandsTheory.isRepresentationSheaf_iff.1 hV
  obtain ⟨e⟩ := nonempty_torsorFrame_partVertex (k := k) (H := H)
  replace hE : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (lift (wholePartPoints.algebra (spectrum k) (twoPoints k) 0) (markedBool k) ≫
        supportSection k false)
      (markedEvaluation (spectrum k) (twoPoints k) 0 ≫ Prestack.sectionMap _ E) :=
    (Category.id_comp (lift (wholePartPoints.algebra (spectrum k) (twoPoints k) 0) (markedBool k) ≫
      supportSection k false)) ▸ hE
  have hG : ∀ a, ((tupleOf ((lift (wholePartPoints.algebra (spectrum k) (twoPoints k) 0)
      (markedBool k) ≫ supportSection k false).app (op ⦋0⦌)
        (SSet.yonedaEquiv (partVertex k true)))).obj a).toDGModule.HomologyVanishes 0 := by
    have h : (lift (wholePartPoints.algebra (spectrum k) (twoPoints k) 0) (markedBool k) ≫
        supportSection k false).app (op ⦋0⦌) (SSet.yonedaEquiv (partVertex k true)) =
          (freeSection (fun _ : PEmpty.{u + 1} => 0)).app (op ⦋0⦌)
            ((wholePartPoints.algebra (spectrum k) (twoPoints k) 0).app (op ⦋0⦌)
              (SSet.yonedaEquiv (partVertex k true))) :=
      supportSection_app_of_ne fun h => Bool.false_ne_true
        (h.symm.trans (congrArg ULift.down (whichPoint_markedValue k true)))
    rw [h]
    intro a z _
    obtain rfl : z = 0 := Finsupp.ext fun i => i.elim
    exact zero_mem _
  have key := LanglandsTheory.RepresentationObject.forall_tupleOf_of_areNaturallyEquivalentOver
    (CatTransfer.areNaturallyEquivalentOver_symm (isCoCartesianFibration_moduleFamilyProj k) hE)
    (SSet.yonedaEquiv (partVertex k true))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.sectionMap_comp_toNFin E) (op ⦋0⦌)) _)
    (fun M => M.HomologyVanishes 0) (fun g g' hg hN => hN.of_maps g g' hg) hG
  obtain ⟨y, hy⟩ : ∃ y, (markedEvaluation (spectrum k) (twoPoints k) 0).app (op ⦋0⦌)
    (SSet.yonedaEquiv (partVertex k true)) = y := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, tupleOf ((Prestack.sectionMap _ E).app _ y) = M := ⟨_, rfl⟩
  replace key : ∀ a, (M.obj a).toDGModule.HomologyVanishes 0 := by
    rw [← hM, ← hy]
    exact key
  have hA : M.alg.1 = (groundSemifree k).1 := by
    rw [← hM]
    refine (congrArg (fun σ => (simplexAlgebra σ 0).1)
      (show (moduleFamilyToAlgebra k).app _ ((Prestack.sectionMap _ E).app _ y) = y.1.2 from
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (sectionMap_moduleFamilyToAlgebra E) _) y)).trans
      (congrArg (fun σ => (simplexAlgebra σ 0).1) (a₂ := groundPoint k) ?_)
    rw [← hy]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (markedEvaluation_algebra (spectrum k) 0) (op ⦋0⦌)) _).trans ?_
    refine (SSet.yonedaEquiv_comp (partVertex k true) _).symm.trans ?_
    unfold partVertex
    erw [pullback.lift_snd_assoc, pullback.lift_snd]
    exact SSet.yonedaEquiv.apply_symm_apply _
  have hcard : M.index.card = 1 := by
    rw [← hM]
    exact congrArg (fun o : ComposableArrows FinPtd.{u + 1} 0 => (o.obj 0).card)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Prestack.sectionMap_comp_toNFin E) (op ⦋0⦌)) y)
  let j : Fin M.index.card := Fin.cast hcard.symm 0
  rw [hy] at e
  let b := Module.finBasis k V.carrier
  choose w hw using fun i => QuotientAddGroup.mk_surjective (Φ y M hM j e (b i))
  have hgen := hfree y M hM j e b w hw
  obtain ⟨⟨R, hR⟩, ix, obj⟩ := M
  change R = (groundSemifree k).1 at hA
  subst hA
  refine one_ne_zero (α := k) (RepresentationSheafSanity.coeff_eq_zero _ hgen (fun _ => 1)
    (Finset.sum_eq_zero fun i _ => ?_) ⟨0, Module.finrank_pos⟩)
  rw [mk_eq_zero_of_homologyVanishes (key _), smul_zero]

end NonExample

/-! ## The factors of a power of a group -/

section Factors

/-- The group of one element of `Gᵐ` at an algebra, as an automorphism of the trivial torsor. -/
def torsorAut {H : Type u} [CommRing H] [HopfAlgebra k H] {m : ℕ} (R : CommAlgCat.{u} k)
    (g : Fin m → HopfAlgebra.Points k H R) :
    (⟨R, PUnit.unit⟩ : PowerTorsor k H m) ⟶ ⟨R, PUnit.unit⟩ :=
  ⟨𝟙 R, g, rfl⟩

/-- The element of the factor of a label, read on the classifying prestack of `G`. -/
theorem powerClassifyingProj_elem {H : Type u} [CommRing H] [HopfAlgebra k H] {m : ℕ}
    (R : CommAlgCat.{u} k) (g : Fin m → HopfAlgebra.Points k H R) (i : Fin m) :
    ((powerClassifyingProj i).left.app (op ⦋1⦌) (ComposableArrows.mk₁ (torsorAut R g)) :
      ComposableArrows (ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)))
        1).hom.elem = g i :=
  rfl

/-- On `𝔾ₘ²` the first factor of `(1, -1)` is `1`. -/
theorem powerClassifyingProj_distinguishes :
    ((powerClassifyingProj (k := ℚ) (0 : Fin 2)).left.app (op ⦋1⦌) (ComposableArrows.mk₁
        (torsorAut (CommAlgCat.of ℚ ℚ) ![HopfPoint.gmPoint ℚ 1, HopfPoint.gmPoint ℚ (-1)])) :
      ComposableArrows (ActedFunctor.QuotientPoint (ActedFunctor.point
        (affineGroupFunctor ℚ ℚ[T;T⁻¹]))) 1).hom.elem.1.ofConv (LaurentPolynomial.T 1) = 1 :=
  (congrArg (fun z : HopfAlgebra.Points ℚ ℚ[T;T⁻¹] ℚ => z.1.ofConv (LaurentPolynomial.T 1))
    (powerClassifyingProj_elem (k := ℚ) (CommAlgCat.of ℚ ℚ)
      ![HopfPoint.gmPoint ℚ 1, HopfPoint.gmPoint ℚ (-1)] (0 : Fin 2))).trans
    ((HopfPoint.gmPoint_T ℚ (1 : ℚˣ) 1).trans (by rw [zpow_one, Units.val_one]; rfl))

end Factors

/-! ## Every representation gives an object -/

section Existence

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The group is its first power. -/
def firstPowerIso : affineGroupFunctor k H ≅ powerGroup k H 1 :=
  NatIso.ofComponents
    (fun R => (MulEquiv.funUnique (Fin 1) (HopfAlgebra.Points k H R)).symm.toGrpIso) fun _ => rfl

/-- The factor of a power of a prestack with a given label. -/
def powerFactor (W : Prestack k) {m : ℕ} (i : Fin m) : prestackPower W m ⟶ W :=
  ObjectProperty.homMk (Over.homMk (powerEval W i) ((Category.assoc _ _ _).trans
    ((congrArg (labelPoint i _ ≫ ·) (fibrewisePower.ev_hom _ _)).trans rfl)))

/-- The map to a power, followed by a factor, is that factor of the group with the map. -/
theorem powerClassifyingMap_powerFactor (η : classifyingPoints k H ⟶ BG.obj) {m : ℕ} (i : Fin m) :
    powerClassifyingMap η m ≫ (powerFactor BG i).hom = powerClassifyingProj i ≫ η :=
  Over.OverMorphism.ext (powerClassifyingMap_eval η i)

/-- The factor of the first power is the identification of the group with it. -/
theorem powerClassifyingProj_firstPower :
    powerClassifyingProj (k := k) (H := H) (0 : Fin 1) ≫ ClassicalPrestack.animatedPointsMap
      (ClassicalPrestack.classifyingHom (firstPowerIso k H).hom) = 𝟙 _ := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _
    fun x => ?_))
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq
    (ActedFunctor.QuotientPoint.Hom.ext rfl (funext fun l =>
      congrArg (((show ComposableArrows (PowerTorsor k H 1) d.unop.len from x).map f).elem ·)
        (Subsingleton.elim (α := Fin 1) 0 l)))

/-- A sheaf of `V` on the power gives an object, its pullback along the bundles at the marked
points. -/
theorem exists_isGivenByRepresentation [CharZero k] {n : ℕ} {η : classifyingPoints k H ⟶ BG.obj}
    {V : PowerRepresentation k H (n + 1)}
    {E : (Prestack.QCoh (prestackPower BG (n + 1)) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsRepresentationSheaf (powerClassifyingMap η (n + 1)) V E) :
    ∃ F, IsGivenByRepresentation X η n V F := by
  refine ⟨⟨wholeVertex n, markedEvaluation X BG n ≫ Prestack.sectionMap _ E, ?_, fun e _ => ?_⟩,
    rfl, E, hE, ?_⟩
  · rw [Category.assoc, Prestack.sectionMap_proj, comp_lift, SSet.comp_const, partPoints.base,
      markedEvaluation_algebra]
    refine congrArg (lift _) ?_
    rw [RepresentationFamilyFixtures.toFinPtd_vertex]
    ext d x
    rfl
  · exact Prestack.isCoCartesianEdge_sectionMap E ((markedEvaluation X BG n).app _ e)
  · have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
    exact (Category.id_comp (markedEvaluation X BG n ≫ Prestack.sectionMap _ E)).symm ▸
      CatTransfer.areNaturallyEquivalentOver_rfl (q := moduleFamilyProj k) _

/-- The group is its first power, for the classifying prestacks. -/
theorem isIso_powerClassifyingProj : IsIso (powerClassifyingProj (k := k) (H := H) (0 : Fin 1)) :=
  ⟨_, powerClassifyingProj_firstPower, Over.OverMorphism.ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (ActedFunctor.QuotientPoint.Hom.ext rfl rfl)))⟩

/-- **Example**: on the classifying stack of an affine group every representation gives an
object. -/
theorem exists_isGivenByRepresentation_classifying [CharZero k]
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (V : PowerRepresentation k H 1) : ∃ F, IsGivenByRepresentation X η 0 V F := by
  have := isIso_powerClassifyingProj (k := k) (H := H)
  obtain ⟨E, hE⟩ := RepresentationSheafSanity.exists_isRepresentationSheaf_iff
    (η := powerClassifyingProj 0 ≫ η) ⟨hη.1, hη.2.1, fun W hW hPW =>
      (SSet.isLocalAlong_of_isIso hW (powerClassifyingProj 0)).comp (hη.2.2 W hW hPW)⟩ V
  refine exists_isGivenByRepresentation X (LanglandsTheory.isRepresentationSheaf_underlyingPullback
    (powerFactor BG 0) (E := E) ?_)
  rw [powerClassifyingMap_powerFactor]
  exact (hE E).2 ⟨Iso.refl _⟩

/-- So every representation of an affine group gives an object, over some prestack under the
classifying one. -/
theorem exists_isGivenByRepresentation_one [CharZero k] (V : PowerRepresentation k H 1) :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj) (F : _),
      IsGivenByRepresentation X η 0 V F :=
  have ⟨W, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  ⟨⟨W, hη.1⟩, η, exists_isGivenByRepresentation_classifying X (BG := ⟨W, hη.1⟩) hη V⟩

end Existence

/-! ## Local systems and coinciding points -/

section Values

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The diagonal of a prestack. -/
def powerDiagonal (W : Prestack k) (m : ℕ) : W ⟶ prestackPower W m :=
  ObjectProperty.homMk (fibrewisePower.lift (labelFamily fun _ => 𝟙 W.points)
    (labelFamily_comp _ _ _ fun _ => Category.id_comp _))

/-- Each factor of the diagonal is the identity. -/
theorem powerDiagonal_eval (W : Prestack k) {m : ℕ} (i : Fin m) :
    Prestack.Hom.points (powerDiagonal W m) ≫ powerEval W i = 𝟙 _ :=
  lift_powerEval W _ (labelFamily_comp _ _ _ fun _ => Category.id_comp _) i

/-- The diagonal of the prestack is that of the group. -/
theorem powerClassifying_diagonal (η : classifyingPoints k H ⟶ BG.obj) (m : ℕ) :
    (powerClassifyingProj 0 ≫ η) ≫ (powerDiagonal BG m).hom =
      LanglandsTheory.powerRelabel k H (fun _ : Fin m => (0 : Fin 1)) ≫ powerClassifyingMap η m := by
  refine power_hom_ext BG fun i => ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (powerClassifyingMap_eval η i))).symm)
  exact (congrArg (_ ≫ ·) (powerDiagonal_eval BG i)).trans (Category.comp_id _)

/-- Points of a power with the same dg algebra and the same factors are equal. -/
theorem dgPower_hom_ext {W : Prestack k} {m : ℕ} {K : SSet.{u + 1}}
    {a b : K ⟶ (Prestack.dgPoints (prestackPower W m) : SSet.{u + 1})}
    (h : a ≫ Prestack.dgPoints.algebra _ = b ≫ Prestack.dgPoints.algebra _)
    (hi : ∀ i, a ≫ (Prestack.dgPoints (prestackPower W m)).ι ≫ fst _ _ ≫ powerEval W i =
      b ≫ (Prestack.dgPoints (prestackPower W m)).ι ≫ fst _ _ ≫ powerEval W i) : a = b := by
  have hp : ∀ c : K ⟶ (Prestack.dgPoints (prestackPower W m) : SSet.{u + 1}),
      (c ≫ (Prestack.dgPoints (prestackPower W m)).ι ≫ fst _ _) ≫ (prestackPower W m).proj =
        c ≫ Prestack.dgPoints.algebra _ ≫ toAnimated k := fun c => by
    ext d x
    exact (c.app d x).2
  have key := power_hom_ext W (T := Over.mk (a ≫ Prestack.dgPoints.algebra _ ≫ toAnimated k))
    (f := Over.homMk (a ≫ (Prestack.dgPoints (prestackPower W m)).ι ≫ fst _ _) (hp a))
    (g := Over.homMk (b ≫ (Prestack.dgPoints (prestackPower W m)).ι ≫ fst _ _)
      ((hp b).trans (congrArg (· ≫ toAnimated k) h).symm)) fun i => by
        simpa only [Over.homMk_left, Category.assoc] using hi i
  rw [← cancel_mono (Prestack.dgPoints (prestackPower W m)).ι]
  exact CartesianMonoidalCategory.hom_ext _ _
    (congrArg (fun f : Over.mk _ ⟶ (prestackPower W m).obj => f.left) key) h

variable [CharZero k] {X} {η : classifyingPoints k H ⟶ BG.obj} {n : ℕ}
  {V : PowerRepresentation k H (n + 1)}
  {F : (sheafFamily (representationPoints.toOperation X BG)
    (representationPoints.toAlgebras X BG)) _⦋0⦌} {K : SSet.{u + 1}}

/-- Over the family `p` the object is a sheaf of the representation `W`, at the points `y`. -/
def IsSheafAlong (F : (sheafFamily (representationPoints.toOperation X BG)
      (representationPoints.toAlgebras X BG)) _⦋0⦌) (p : K ⟶ wholePartPoints X BG n)
    {Y : Prestack k} {m : ℕ} (η : powerClassifying k H m ⟶ Y.obj) (W : PowerRepresentation k H m)
    (y : K ⟶ (Prestack.dgPoints Y : SSet.{u + 1})) : Prop :=
  ∃ (c : F.1 = wholeVertex n) (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌),
    IsRepresentationSheaf η W E ∧ AreNaturallyEquivalentOver (moduleFamilyProj k)
      (p ≫ eqToHom (congrArg (partPoints _) c.symm) ≫ F.2.1) (y ≫ Prestack.sectionMap _ E)

/-- **Local systems**: the object given by `V` restricts to a map `g` from the de Rham prestack of
`X`, over a family of tuples, as a sheaf of `V` at the values of `g` at the marked points. -/
theorem exists_localSystem_values (hF : IsGivenByRepresentation X η n V F)
    (g : schemeDeRham X ⟶ BG) (p : K ⟶ wholePartPoints X BG n) (t : K ⟶ (operationTuples X).left)
    (h : p ≫ wholePartPoints.point X BG n =
      t ≫ LanglandsTheory.RepresentationObject.neighbourhoodRestriction g) :
    ∃ y : K ⟶ (Prestack.dgPoints (prestackPower BG (n + 1)) : SSet.{u + 1}),
      (∀ i, y ≫ Prestack.dgPoints.point _ ≫ powerEval BG i =
        p ≫ pointMark X BG n i ≫ operationIncidencePoint X ≫ Prestack.Hom.points g) ∧
      IsSheafAlong F p (powerClassifyingMap η (n + 1)) V y := by
  obtain ⟨c, E, hE, hFE⟩ := hF
  refine ⟨p ≫ markedEvaluation X BG n, fun i => ?_, c, E, hE, ?_⟩
  · rw [Category.assoc]
    exact markedEvaluation_neighbourhoodRestriction X g p t h i
  · rw [Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left p hFE

/-- `W` is the representation of `G` on `V` through the diagonal. -/
def IsThroughDiagonal {m : ℕ} (V : PowerRepresentation k H m) (W : PowerRepresentation k H 1) :
    Prop :=
  ∃ θ : W.carrier ≃ₗ[k] V.carrier, ∀ (R : CommAlgCat.{u} k)
    (g : Fin 1 → HopfAlgebra.Points k H R) w, V.action R (fun _ => g 0) (1 ⊗ₜ[k] θ w) =
      θ.toLinearMap.lTensor R (W.action R g (1 ⊗ₜ[k] w))

/-- **Where the marked points coincide** the object given by `V` is a sheaf, at the value at the
common point, of the representation of `G` on `V` through the diagonal. -/
theorem exists_diagonal_values (hF : IsGivenByRepresentation X η n V F)
    {W : PowerRepresentation k H 1} (hW : IsThroughDiagonal V W) (p : K ⟶ wholePartPoints X BG n)
    (h : ∀ i, p ≫ pointMark X BG n i = p ≫ pointMark X BG n 0) :
    ∃ y : K ⟶ (Prestack.dgPoints BG : SSet.{u + 1}),
      y ≫ Prestack.dgPoints.point BG = p ≫ markedFactor X n 0 ∧
      IsSheafAlong F p (powerClassifyingProj 0 ≫ η) W y := by
  obtain ⟨θ, hθ⟩ := hW
  obtain ⟨c, E, hE, hFE⟩ := hF
  let y : K ⟶ (Prestack.dgPoints BG : SSet.{u + 1}) :=
    toDgPoints (p ≫ markedFactor X n 0) (p ≫ wholePartPoints.algebra X BG n) (by
      rw [markedFactor, markedEvaluation_eval, Category.assoc, markedValue_proj]
      exact (Category.assoc _ _ _).symm)
  have hy₁ : y ≫ (Prestack.dgPoints BG).ι ≫ fst _ _ = p ≫ markedFactor X n 0 :=
    (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)
  have hy₂ : y ≫ Prestack.dgPoints.algebra BG = p ≫ wholePartPoints.algebra X BG n :=
    (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)
  refine ⟨y, hy₁, c, (Prestack.underlyingPullback (powerDiagonal BG (n + 1))).app _ E, ?_, ?_⟩
  · refine LanglandsTheory.isRepresentationSheaf_underlyingPullback _ ?_
    rw [powerClassifying_diagonal]
    exact LanglandsTheory.isRepresentationSheaf_relabel _ hE θ hθ
  · have hy : p ≫ markedEvaluation X BG n =
        y ≫ Prestack.dgPointsMap (powerDiagonal BG (n + 1)) := by
      refine dgPower_hom_ext ?_ fun i => ?_
      · rw [Category.assoc, markedEvaluation_algebra, Category.assoc, Prestack.dgPointsMap_algebra,
          hy₂]
      · have hd : Prestack.dgPointsMap (powerDiagonal BG (n + 1)) ≫
            (Prestack.dgPoints (prestackPower BG (n + 1))).ι ≫ fst _ _ ≫ powerEval BG i =
              (Prestack.dgPoints BG).ι ≫ fst _ _ := by
          rw [Prestack.dgPointsMap, SSet.Subcomplex.lift_ι_assoc, Category.assoc,
            whiskerRight_fst_assoc, powerDiagonal_eval, Category.comp_id]
        rw [Category.assoc, Category.assoc, hd, hy₁]
        exact markedEvaluation_congr X p i 0 (h i)
    have h' := CatTransfer.areNaturallyEquivalentOver_comp_left p hFE
    rw [← Category.assoc p (markedEvaluation X BG n), hy, Category.assoc] at h'
    exact h'

open RepresentationSheafSanity in
/-- The object given by one character for each marked point is, where these coincide, a sheaf of the
product of the characters. -/
theorem exists_diagonal_values_character {x : Fin (n + 1) → H} {hx : ∀ i, IsGroupLikeElem k (x i)}
    (hF : IsGivenByRepresentation X η n (characterRepresentation x hx) F)
    (p : K ⟶ wholePartPoints X BG n)
    (h : ∀ i, p ≫ pointMark X BG n i = p ≫ pointMark X BG n 0) :
    ∃ y : K ⟶ (Prestack.dgPoints BG : SSet.{u + 1}),
      y ≫ Prestack.dgPoints.point BG = p ≫ markedFactor X n 0 ∧
      IsSheafAlong F p (powerClassifyingProj (0 : Fin 1) ≫ η)
        (characterRepresentation (fun _ => ∏ i, x i) fun _ =>
          Finset.prod_induction x (IsGroupLikeElem k) (fun _ _ => .mul) .one fun i _ => hx i) y :=
  exists_diagonal_values hF ⟨LinearEquiv.refl k k, fun R g v => by
    refine (action_character x hx R (fun _ => g 0) 1 v).trans (Eq.trans ?_
      (congrArg (LinearMap.lTensor R _) (action_character _ _ R g 1 v)).symm)
    rw [Fin.prod_univ_one, map_prod]
    rfl⟩ p h

end Values

/-! ## Labels and factors in order -/

section Order

/-- A family has its member at each label, and the factor of the evaluation with a label is the
bundle at the marked point with that label. -/
theorem markedEvaluation_labels :
    (∀ {m : ℕ} {T Y : SSet.{u + 1}} (f : Fin m → (T ⟶ Y)) (i : Fin m),
        labelPoint i T ≫ labelFamily f = f i) ∧
      ∀ (n : ℕ) (i : Fin (n + 1)), markedFactor X (BG := BG) n i = markedValue X BG n i :=
  ⟨labelPoint_labelFamily, fun n i => markedEvaluation_eval X n i⟩

/-- The factor with a label of the element `(1, -1)` of `𝔾ₘ²`. -/
def torusFactor (i : Fin 2) : ℚ :=
  ((powerClassifyingProj (k := ℚ) i).left.app (op ⦋1⦌) (ComposableArrows.mk₁
      (torsorAut (CommAlgCat.of ℚ ℚ) ![HopfPoint.gmPoint ℚ 1, HopfPoint.gmPoint ℚ (-1)])) :
    ComposableArrows (ActedFunctor.QuotientPoint (ActedFunctor.point
      (affineGroupFunctor ℚ ℚ[T;T⁻¹]))) 1).hom.elem.1.ofConv (LaurentPolynomial.T 1)

/-- On `𝔾ₘ²` the first factor of `(1, -1)` is `1`, and a sheaf of `V` along the map to the power
with these factors gives an object. -/
theorem exists_isGivenByRepresentation_factors [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] (η : classifyingPoints k H ⟶ BG.obj) :
    torusFactor 0 = 1 ∧
      ∀ {n : ℕ} (g : powerClassifying k H (n + 1) ⟶ (prestackPower BG (n + 1)).obj)
        (_ : ∀ i, g.left ≫ powerEval BG i = (powerClassifyingProj i ≫ η).left)
        {V : PowerRepresentation k H (n + 1)}
        {E : (Prestack.QCoh (prestackPower BG (n + 1)) : SSet.{u + 1}) _⦋0⦌}
        (_ : IsRepresentationSheaf g V E), ∃ F, IsGivenByRepresentation X η n V F :=
  ⟨powerClassifyingProj_distinguishes, fun g hg V E hE =>
    exists_isGivenByRepresentation X (by
      rwa [← power_hom_ext BG fun i => (hg i).trans (powerClassifyingMap_eval η i).symm])⟩

end Order

end

end LanglandsStatement.RepresentationObjectSanity
