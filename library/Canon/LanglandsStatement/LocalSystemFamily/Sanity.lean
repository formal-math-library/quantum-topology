import Canon.DerivedGeometry.QCoh.Sanity
import Canon.InfinityCat.CorrespondenceFibre.Sanity
import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.LanglandsStatement.LocalSystemFamily
import Canon.LanglandsStatement.LocalSystemPoints.Restriction.Sanity
import Canon.LanglandsStatement.SpectralFamily.Sanity
import Canon.Lemmas.DerivedGeometry.DG.ZeroFamily
import Canon.Lemmas.SatakeTheory.HeckeAction.ScalarObjects
import Canon.Lemmas.SatakeTheory.HeckeAction.ScalarsMonoidal
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadBases
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.KeptEdges

/-!
# Tests for the maps of the family of sheaves on spectral spaces

* Keeping colours or scalars takes free modules to free modules, with the degrees of the images of
  the points, and respects the images along operations.
* The kept modules of a sheaf are those at the same maps of the neighbourhoods.  Over a Hecke colour
  and the module the kept colour and the sheaf on local systems are an equivalence to the product.
* For a point and two values some sheaf over a Hecke colour and the module has colours with
  different modules at the two constant maps of the neighbourhood.
* Keeping the scalars lies over keeping the scalar positions of the operators, and takes zero
  modules to zero modules over every chain.  There is only one such restriction.  The scalars are a
  symmetric monoidal infinity-category, over one colour that of the sheaves on the point.
* The sheaves on the local systems are equivalent to the fibre over the module without labels.  The
  image of a sheaf has its values at the points over the identity.  On the local systems on a point
  with two values a sheaf that reads the value has in its image different modules at two points with
  one dg algebra, and its image is not that of a constant sheaf.
-/

namespace LanglandsStatement.LocalSystemFamilySanity

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
open RepresentationFamilyFixtures SpectralFamilySanity CentralTwistFixtures

noncomputable section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Restriction to kept colours takes free modules to free modules, whose degrees are read at the
images of the points. -/
theorem keep_casesObject {O O' : Type (u + 1)} [Category.{0} O] [Category.{0} O']
    {π : O ⥤ FinPtd.{u + 1}} {π' : O' ⥤ FinPtd.{u + 1}} {Φ : O ⥤ O'}
    (ι : PositionEmbedding Φ π π') {V V' : SSet.{u + 1}} {ω : V ⟶ nerve (Operation π)}
    {β : V ⟶ DGAlgebra k} {ω' : V' ⟶ nerve (Operation π')} {β' : V' ⟶ DGAlgebra k}
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ V)
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ : ComposableArrows O 0)
    (c : partPoints ω σ ⟶ boolSet.{u}) :
    (correspondenceFamily.keep ι (moduleFamilyProj k) α hω hβ).app _ (casesObject ω β σ c) =
      casesObject ω' β' (σ ⋙ Φ) (partPoints.keep ι α hω σ ≫ c) := by
  refine CorrespondenceSimplex.ext ω' β' (moduleFamilyProj k) rfl ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  change partPoints.keep ι α hω σ ≫ lift (pullback.snd _ _ ≫ β) c ≫ casesSection k =
    lift (pullback.snd _ _ ≫ β') (partPoints.keep ι α hω σ ≫ c) ≫ casesSection k
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ casesSection k) ?_)
  refine (comp_lift _ _ _).trans (congrArg (lift · _) ?_)
  have h := congrArg (· ≫ fst _ _) (partPoints.keep_base ι α hω hβ σ)
  rwa [Category.assoc, partPoints.base, lift_fst, partPoints.base, lift_fst] at h

/-- Keeping the colours takes free modules to free modules. -/
theorem keepColours_freeObject (σ : ComposableArrows HeckeActionOperad.{u + 1} 0) (b : Bool) :
    (spectralFamily.keepColours X W).app _ (freeObject X W σ b) =
      casesObject _ _ (σ ⋙ algebraPart) (SSet.const ⟨b⟩) :=
  (keep_casesObject _ _ _ _ σ _).trans (congrArg (casesObject _ _ _) (SSet.comp_const _ _))

/-- Keeping the scalars takes free modules to free modules. -/
theorem keepScalars_freeObject (σ : ComposableArrows HeckeActionOperad.{u + 1} 0) (b : Bool) :
    (spectralFamily.keepScalars X W).app _ (freeObject X W σ b) =
      casesObject _ _ (σ ⋙ scalarPart) (SSet.const ⟨b⟩) :=
  (keep_casesObject _ _ _ _ σ _).trans (congrArg (casesObject _ _ _) (SSet.comp_const _ _))

/-- The image of an object along an operation has as colours the image of its colours. -/
theorem isCoCartesianEdge_keepColours {e : (spectralFamily X W) _⦋1⦌}
    (he : IsCoCartesianEdge (spectralFamily.proj X W) e) :
    IsCoCartesianEdge (representationFamily.proj X W) ((spectralFamily.keepColours X W).app _ e) :=
  SatakeTheory.isCoCartesianEdge_spectralFamily_keepColours X W e he

section Values

omit [CharZero k] in
/-- On `Spec k` every point counts at the outputs of a Hecke colour with the module. -/
theorem slotSupports_heckeObject (s : Slot (heckeObject.{u + 1} 0)) {R : CommAlgCat.{u} k}
    (y : Fin s.labels → (testScheme R ⟶ spectrum k)) (z : testScheme R ⟶ spectrum k) :
    slotSupports (spectrum k) s y z := by
  rcases s with a | i | _
  · exact ⟨rfl, fun _ => ⟨(0 : Fin 1), by
      rw [Category.id_comp, Over.mkIdTerminal.hom_ext z (y (0 : Fin 1))]⟩⟩
  · exact Fin.elim0 i
  · trivial

/-- Tuples of points of `Spec k` with the one point. -/
def onePair :
    (heckeTupleFunctor (spectrum k)).Elements ⥤ (heckePairFunctor (spectrum k)).Elements where
  obj e := ⟨e.1, ⟨(e.2.down, Over.mkIdTerminal.from _)⟩⟩
  map f := ⟨f.1, congrArg ULift.up (Prod.ext (congrArg ULift.down f.2)
    (Over.mkIdTerminal.hom_ext _ _))⟩

variable (k) in
/-- The points of the spectral spaces of `Spec k` over one Hecke colour and the module. -/
abbrev heckePoints (W : Prestack k) : SSet.{u + 1} :=
  partPoints (pullback.fst (localSystemPoints.toAlgebras (spectrum k) W) (toAnimated k) ≫
    localSystemPoints.toOperation (spectrum k) W) (ComposableArrows.mk₀ (heckeObject.{u + 1} 0))

variable (k) in
/-- Their tuples. -/
abbrev heckePoints.tuple (W : Prestack k) : heckePoints k W ⟶ (heckeTuples (spectrum k)).left :=
  pullback.snd _ _ ≫ pullback.fst _ _ ≫ (localSystemPoints (spectrum k) W).hom

omit [CharZero k] in
/-- The one point of `Spec k` counts at every one of them. -/
theorem heckePoints.supports (W : Prestack k) {d : SimplexCategoryᵒᵖ} (m : (heckePoints k W).obj d)
    (i : Fin (d.unop.len + 1)) : heckeSupportProperty (spectrum k) (onePair.obj
      (((heckePoints.tuple k W ≫ pullback.snd _ _).app d m : ComposableArrows _ _).obj i)) := by
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 0 := ComposableArrows.mk₀ (heckeObject 0)
  let p := ((pullback.fst (nerveMap (SubOperation.toOperation σ)) _).app d m :
    ComposableArrows (SubOperation HeckeActionOperad.toFinPtd σ) _).obj i
  have h₁ : (((heckePoints.tuple k W ≫ (heckeTuples (spectrum k)).hom ≫ fst _ _).app d m :
      ComposableArrows HeckeOperation _).obj i) = (SubOperation.toOperation σ).obj p :=
    (congrArg (fun c : ComposableArrows HeckeOperation _ => c.obj i) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := nerveMap (SubOperation.toOperation σ))
        (g := pullback.fst (localSystemPoints.toAlgebras (spectrum k) W) (toAnimated k) ≫
          localSystemPoints.toOperation (spectrum k) W)) d) m)).symm
  have h₂ := congrArg (fun c : ComposableArrows (HeckeOperationWithAlgebra k) _ => (c.obj i).1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedHeckeChains (k := k))
      (g := nerveMap (CategoryOfElements.π (heckeTupleFunctor (spectrum k))))) d)
        ((heckePoints.tuple k W).app d m))
  have key (e : (heckeTupleFunctor (spectrum k)).Elements)
      (he : e.1.1 = (SubOperation.toOperation σ).obj p) :
      heckeSupportProperty (spectrum k) (onePair.obj e) := by
    obtain ⟨⟨ρ, R⟩, y⟩ := e
    obtain rfl : ρ = _ := he
    exact slotSupports_heckeObject _ _ _
  exact key _ (h₂.symm.trans h₁)

omit [CharZero k] in
/-- The one point of `Spec k`, as a support of their tuples. -/
theorem heckePoints.exists_support (W : Prestack k) :
    ∃ ν : heckePoints k W ⟶ (heckeSupport (spectrum k)).left,
      ν ≫ (heckeSupport (spectrum k)).hom = heckePoints.tuple k W := by
  let t := heckePoints.tuple k W
  let T := t ≫ pullback.snd _ _
  let c : heckePoints k W ⟶ nerve (heckeSupportProperty (spectrum k)).FullSubcategory :=
    { app := fun d => ↾fun m => (heckeSupportProperty _).lift (T.app d m ⋙ onePair)
        (heckePoints.supports W m)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun m => by
        have e := NatTrans.naturality_apply T θ m
        change (heckeSupportProperty _).lift (T.app d' (_ : (heckePoints k W).obj d') ⋙ onePair) _ =
          (heckeSupportProperty _).lift ((nerve _).map θ (T.app d m) ⋙ onePair) _
        congr 1
        exact congrArg (· ⋙ onePair) e }
  have hT : T ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor (spectrum k))) =
      (t ≫ (heckeTuples (spectrum k)).hom) ≫ reducedHeckeChains :=
    (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) pullback.condition.symm).trans
      (Category.assoc _ _ _).symm)
  refine ⟨pullback.lift (t ≫ (heckeTuples (spectrum k)).hom) c hT.symm, pullback.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))

/-- Evaluation at a family of points. -/
theorem lift_evalMap_app {S M : SSet.{u}} {N V : Over S} (f : M ⟶ (mappingFibration N V).left)
    (z : M ⟶ N.left) (h : f ≫ (mappingFibration N V).hom = z ≫ N.hom) {n : SimplexCategoryᵒᵖ}
    (m : M.obj n) :
    ∃ hz, (mappingFibration.evalMap N V).app n ((pullback.lift f z h).app n m) =
      mappingFibration.evalSimplex (f.app n m) (SSet.yonedaEquiv.symm (z.app n m)) hz := by
  have h₁ : mappingFibration.pairLeft ((pullback.lift f z h).app n m) = f.app n m :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst f z h) n) m
  have h₂ : mappingFibration.pairRight ((pullback.lift f z h).app n m) =
      SSet.yonedaEquiv.symm (z.app n m) := congrArg SSet.yonedaEquiv.symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd f z h) n) m)
  exact ⟨h₂ ▸ h₁ ▸ mappingFibration.pairRight_hom _, mappingFibration.evalSimplex_congr
    (h := mappingFibration.pairRight_hom _) h₁ h₂⟩

variable (k) in
/-- The points over the colour among those over the colour and the module. -/
abbrev keptPoints : wholePartPoints (spectrum k) W 0 ⟶ heckePoints k W :=
  partPoints.keep algebraEmbedding (spectralFamily.colourPoints (spectrum k) W)
    (spectralFamily.colourPoints_toOperation (spectrum k) W)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} 0))

/-- The one of two points that a map of a formal neighbourhood takes at a support. -/
abbrev valueAt (x : MappingSimplex (operationIncidence (spectrum k))
      ((Over.pullback (operationTuples.toAlgebras (spectrum k))).obj (twoPoints k).obj) (op ⦋0⦌))
    (z : Δ[0] ⟶ (operationIncidence (spectrum k)).left)
    (hz : z ≫ (operationIncidence (spectrum k)).hom = x.base) : boolSet.{u} _⦋0⦌ :=
  whichPoint.app _ ((pullback.fst (twoPoints k).obj.hom
    (operationTuples.toAlgebras (spectrum k))).app _ (mappingFibration.evalSimplex x z hz))

open RepresentationRestrictionSanity in
omit [CharZero k] in
/-- A map of the points over the colour and the module to two points gives at every point over the
colour a value of its map to the two points. -/
theorem exists_keptPoints_comp :
    ∃ c : heckePoints k (twoPoints k) ⟶ boolSet.{u}, ∀ y, ∃ z hz,
      (keptPoints k (twoPoints k) ≫ c).app (op ⦋0⦌) y =
        valueAt ((wholePartPoints.point (spectrum k) (twoPoints k) 0).app _ y) z hz := by
  obtain ⟨ν, hν⟩ := heckePoints.exists_support (twoPoints k)
  let f : heckePoints k (twoPoints k) ⟶ (localSystemPoints (spectrum k) (twoPoints k)).left :=
    pullback.snd _ _ ≫ pullback.fst _ _
  have hf : f ≫ (localSystemPoints (spectrum k) (twoPoints k)).hom =
      ν ≫ (heckeSupport (spectrum k)).hom := (Category.assoc _ _ _).trans hν.symm
  refine ⟨pullback.lift f ν hf ≫ mappingFibration.evalMap _ _ ≫ pullback.fst _ _ ≫ whichPoint,
    fun y => ?_⟩
  let κ : wholePartPoints (spectrum k) (twoPoints k) 0 ⟶
      pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
        (representationPoints.toOperation (spectrum k) (twoPoints k)) :=
    partPoints.toKept algebraEmbedding (ComposableArrows.mk₀ (heckeObject.{u + 1} 0)) ≫
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
        (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hκ : keptPoints k (twoPoints k) ≫ f =
      κ ≫ representationPointsToLocalSystemPoints (spectrum k) (twoPoints k) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
      (partPoints.keep_snd _ _ _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)))
  have hκ' : κ ≫ pullback.snd _ _ = wholePartPoints.point (spectrum k) (twoPoints k) 0 :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))
  let s := SSet.yonedaEquiv.symm (ν.app _ ((keptPoints k (twoPoints k)).app _ y))
  let t := SSet.yonedaEquiv.symm ((keptPointTuple (spectrum k) (twoPoints k)).app _ (κ.app _ y))
  have hst : s ≫ (heckeSupport (spectrum k)).hom = t ≫ colourTuples.toHecke (spectrum k) := by
    have e : keptPoints k (twoPoints k) ≫ ν ≫ (heckeSupport (spectrum k)).hom =
        κ ≫ keptPointTuple (spectrum k) (twoPoints k) ≫ colourTuples.toHecke (spectrum k) := by
      rw [← hf, reassoc_of% hκ, representationPointsToLocalSystemPoints_hom]
    exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) y)).trans
        (SSet.yonedaEquiv_symm_comp ((keptPointTuple _ _).app _ (κ.app _ y)) _).symm)
  let z := pullback.lift s t hst ≫ (heckeSupportToColourSupport (spectrum k)).left
  have hz₁ : z ≫ (colourSupport (spectrum k)).hom = t :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Over.w (heckeSupportToColourSupport (spectrum k)))).trans (pullback.lift_snd _ _ _))
  have hz₂ : z ≫ toHeckeSupport (spectrum k) = s :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (heckeSupportToColourSupport_comp (spectrum k))).trans (pullback.lift_fst _ _ _))
  obtain ⟨_, hz, e⟩ := eval_image (spectrum k) (twoPoints k) (κ.app _ y) z hz₁
  obtain ⟨_, h₁⟩ := lift_evalMap_app f ν hf ((keptPoints k (twoPoints k)).app _ y)
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app hκ' (op ⦋0⦌)) y
  have hx : f.app _ ((keptPoints k (twoPoints k)).app _ y) =
      (representationPointsToLocalSystemPoints (spectrum k) (twoPoints k)).app _ (κ.app _ y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hκ (op ⦋0⦌)) y
  refine ⟨z ≫ (colourSupportToOperationIncidence (spectrum k)).left,
    hz.trans (congrArg MappingSimplex.base hp), congrArg (whichPoint.app (op ⦋0⦌))
      ((congrArg (_ : _ → _) h₁).trans ?_)⟩
  refine (congrArg (_ : _ → _) (mappingFibration.evalSimplex_congr hx hz₂.symm)).trans
    (e.trans (congrArg (_ : _ → _) (mappingFibration.evalSimplex_congr hp rfl)))

/-- A representation over one Hecke colour has these modules. -/
abbrev HasModules (G : (representationFamily (spectrum k) (twoPoints k)) _⦋0⦌)
    (s : wholePartPoints (spectrum k) (twoPoints k) 0 ⟶ moduleFamily k) : Prop :=
  ∃ hs, G = ⟨wholeVertex 0, s, hs⟩

/-- **The kept modules are read at the maps**: some sheaf over one Hecke colour and the module has
colours with different modules at the two constant maps of the neighbourhood of a point. -/
theorem exists_keepColours_ne : ∃ F s,
    HasModules ((spectralFamily.keepColours (spectrum k) (twoPoints k)).app _ F) s ∧
      s.app _ (SSet.yonedaEquiv (partVertex k false)) ≠
        s.app _ (SSet.yonedaEquiv (partVertex k true)) := by
  have key (b : Bool) {x : MappingSimplex (operationIncidence (spectrum k))
      ((Over.pullback (operationTuples.toAlgebras (spectrum k))).obj (twoPoints k).obj) (op ⦋0⦌)}
      (hx : x = constantPoint (operationIncidence (spectrum k))
        (operationTuples.toAlgebras (spectrum k)) (tupleVertex k) b) (z hz) :
      valueAt x z hz = ⟨b⟩ := by
    subst hx
    exact (congrArg (whichPoint.app (op ⦋0⦌)) (evalSimplex_constantPoint _ _ _ z hz b)).trans
      (whichPoint_pointSection b _)
  obtain ⟨c, hc⟩ := exists_keptPoints_comp (k := k)
  have hb (b : Bool) : (keptPoints k (twoPoints k) ≫ c).app _
      (SSet.yonedaEquiv (partVertex k b)) = ⟨b⟩ := by
    obtain ⟨z, hz, e⟩ := hc (SSet.yonedaEquiv (partVertex k b))
    have hp : (wholePartPoints.point (spectrum k) (twoPoints k) 0).app _
        (SSet.yonedaEquiv (partVertex k b)) = constantPoint (operationIncidence (spectrum k))
          (operationTuples.toAlgebras (spectrum k)) (tupleVertex k) b := by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
        (Equiv.apply_symm_apply _ _))
      unfold partVertex
      erw [pullback.lift_snd_assoc, pullback.lift_fst]
      rfl
    exact e.trans (key b hp z hz)
  refine ⟨casesObject _ _ (ComposableArrows.mk₀ (heckeObject 0)) c, _,
    ⟨_, keep_casesObject _ _ _ _ _ c⟩, fun h => ?_⟩
  exact Bool.false_ne_true (congrArg ULift.down
    ((hb false).symm.trans ((casesSection_separates h).trans (hb true))))

end Values

omit [CharZero k] in
/-- The scalars of an object lie over the scalar positions of its operators, and likewise for maps
over an operation. -/
theorem keepScalars_proj :
    spectralFamily.keepScalars X W ≫ scalarFamily.proj k =
      spectralFamily.proj X W ≫ nerveMap scalarPart :=
  spectralFamily.keepScalars_proj X W

/-- **The scalars are complexes with their tensor product**: keeping them goes, over the scalar
positions, to a symmetric monoidal infinity-category whose underlying one is that of the sheaves on
the point. -/
theorem keepScalars_target :
    spectralFamily.keepScalars X W ≫ scalarFamily.proj k =
        spectralFamily.proj X W ≫ nerveMap scalarPart ∧
      IsSymmetricMonoidal (scalarFamily.proj k) ∧
      ∃ F : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ underlying (scalarFamily.proj k),
        IsEquivalence F :=
  ⟨spectralFamily.keepScalars_proj X W, SatakeTheory.isSymmetricMonoidal_scalarFamily k,
    SatakeTheory.exists_isEquivalence_scalars k⟩

/-- The image of an object along an operation has as scalars the image of its scalars. -/
theorem isCoCartesianEdge_keepScalars {e : (spectralFamily X W) _⦋1⦌}
    (he : IsCoCartesianEdge (spectralFamily.proj X W) e) :
    IsCoCartesianEdge (scalarFamily.proj k) ((spectralFamily.keepScalars X W).app _ e) :=
  have := quasicategory_dgAlgebra k
  SatakeTheory.isCoCartesianEdge_keep scalarEmbedding
    (LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W)
    (LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W)
    LanglandsTheory.leftFibrations_scalarPairs (SatakeTheory.liftsAlongOutputs_scalars k)
    (isCoCartesianFibration_moduleFamilyProj k)
    (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily
      (isCoCartesianFamily_moduleFamilyProj k))
    _ _ _ he

omit [CharZero k] in
/-- The scalars of zero modules are zero modules, over every chain of operations. -/
theorem zeroFamily_keepScalars :
    zeroFamily _ _ ≫ spectralFamily.keepScalars X W = nerveMap scalarPart ≫ zeroFamily _ _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CorrespondenceSimplex.ext _ _ (moduleFamilyProj k) rfl ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ zeroTuples k)
    (partPoints.keep_base scalarEmbedding (spectralFamily.scalarColourPoints X W)
      (spectralFamily.scalarColourPoints_toOperation X W) (pullback.lift_snd _ _ _) σ))

/-- Where nothing counts a point of the mapping object is its base. -/
theorem hom_ext_of_noSupport {S T P : SSet.{u}} {b : T ⟶ S} {N V : Over S}
    (h : ∀ (e : S _⦋1⦌) (t : T _⦋0⦌) (z : N.left _⦋0⦌), vertexOf e (0 : Fin 2) = b.app _ t →
      vertexOf e (1 : Fin 2) = N.hom.app _ z → False)
    {f g : P ⟶ (mappingFibration N V).left} (τ : P ⟶ T)
    (hf : f ≫ (mappingFibration N V).hom = τ ≫ b) (hg : g ≫ (mappingFibration N V).hom = τ ≫ b) :
    f = g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have hb (f : P ⟶ (mappingFibration N V).left) (hf : f ≫ (mappingFibration N V).hom = τ ≫ b) :
      MappingSimplex.base (f.app d x) = SSet.yonedaEquiv.symm (b.app d (τ.app d x)) :=
    SSet.yonedaEquiv.injective ((ConcreteCategory.congr_hom (NatTrans.congr_app hf d) x).trans
      (Equiv.apply_symm_apply _ _).symm)
  have key (y z : MappingSimplex N V d)
      (hy : y.base = SSet.yonedaEquiv.symm (b.app d (τ.app d x))) (hz : z.base = y.base) :
      y = z := by
    obtain ⟨_, v⟩ := y
    obtain ⟨_, w⟩ := z
    obtain rfl : _ = _ := hz
    obtain rfl : _ = _ := hy
    exact congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (NatTrans.ext (funext fun m =>
      ConcreteCategory.hom_ext _ _ fun w =>
        ((mappingFibration.isEmpty_arrowsOut b h (τ.app d x) m).false w).elim)))
  exact key _ _ (hb f hf) ((hb g hg).trans (hb f hf).symm)

omit [CharZero k] in
/-- A tuple over an operation with a scalar output is unique. -/
theorem subsingleton_scalarTuple {p : HeckeOperationWithAlgebra k} {κ : ScalarOperation.{u + 1}}
    (h : p.1 = (KeptOperation.toWhole scalarEmbedding).obj κ) :
    Subsingleton ((heckeTupleFunctor X).obj p) := by
  obtain ⟨ρ, R⟩ := p
  subst h
  exact ⟨fun _ _ => congrArg ULift.up (Subtype.ext (funext fun j =>
    (Fin.cast (congrArg Slot.labels (outputSlot_scalar κ)) j).elim0))⟩

variable (k) in
/-- The operations with scalar output, with a dg algebra. -/
abbrev scalarOutputs : SSet.{u + 1} :=
  pullback (nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
    (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
      (toAnimated k) ≫ fst _ _)

variable (k) in
/-- The operation among all those of the Hecke action. -/
abbrev scalarOutputs.operation : scalarOutputs k ⟶ nerve HeckeOperation.{u} :=
  pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole scalarEmbedding.{u + 1})

variable (k) in
/-- The dg algebra. -/
abbrev scalarOutputs.dgAlgebra : scalarOutputs k ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- The points of the spectral spaces, with their dg algebras. -/
abbrev spectralPoints : SSet.{u + 1} := pullback (localSystemPoints.toAlgebras X W) (toAnimated k)

/-- The operation of such a point. -/
abbrev spectralPoints.operation : spectralPoints X W ⟶ nerve HeckeOperation.{u} :=
  pullback.fst _ _ ≫ localSystemPoints.toOperation X W

omit [CharZero k] in
/-- **The points over the scalars are forced**: a map to the spectral spaces with their dg algebras
that keeps the operations and the dg algebras is the given one. -/
theorem eq_scalarColourPoints (α : scalarOutputs k ⟶ spectralPoints X W)
    (hω : α ≫ spectralPoints.operation X W = scalarOutputs.operation k)
    (hβ : α ≫ pullback.snd _ _ = scalarOutputs.dgAlgebra k) :
    α = spectralFamily.scalarColourPoints X W := by
  let τ := lift (pullback.fst (nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
      (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k) ≫ fst _ _)) (pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _)
  have h₁ : α ≫ pullback.fst _ _ ≫ localSystemPoints.toAlgebras X W =
      pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _ := by
    rw [pullback.condition, reassoc_of% hβ, pullback.condition]
  have h₂ : (α ≫ pullback.fst _ _ ≫ (localSystemPoints X W).hom) ≫ (heckeTuples X).hom =
      (τ ≫ scalarTuples X) ≫ (heckeTuples X).hom := by
    rw [Category.assoc τ, scalarTuples_hom]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc τ, whiskerRight_fst, lift_fst_assoc]
      exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans hω
    · rw [Category.assoc τ, whiskerRight_snd, lift_snd, ← h₁]
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have h₃ : α ≫ pullback.fst _ _ ≫ (localSystemPoints X W).hom = τ ≫ scalarTuples X := by
    have h {K : SSet.{u + 1}} (f : K ⟶ (heckeTuples X).left) :
        (f ≫ pullback.snd _ _) ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) =
          (f ≫ (heckeTuples X).hom) ≫ reducedHeckeChains :=
      (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) pullback.condition.symm).trans
        (Category.assoc _ _ _).symm)
    refine pullback.hom_ext h₂ (nerveElements_hom_ext ((h _).trans
      ((congrArg (· ≫ reducedHeckeChains) h₂).trans (h _).symm)) fun d s i => ?_)
    refine subsingleton_scalarTuple X (κ := ((τ.app d s).1 : ComposableArrows _ _).obj i) ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app ((h _).trans
      (congrArg (· ≫ reducedHeckeChains) (h₂.trans ((Category.assoc _ _ _).trans
        (congrArg (τ ≫ ·) (scalarTuples_hom X)))))) d) s
    exact congrArg (fun c : ComposableArrows (HeckeOperationWithAlgebra k) d.unop.len =>
      (c.obj i).1) e
  refine pullback.hom_ext (hom_ext_of_noSupport (no_support_of_scalar X) τ
    ((Category.assoc _ _ _).trans h₃) ?_) (hβ.trans (pullback.lift_snd _ _ _).symm)
  refine (congrArg (· ≫ (localSystemPoints X W).hom) (pullback.lift_fst _ _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (τ ≫ ·) (scalarToLocalSystemPoints_hom X W))

omit [CharZero k] in
/-- **There is one restriction to the scalars**: every map to the spectral spaces that keeps the
operations with scalar output and the dg algebras gives the same one. -/
theorem keep_eq_keepScalars (α : scalarOutputs k ⟶ spectralPoints X W)
    (hω : α ≫ spectralPoints.operation X W = scalarOutputs.operation k)
    (hβ : α ≫ pullback.snd _ _ = scalarOutputs.dgAlgebra k) :
    correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k) α hω hβ =
      spectralFamily.keepScalars X W := by
  obtain rfl := eq_scalarColourPoints X W α hω hβ
  rfl

/-- The points of the spectral spaces over the parts of a chain, with their dg algebras. -/
abbrev spectralParts {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) : SSet.{u + 1} :=
  partPoints (spectralPoints.operation X W) σ

/-- The part of a point. -/
abbrev spectralParts.part {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    spectralParts X W σ ⟶ nerve (SubOperation HeckeActionOperad.toFinPtd σ) :=
  pullback.fst _ _

/-- The point of the spectral space, without its dg algebra. -/
abbrev spectralParts.system {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    spectralParts X W σ ⟶ (localSystemPoints X W).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- Its dg algebra. -/
abbrev spectralParts.dgAlgebra {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    spectralParts X W σ ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- The points over the parts whose outputs are colours of the factorisation operad, with their dg
algebras. -/
abbrev colourParts {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) : SSet.{u + 1} :=
  partPoints (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
    representationPoints.toOperation X W) (σ ⋙ algebraPart)

/-- The part of a point in the chain. -/
abbrev colourParts.part {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    colourParts X W σ ⟶ nerve (SubOperation HeckeActionOperad.toFinPtd σ) :=
  pullback.fst _ _ ≫ nerveMap (SubOperation.keep algebraEmbedding σ)

/-- The tuple and the map of its formal neighbourhood. -/
abbrev colourParts.point {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    colourParts X W σ ⟶ RepresentationRestrictionSanity.keptPoints X W :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation algebraEmbedding σ))
    (pullback.snd _ _ ≫ pullback.fst _ _) (by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact (congrArg (_ ≫ ·) (congrArg nerveMap
        (SubOperation.toKeptOperation_toKept algebraEmbedding σ))).trans pullback.condition)

/-- Its dg algebra. -/
abbrev colourParts.dgAlgebra {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    colourParts X W σ ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

omit [CharZero k] in
/-- **The kept modules of a sheaf**: at points `z` over the colours they are the modules of the
sheaf at the points `y` of the spectral spaces over the same parts that have the dg algebras of `z`
and the maps of the formal neighbourhoods of `z`. -/
theorem keepColours_value {d : SimplexCategoryᵒᵖ} (F : (spectralFamily X W).obj d)
    {K : SSet.{u + 1}} (z : K ⟶ colourParts X W F.1) (y : K ⟶ spectralParts X W F.1)
    (hpart : y ≫ spectralParts.part X W F.1 = z ≫ colourParts.part X W F.1)
    (halgebra : y ≫ spectralParts.dgAlgebra X W F.1 = z ≫ colourParts.dgAlgebra X W F.1)
    (hmap : y ≫ spectralParts.system X W F.1 =
      z ≫ colourParts.point X W F.1 ≫ representationPointsToLocalSystemPoints X W) :
    z ≫ ((spectralFamily.keepColours X W).app _ F).2.1 = y ≫ F.2.1 := by
  have h : y = z ≫ partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
      (spectralFamily.colourPoints_toOperation X W) F.1 := by
    refine pullback.hom_ext (hpart.trans ((Category.assoc _ _ _).trans
      (congrArg (z ≫ ·) (partPoints.keep_fst _ _ _ _))).symm) (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (z ≫ ·) (partPoints.keep_snd _ _ _ _))).symm)
    refine pullback.hom_ext ((Category.assoc _ _ _).trans (hmap.trans ?_))
      ((Category.assoc _ _ _).trans (halgebra.trans ?_))
    · refine Eq.trans (congrArg (z ≫ ·) ?_) (Category.assoc _ _ _).symm
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      refine (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)).trans (Category.assoc _ _ _)
      · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm
      · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
            (pullback.lift_snd_assoc _ _ _ _))).symm
    · refine Eq.trans (congrArg (z ≫ ·) ?_) (Category.assoc _ _ _).symm
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd_assoc _ _ _ _))).symm
  rw [h]
  exact (Category.assoc _ _ _).symm

open LanglandsTheory (colourMap) in
/-- **Keeping the colour forgets the sheaf on local systems and nothing else**: over a Hecke colour
and the module the kept colour and the image under the operation that forgets the colour are
together an equivalence to the product. -/
theorem exists_isEquivalence_keepColours (n : ℕ) :
    ∃ F : (fibre (spectralFamily.proj X W) (nerveEquiv.symm (heckeObject.{u + 1} n)) :
        SSet.{u + 1}) ⟶ fibre (spectralFamily.proj X W) (nerveEquiv.symm (moduleObject.{u + 1} 0)),
      IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (forgetHecke n)) F ∧
        IsEquivalence (lift (colourMap (spectralFamily.keepColours_proj X W) _) F) :=
  SatakeTheory.identifiesFibre_spectralFamily X W (forgetHecke n) rfl (fun _ => rfl)
    Function.bijective_id

/-- Free modules with degrees read off from a map to two points, as a sheaf. -/
def casesSheaf (Y : Prestack k) (c : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ boolSet.{u}) :
    (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨(InfinityCat.homVertexEquiv _ _ (lift (Prestack.dgPoints.algebra Y) c ≫ casesSection k),
      NFin.pt.{u + 1} 1), (DerivedGeometry.QCohSanity.vertex_mem_iff Y _ _).2
    ⟨by
      have h := (Category.assoc _ _ _).trans (congrArg (lift (Prestack.dgPoints.algebra Y) c ≫ ·)
        (casesSection_proj (k := k))) =≫ fst _ _
      simp only [Category.assoc, moduleFamilyProj, lift_fst] at h
      exact (Category.assoc _ _ _).trans h,
    by
      have h := (Category.assoc _ _ _).trans (congrArg (lift (Prestack.dgPoints.algebra Y) c ≫ ·)
        (casesSection_proj (k := k))) =≫ snd _ _
      simp only [Category.assoc, moduleFamilyProj, lift_snd, SSet.comp_const] at h
      exact (Category.assoc _ _ _).trans h,
    fun e => isCoCartesianEdge_freeSection _ _⟩⟩,
    (DerivedGeometry.QCohSanity.mem_QCoh_iff Y _).2 rfl⟩

/-- **The fibre over the module without labels is the infinity-category of sheaves on local
systems**. -/
theorem isEquivalence_fromSheaves : IsEquivalence (spectralFamily.fromSheaves X W) :=
  LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X W

/-- The image of a sheaf has at a point over the module its module at the local system of the
point. -/
theorem fromSheaves_value (v : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌)
    (z : (modulePoints X W) _⦋0⦌) :
    ((spectralFamily.fromSheaves X W).app _ v).1.2.1.app _ z =
      (Prestack.sectionMap _ v).app _ ((systemAt X W).app _ z) :=
  objectOfSheaf_value X W v z

/-- Free modules with degrees read off from a map to two points have the module of the degree at
every point. -/
theorem sectionMap_casesSheaf (Y : Prestack k)
    (c : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ boolSet.{u}) :
    Prestack.sectionMap Y (casesSheaf Y c) =
      lift (Prestack.dgPoints.algebra Y) c ≫ casesSection k :=
  (InfinityCat.homVertexEquiv _ _).symm_apply_apply _

/-- A sheaf that reads the value of a local system on a point and a constant one have different
images over the module. -/
theorem fromSheaves_separates :
    (spectralFamily.fromSheaves (spectrum k) (twoPoints k)).app _
        (casesSheaf _ (systemValue k)) ≠
      (spectralFamily.fromSheaves (spectrum k) (twoPoints k)).app _
        (casesSheaf _ (SSet.const (⟨true⟩ : ULift.{u + 1} Bool))) := by
  intro h
  have hv := congrArg (fun F : (fibre (spectralFamily.proj (spectrum k) (twoPoints k))
      (nerveEquiv.symm (moduleObject.{u + 1} 0)) : SSet.{u + 1}) _⦋0⦌ => F.1) h
  have hf := eq_of_heq (Sigma.mk.inj hv).2
  have e := congrArg (fun f => f.1.app (op ⦋0⦌) (SSet.yonedaEquiv (systemVertex k false))) hf
  have hs := (fromSheaves_value (spectrum k) (twoPoints k) _ _).symm.trans
    (e.trans (fromSheaves_value (spectrum k) (twoPoints k) _ _))
  rw [sectionMap_casesSheaf, sectionMap_casesSheaf] at hs
  let y := (systemAt (spectrum k) (twoPoints k)).app _ (SSet.yonedaEquiv (systemVertex k false))
  have hb : (systemValue k).app _ y = (SSet.const (⟨true⟩ : ULift.{u + 1} Bool)).app _ y :=
    casesSection_separates hs
  exact Bool.false_ne_true (congrArg ULift.down (((systemValue_systemVertex k false).symm.trans
    hb).trans (InfinityCat.const_app_zero _ _)))

/-- The dg algebra of a point over the module. -/
abbrev moduleAlgebra : modulePoints X W ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- The modules of the image of a sheaf. -/
abbrev imageModules (F : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌) :
    modulePoints X W ⟶ moduleFamily k :=
  ((spectralFamily.fromSheaves X W).app _ F).1.2.1

/-- **Sheaves are read at the local systems**: the image of some sheaf has different modules at two
points over the module with one dg algebra. -/
theorem exists_imageModules_ne : ∃ F, ∃ y z : Δ[0] ⟶ modulePoints (spectrum k) (twoPoints k),
    y ≫ moduleAlgebra _ _ = z ≫ moduleAlgebra _ _ ∧
      y ≫ imageModules _ _ F ≠ z ≫ imageModules _ _ F := by
  have hb (b : Bool) : systemVertex k b ≫ moduleAlgebra _ _ =
      SSet.yonedaEquiv.symm (groundPoint k) :=
    (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  refine ⟨casesSheaf _ (systemValue k), _, _, (hb false).trans (hb true).symm, fun h => ?_⟩
  have e (b : Bool) : SSet.yonedaEquiv (systemVertex k b ≫ imageModules _ _ _) =
      (Prestack.sectionMap _ (casesSheaf _ (systemValue k))).app _
        ((systemAt _ _).app _ (SSet.yonedaEquiv (systemVertex k b))) :=
    (SSet.yonedaEquiv_comp _ _).trans (fromSheaves_value _ _ _ _)
  have hs := (e false).symm.trans ((congrArg SSet.yonedaEquiv h).trans (e true))
  rw [sectionMap_casesSheaf] at hs
  exact Bool.false_ne_true (congrArg ULift.down (((systemValue_systemVertex k false).symm.trans
    (casesSection_separates hs)).trans (systemValue_systemVertex k true)))

/-- Some two sheaves on local systems have different images over the module. -/
theorem exists_fromSheaves_ne :
    ∃ F G : (Prestack.QCoh (localSystems (spectrum k) (twoPoints k)) : SSet.{u + 1}) _⦋0⦌,
      (spectralFamily.fromSheaves (spectrum k) (twoPoints k)).app _ F ≠
        (spectralFamily.fromSheaves (spectrum k) (twoPoints k)).app _ G :=
  ⟨_, _, fromSheaves_separates⟩

end

end LanglandsStatement.LocalSystemFamilySanity
