import Canon.Lemmas.DerivedGeometry.CotangentSpace.DiagramNerves
import Canon.Lemmas.FurtherNotions.AffineLine.LineDeformations

/-!
# Deformations of points of a prestack with a strict model

A functor `T` from simplicial algebras to Kan complexes is a strict model of a prestack `Y` when
its relative nerve maps to the points of `Y` over animated algebras and is weakly all of them over
each simplicial algebra.  The deformations of a point of `T(K)` over `K ⊕ M ⟶ K` are then the
fibre of `T(K ⊕ M) ⟶ T(K)` at this point, whenever these maps are fibrations.

## Main definitions and results

* `DerivedGeometry.modelFibre m B`: the values of a strict model, as points over one algebra.
* `DerivedGeometry.modelDeformations`: the fibres of the values, as deformations.
* `DerivedGeometry.isWeakEquivalence_modelDeformations`: they are all deformations.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  LanglandsSpectral HomotopicalAlgebra SSet.modelCategoryQuillen
open InfinityCat.Monadicity (valueIncl nerveMapNat)
open InfinityCat.RelativeLocalization (nerveDownIso liftFunctor)
open MainEquivalence (diagramNerve)
open FurtherNotions hiding algebraVertex
open Export (relativeNerve)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {Y : Prestack k}
  {T : ULiftHom.{u + 1} (SimplicialObject (CommAlgCat.{u} k)) ⥤ SSet.{u + 1}}
  (m : Over.mk ((diagramNerve T).hom ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) ⟶ Y.obj)

/-- The values of a functor on a simplicial algebra, as points over it. -/
def modelFibre (B : SimplicialObject (CommAlgCat.{u} k)) :
    T.obj (ULiftHom.up.obj B) ⟶
      pullback Y.obj.hom (SSet.const (X := Δ[0]) (FurtherNotions.algebraVertex B)) :=
  pullback.lift (valueIncl _ _ ≫ m.left) (stdSimplex.isTerminalObj₀.from _) (by
    have h : m.left ≫ Y.obj.hom = relativeNerve.proj T ≫ (nerveDownIso _).hom ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k := (Over.w m).trans (Category.assoc _ _ _)
    rw [Category.assoc, h, ← Category.assoc, Monadicity.valueIncl_proj, const_comp, comp_const]
    rfl)

/-- The underlying points. -/
theorem modelFibre_fst (B : SimplicialObject (CommAlgCat.{u} k)) :
    modelFibre m B ≫ pullback.fst _ _ = valueIncl _ _ ≫ m.left :=
  pullback.lift_fst _ _ _

section Cone

variable {A : Type (u + 1)} [Category.{u} A] {P : A ⥤ SimplicialObject (CommAlgCat.{u} k)}
  {Z : SimplicialObject (CommAlgCat.{u} k)} (τ : P ⟶ (Functor.const A).obj Z)

variable (T) in
/-- The values on the algebras of a cone. -/
abbrev coneValues : ULiftHom.{u + 1} (WithTerminal A) ⥤ SSet.{u + 1} :=
  liftFunctor (coneDiagram τ) ⋙ T

/-- The values on a family of algebras with a map to a constant one, as edges of points. -/
def modelCone : relativeNerve (baseDiagram (coneValues T τ)) ⊗ Δ[1] ⟶ Y.points :=
  pushToStar (coneValues T τ) ≫ reindex (liftFunctor (coneDiagram τ)) T ≫ m.left

/-- These edges lie over the maps of the algebras. -/
theorem modelCone_proj : modelCone m τ ≫ Y.proj =
    (relativeNerve.proj _ ≫ (nerveDownIso A).hom) ▷ Δ[1] ≫ nerveHomotopy τ ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k := by
  have h : m.left ≫ Y.proj = (relativeNerve.proj T ≫ (nerveDownIso _).hom) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k := Over.w m
  rw [comp_whiskerRight, Category.assoc, ← Category.assoc (_ ▷ Δ[1]) (nerveHomotopy τ),
    nerveHomotopy_eq, modelCone, Category.assoc, Category.assoc, h]
  rfl

variable (T) in
/-- The values on one member of the family, in the relative nerve. -/
def memberValue (a : A) : T.obj (ULiftHom.up.obj (P.obj a)) ⟶
    relativeNerve (baseDiagram (coneValues T τ)) :=
  valueIncl (baseDiagram (coneValues T τ)) (ULiftHom.up.obj a)

variable (a : A)

/-- The edges of the values on one member of the family. -/
def modelEdges : (Δ[1] : SSet.{u + 1}) ⊗ T.obj (ULiftHom.up.obj (P.obj a)) ⟶ Y.points :=
  (β_ _ _).hom ≫ memberValue T τ a ▷ Δ[1] ≫ modelCone m τ

/-- The edges lie over the map of the algebra. -/
theorem modelEdges_proj : modelEdges m τ a ≫ Y.proj =
    fst _ _ ≫ lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) ≫ (β_ _ _).hom ≫
      nerveHomotopy τ ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k := by
  have e : memberValue T τ a ≫ relativeNerve.proj _ ≫ (nerveDownIso A).hom =
      SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (nerveDownIso A).hom)
      (Monadicity.valueIncl_proj _)).trans (const_comp _ _))
  have h : (β_ _ _).hom ≫ memberValue T τ a ▷ Δ[1] ≫
      (relativeNerve.proj _ ≫ (nerveDownIso A).hom) ▷ Δ[1] =
        fst _ _ ≫ lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) ≫
          (β_ _ _).hom := by
    rw [← comp_whiskerRight, e]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, braiding_hom_fst,
        lift_snd]
      exact (comp_const _ _).trans (comp_const _ _).symm
    · simp
  have h' := congrArg (· ≫ nerveHomotopy τ ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) h
  simp only [Category.assoc] at h'
  rw [modelEdges, Category.assoc, Category.assoc, modelCone_proj]
  exact h'

/-- The edges start at the values. -/
theorem lift_zero_modelEdges :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ modelEdges m τ a =
      modelFibre m (P.obj a) ≫ pullback.fst _ _ := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ modelEdges m τ a =
      ι₀ ≫ memberValue T τ a ▷ Δ[1] ≫ modelCone m τ := by
    rw [modelEdges, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have h' := congrArg (· ≫ reindex (liftFunctor (coneDiagram τ)) T ≫ m.left)
    (ι₀_valueIncl_pushToStar (coneValues T τ) a)
  simp only [Category.assoc] at h'
  refine h.trans (h'.trans (Eq.trans ?_ (modelFibre_fst m (P.obj a)).symm))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.left)
    (valueIncl_reindex (liftFunctor (coneDiagram τ)) T _))

/-- The edges end at the images of the values. -/
theorem lift_one_modelEdges :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ modelEdges m τ a =
      T.map (ULiftHom.up.map (τ.app a)) ≫ modelFibre m Z ≫ pullback.fst _ _ := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ modelEdges m τ a =
      memberValue T τ a ≫ starValue (coneValues T τ) ≫ valueIncl (coneValues T τ) _ ≫
        reindex (liftFunctor (coneDiagram τ)) T ≫ m.left := by
    rw [← reassoc_of% ι₁_pushToStar, ← modelCone, ← ι₁_comp_assoc, modelEdges, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  refine h.trans ?_
  rw [reassoc_of% valueIncl_reindex, modelFibre_fst]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (valueIncl_starValue (coneValues T τ) a))

end Cone

variable {K : CommAlgCat.{u} k} (x : (T.obj (ULiftHom.up.obj (constantSimplicialAlgebra K))) _⦋0⦌)

/-- A value on a constant algebra, as a point over it. -/
def valuePoint : Y.points _⦋0⦌ :=
  (valueIncl _ _ ≫ m.left).app _ x

/-- The point over `K` that a value gives. -/
theorem const_modelFibre : SSet.const (X := Δ[0]) x ≫ modelFibre m _ ≫ pullback.fst _ _ =
    SSet.const (valuePoint m x) := by
  rw [modelFibre_fst]
  exact const_comp _ _

/-- The point lies over `K`. -/
theorem proj_modelPoint : Y.proj.app _ (valuePoint m x) = CotangentSpacePoint.pointVertex K := by
  have h : SSet.const (X := Δ[0]) (valuePoint m x) ≫ Y.obj.hom =
      SSet.const (CotangentSpacePoint.pointVertex K) := by
    rw [← const_modelFibre, Category.assoc, Category.assoc, pullback.condition, comp_const,
      comp_const, comp_const]
    rfl
  have h' := congrArg SSet.yonedaEquiv ((const_comp _ _).symm.trans h)
  exact (yonedaEquiv_const _).symm.trans (h'.trans (yonedaEquiv_const _))

variable (T) in
/-- The values of the augmentation `K ⊕ M ⟶ K`. -/
abbrev modelFst (M : SimplicialObject (ModuleCat.{u} K)) :
    T.obj (ULiftHom.up.obj (extensionAlgebra M)) ⟶
      T.obj (ULiftHom.up.obj (constantSimplicialAlgebra K)) :=
  T.map (ULiftHom.up.map ((simplicialAugmentation K).app M))

variable {F : ULiftHom.{u + 1} (SimplicialObject (ModuleCat.{u} K)) ⥤ SSet.{u + 1}}
  (i : F ⟶ baseDiagram (coneValues T (simplicialAugmentation K)))

/-- A map to the values of the square-zero extensions, at one module. -/
def toValue (M : SimplicialObject (ModuleCat.{u} K)) :
    F.obj (ULiftHom.up.obj M) ⟶ T.obj (ULiftHom.up.obj (extensionAlgebra M)) :=
  i.app (ULiftHom.up.obj M)

variable (hi : ∀ M : SimplicialObject (ModuleCat.{u} K), IsPullback (toValue i M)
  (stdSimplex.isTerminalObj₀.from _) (modelFst T M) (SSet.const (X := Δ[0]) x))

/-- The fibres, as edges of points that end at the point. -/
def fibreEdges : (Δ[1] : SSet.{u + 1}) ⊗ relativeNerve F ⟶ Y.points :=
  (β_ _ _).hom ≫ nerveMapNat i ▷ Δ[1] ≫ modelCone m (simplicialAugmentation K)

/-- The edges lie over the augmentations. -/
theorem fibreEdges_proj : fibreEdges m i ≫ Y.proj =
    Δ[1] ◁ (diagramNerve F).hom ≫ MonoidalClosed.uncurry (augmentations K) := by
  rw [augmentations, MonoidalClosed.uncurry_curry, fibreEdges, Category.assoc, Category.assoc,
    modelCone_proj, ← comp_whiskerRight_assoc]
  exact (BraidedCategory.braiding_naturality_right_assoc _ _ _).symm

include hi in
/-- The images of the fibres are constant. -/
theorem nerveMapNat_starValue : nerveMapNat i ≫ starValue _ = SSet.const x := by
  ext n s
  let s' : Export.RelativeNerveSimplex F n.unop := s
  let M := ULiftHom.down.obj (s'.chain.obj (Fin.last _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hi M).w n) (s'.family n.unop (𝟙 _))

include hi in
/-- The edges end at the point. -/
theorem lift_fibreEdges :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ fibreEdges m i =
      SSet.const (valuePoint m x) := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ fibreEdges m i =
      ι₁ ≫ nerveMapNat i ▷ Δ[1] ≫ modelCone m (simplicialAugmentation K) := by
    rw [fibreEdges, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  rw [h, ι₁_comp_assoc, modelCone, reassoc_of% ι₁_pushToStar, ← Category.assoc (nerveMapNat _),
    nerveMapNat_starValue x i hi, reassoc_of% valueIncl_reindex]
  exact const_comp x (valueIncl T _ ≫ m.left)

/-- **The fibres of the values, as deformations.** -/
def modelDeformations : diagramNerve F ⟶ deformationsOver K Y (valuePoint m x) :=
  deformationsLift _ (fibreEdges m i) (fibreEdges_proj m i) (lift_fibreEdges m x i hi)

/-- The point, in the fibre of points over `K`. -/
theorem const_modelFibre_eq : SSet.const (X := Δ[0]) x ≫ modelFibre m _ =
    deformationPoint (proj_modelPoint m x) := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc]
  exact (const_modelFibre m x).trans (deformationPoint_fst (proj_modelPoint m x)).symm

variable (M : SimplicialObject (ModuleCat.{u} K))

/-- The edges of the fibre over one module. -/
theorem whiskerLeft_fibreEdges :
    Δ[1] ◁ valueIncl F (ULiftHom.up.obj M) ≫ fibreEdges m i =
      Δ[1] ◁ toValue i M ≫ modelEdges m (simplicialAugmentation K) M := by
  rw [fibreEdges, modelEdges, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  exact congrArg (fun f => (β_ _ _).hom ≫ f ▷ Δ[1] ≫ modelCone m (simplicialAugmentation K))
    (Monadicity.valueIncl_nerveMapNat i (ULiftHom.up.obj M))

/-- The edges of an extension lie over its augmentation. -/
theorem modelEdges_hom : modelEdges m (simplicialAugmentation K) M ≫ Y.obj.hom =
    fst _ _ ≫ augmentationPath M := by
  rw [augmentationPath, augmentations, MonoidalClosed.uncurry_curry]
  exact modelEdges_proj m _ M

/-- **The deformations of a point of a strict model are the fibres of its values.** -/
theorem isWeakEquivalence_modelDeformations (hm : ∀ B, HigherCat.IsWeakEquivalence (modelFibre m B))
    (hT : ∀ B, KanComplex (T.obj B)) (hf : Fibration (modelFst T M)) :
    HigherCat.IsWeakEquivalence
      (overFibreMap (modelDeformations m x i hi) (moduleVertex M)) := by
  have := hT
  have key : ∀ {y} (hy : SSet.const (X := Δ[0]) x ≫ modelFibre m _ = y) {H'}
      (hH' : Δ[1] ◁ toValue i M ≫ modelEdges m (simplicialAugmentation K) M = H')
      h₁ h₂, HigherCat.IsWeakEquivalence (mapOver.relativeLift (F := Y.obj)
        (augmentationPath_one M) y H' h₁ h₂) := by
    rintro _ rfl _ rfl h₁ h₂
    exact isWeakEquivalence_relativeLift Y.property (augmentationPath_zero M)
      (augmentationPath_one M) (modelFst T M) (modelEdges m (simplicialAugmentation K) M)
      (modelEdges_hom m M) (modelFibre m (extensionAlgebra M)) (lift_zero_modelEdges m _ M) (hm _)
      (modelFibre m (constantSimplicialAlgebra K)) (lift_one_modelEdges m _ M) (hm _) (hi M) h₂
  refine isWeakEquivalence_deformationsLift _ _ _ _ M (proj_modelPoint m x)
    (isPullback_valueIncl F M) ?_ ?_
      (key (const_modelFibre_eq m x) (whiskerLeft_fibreEdges m i M).symm _ _)
  · rw [whiskerLeft_fibreEdges, Category.assoc, modelEdges_hom, whiskerLeft_fst_assoc]
  · rw [deformationPoint_fst, comp_const, lift_whiskerLeft_assoc, Category.id_comp]
    refine Eq.trans ?_ ((congrArg (valueIncl F (ULiftHom.up.obj M) ≫ ·)
      (lift_fibreEdges m x i hi)).trans (comp_const _ _))
    rw [comp_lift_assoc, comp_const, Category.comp_id]

end DerivedGeometry
