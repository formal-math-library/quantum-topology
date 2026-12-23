/-
The transform of a sheaf as the pullback tensored with it, pushed forward.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.CompositeTensor
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExcessTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiComplex
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorPairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleExternal

/-!
# The underived transform of a sheaf

The transform on complexes of a kernel that is a sheaf in degree zero maps to the underived
transform, the termwise pullback tensored with the sheaf pushed forward, by the augmentations of
the two bar complexes.  On complexes bounded above of modules flat on every open this is a
quasi-isomorphism.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.pullTensorAugmentation`
* `AlgebraicGeometry.GradedRingDiagram.toPullTensorTransform`
* `AlgebraicGeometry.GradedRingDiagram.isIso_Q_map_toPullTensorTransform`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule Limits ComplexShape
open HomologicalComplex₂ TensorProduct

noncomputable section

namespace HomologicalComplex₂

universe v u v' u'

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  {C : Type*} [Category* C] [Abelian C]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → B ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
  {Φ₁ : A ⥤ CochainComplex B ℤ} [Φ₁.Additive] {T₁ : A ⥤ B} [T₁.Additive]
  (τ₁ : Φ₁ ⟶ T₁ ⋙ HomologicalComplex.single B (up ℤ) 0) (V : B ⥤ C) [V.Additive]
  {Φ₂ : C ⥤ CochainComplex B ℤ} [Φ₂.Additive] {T₂ : C ⥤ B} [T₂.Additive]
  (τ₂ : Φ₂ ⟶ T₂ ⋙ HomologicalComplex.single B (up ℤ) 0)

/-- Two totalised augmentations with a functor applied term by term between them. -/
def augmentTwice :
    totalisation Φ₁ ⋙ V.mapHomologicalComplex (up ℤ) ⋙ totalisation Φ₂ ⟶
      T₁.mapHomologicalComplex (up ℤ) ⋙ V.mapHomologicalComplex (up ℤ) ⋙
        T₂.mapHomologicalComplex (up ℤ) :=
  Functor.whiskerRight (totalAugmentation τ₁) _ ≫
    Functor.whiskerLeft _ (Functor.whiskerLeft _ (totalAugmentation τ₂))

/-- They form a quasi-isomorphism at a complex bounded above at whose terms both augmentations
are. -/
theorem quasiIso_augmentTwice_app [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [CochainComplex.MapsQuasiIsos (totalisation Φ₂)] (hG : JointlyReflectIsomorphisms G)
    (N : CochainComplex A ℤ) (b : ℤ) (hN : ∀ p, b < p → IsZero (N.X p))
    (h₁ : ∀ p, p ≤ b → QuasiIso (τ₁.app (N.X p)))
    (h₂ : ∀ p, QuasiIso (τ₂.app (V.obj (T₁.obj (N.X p))))) :
    QuasiIso ((augmentTwice τ₁ V τ₂).app N) := by
  let W := V.mapHomologicalComplex (up ℤ)
  let T := T₁.mapHomologicalComplex (up ℤ)
  have ha : QuasiIso ((totalAugmentation τ₁).app N) := by
    have := quasiIso_totalisationMap_app_of_le hG τ₁ N b hN h₁
    rw [totalAugmentation, NatTrans.comp_app]
    infer_instance
  have hb : QuasiIso ((totalAugmentation τ₂).app (W.obj (T.obj N))) := by
    have := quasiIso_totalisationMap_app_of_le hG τ₂ (W.obj (T.obj N)) b
      (fun p hp => Functor.map_isZero V (Functor.map_isZero T₁ (hN p hp))) fun p _ => h₂ p
    rw [totalAugmentation, NatTrans.comp_app]
    infer_instance
  have : QuasiIso (W.map ((totalAugmentation τ₁).app N)) :=
    CochainComplex.MapsQuasiIsos.quasiIso_map (F := W) _
  have : QuasiIso ((totalisation Φ₂).map (W.map ((totalAugmentation τ₁).app N))) :=
    CochainComplex.MapsQuasiIsos.quasiIso_map (F := totalisation Φ₂) _
  show QuasiIso ((totalisation Φ₂).map (W.map ((totalAugmentation τ₁).app N)) ≫
    (totalAugmentation τ₂).app (W.obj (T.obj N)))
  infer_instance

/-- The same with the values of a bifunctor at a fixed second variable in between. -/
def augmentTwiceFlip {A₂ : Type*} [Category* A₂] (E : B ⥤ A₂ ⥤ C) (P : A₂)
    [(E.flip.obj P).Additive] :
    totalisation Φ₁ ⋙ (E.flip.obj P).mapHomologicalComplex (up ℤ) ⋙ totalisation Φ₂ ⟶
      T₁.mapHomologicalComplex (up ℤ) ⋙ (E.flip.obj P).mapHomologicalComplex (up ℤ) ⋙
        T₂.mapHomologicalComplex (up ℤ) :=
  augmentTwice τ₁ (E.flip.obj P) τ₂

/-- It is a quasi-isomorphism at complexes of objects at which both augmentations are. -/
theorem quasiIso_augmentTwice_flip_app {A₂ : Type*} [Category* A₂] (E : B ⥤ A₂ ⥤ C) (P : A₂)
    [(E.flip.obj P).Additive] [PreservesFiniteLimits (E.flip.obj P)]
    [PreservesFiniteColimits (E.flip.obj P)]
    [CochainComplex.MapsQuasiIsos (totalisation Φ₂)] (hG : JointlyReflectIsomorphisms G)
    (S : A → Prop) (h₁ : ∀ M, S M → QuasiIso (τ₁.app M))
    (h₂ : ∀ M, S M → QuasiIso (τ₂.app ((E.obj (T₁.obj M)).obj P)))
    (N : CochainComplex A ℤ) (b : ℤ) (hN : ∀ p, b < p → IsZero (N.X p)) (hS : ∀ p, S (N.X p)) :
    QuasiIso ((augmentTwiceFlip τ₁ τ₂ E P).app N) :=
  quasiIso_augmentTwice_app τ₁ (E.flip.obj P) τ₂ hG N b hN (fun p _ => h₁ _ (hS p))
    fun p => h₂ _ (hS p)

end HomologicalComplex₂

namespace CategoryTheory

variable {A B : Type*} [Category* A] [Category* B] (W : MorphismProperty B) [W.RespectsIso]

/-- A natural map between two isomorphisms is in a class of maps where it is. -/
theorem conj_app_mem {F F' G G' : A ⥤ B} (i : F ≅ F') (a : F' ⟶ G') (j : G' ≅ G) (X : A)
    (h : W (a.app X)) : W ((i.hom ≫ a ≫ j.hom).app X) :=
  (W.cancel_left_of_respectsIso (i.hom.app X) (a.app X ≫ j.hom.app X)).2
    ((W.cancel_right_of_respectsIso (a.app X) (j.hom.app X)).2 h)

variable {W₁ V V' : Type*} [Category* W₁] [Category* V] [Category* V']

/-- A natural map out of the first three steps of a composite bifunctor at a fixed first variable,
pushed forward. -/
def pullPushAugment (q : A ⥤ W₁) (E : W₁ ⥤ W₁ ⥤ V) (Δ : V ⥤ V') (π : V' ⥤ B) (a : W₁)
    {G : A ⥤ V'} (β : q ⋙ E.flip.obj a ⋙ Δ ⟶ G) :
    (Functor.pullPush (𝟭 W₁) q E Δ π).obj a ⟶ G ⋙ π :=
  (Functor.pullPushObjIso (𝟭 W₁) q E Δ π a).inv ≫
    Functor.whiskerLeft q (Functor.associator _ _ _).inv ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight β π

/-- It is in a class of maps where the pushed forward map is. -/
theorem pullPushAugment_app_mem (q : A ⥤ W₁) (E : W₁ ⥤ W₁ ⥤ V) (Δ : V ⥤ V') (π : V' ⥤ B)
    (a : W₁) {G : A ⥤ V'} (β : q ⋙ E.flip.obj a ⋙ Δ ⟶ G) (X : A) (h : W (π.map (β.app X))) :
    W ((pullPushAugment q E Δ π a β).app X) := by
  rw [pullPushAugment]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [W.cancel_left_of_respectsIso, W.cancel_left_of_respectsIso, W.cancel_left_of_respectsIso]
  exact h

end CategoryTheory

namespace AlgebraicGeometry.GradedRingDiagram

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'}

/-- The total external product with a module in degree zero is the external product, termwise. -/
def externalTotalModuleIso (P : Z.Modules) :
    (externalTotal X Z).flip.obj ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P) ≅
      ((externalProduct X Z).flip.obj P).mapHomologicalComplex (up ℤ) :=
  externalTotalRowIso _ ≪≫ totalisationIso (externalRowSingleIso P 0) ≪≫ totalisationSingleIso _

namespace Map

variable (φ : Map Z X) (P : Z.Modules)

/-- Pullback, external product with `P` and restriction to the diagonal, term by term, are the
pullback tensored with `P`. -/
def pullTensorTermwiseIso :
    (tensorWith φ.bimodule).mapHomologicalComplex (up ℤ) ⋙
        ((externalProduct Z Z).flip.obj P).mapHomologicalComplex (up ℤ) ⋙
          (tensorWith (Map.diagonal Z).bimodule).mapHomologicalComplex (up ℤ) ≅
      (φ.pullTensor P).mapHomologicalComplex (up ℤ) :=
  Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl _) (up ℤ)) ≪≫
    Functor.mapHomologicalComplexCompIso (φ.diagonalPullTensorIso P) (up ℤ)

/-- The augmentations of the two bar complexes, with the external product with `P` between. -/
def barAugmentation :=
  augmentTwiceFlip (barToTensor φ.bimodule) (barToTensor (Map.diagonal Z).bimodule)
    (externalProduct Z Z) P

/-- With a sheaf in degree zero the middle step is termwise. -/
def externalStepIso :
    pullbackComplex φ ⋙
        (externalTotal Z Z).flip.obj ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P) ⋙
          pullbackComplex (Map.diagonal Z) ≅
      pullbackComplex φ ⋙ ((externalProduct Z Z).flip.obj P).mapHomologicalComplex (up ℤ) ⋙
          pullbackComplex (Map.diagonal Z) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (externalTotalModuleIso P) _)

/-- **The augmentation of the derived pullback tensored with `P` to the underived one.** -/
def pullTensorAugmentation :
    pullbackComplex φ ⋙
        (externalTotal Z Z).flip.obj ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P) ⋙
          pullbackComplex (Map.diagonal Z) ⟶
      (φ.pullTensor P).mapHomologicalComplex (up ℤ) :=
  (φ.externalStepIso P).hom ≫ φ.barAugmentation P ≫ (φ.pullTensorTermwiseIso P).hom

/-- The pullback of a module flat on every open is flat on every open. -/
theorem isOpenwiseFlat_pullModule {M : X.Modules} (hM : IsOpenwiseFlat M) :
    IsOpenwiseFlat (pullModule φ M) := fun U => by
  obtain ⟨e⟩ := nonempty_tot_tensorWith_iso φ
    (fun i hi => exactAt_bar_of_flat φ (fun V => hM (φ.base V)) hi) U
  let := (φ.app U).toRingHom.toAlgebra
  have := hM (φ.base U)
  have h : Module.Flat (Z.ring U) (Z.ring U ⊗[X.ring (φ.base U)] Tot M (φ.base U)) :=
    @Module.Flat.baseChange (X.ring (φ.base U)) (Z.ring U) (Tot M (φ.base U)) _ _ _ _ _ (hM _)
  have : Module.Flat (Z.ring U)
      ((ModuleCat.extendScalars (φ.app U).toRingHom).obj ((totFunctor (φ.base U)).obj M)) := h
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- The two augmentations are a quasi-isomorphism at complexes bounded above of modules flat
on every open. -/
theorem quasiIso_barAugmentation (N : CochainComplex X.Modules ℤ) (b : ℤ)
    (hN : ∀ p, b < p → IsZero (N.X p)) (hflat : ∀ p, IsOpenwiseFlat (N.X p)) :
    QuasiIso ((φ.barAugmentation P).app N) := by
  have k := quasiIso_augmentTwice_flip_app (barToTensor φ.bimodule)
    (barToTensor (Map.diagonal Z).bimodule) (externalProduct Z Z) P
    (RightModule.jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := Z.Site)) IsOpenwiseFlat
    (fun M hM => quasiIso_barToTensor_of_exactAt φ.bimodule fun i hi =>
      exactAt_bar_of_flat φ (fun U => hM (φ.base U)) hi)
    (fun M hM => quasiIso_barToTensor_of_exactAt _ fun i hi =>
      DerivedTensorOpen.exactAt_bar_diagonal_of_flat (pullModule φ M) P
        (φ.isOpenwiseFlat_pullModule hM) hi)
    N b hN hflat
  have e : φ.barAugmentation P = augmentTwiceFlip (barToTensor φ.bimodule)
      (barToTensor (Map.diagonal Z).bimodule) (externalProduct Z Z) P := rfl
  rw [e]
  exact k

/-- **It is a quasi-isomorphism at complexes bounded above of modules flat on every open.** -/
theorem quasiIso_pullTensorAugmentation (N : CochainComplex X.Modules ℤ) (b : ℤ)
    (hN : ∀ p, b < p → IsZero (N.X p)) (hflat : ∀ p, IsOpenwiseFlat (N.X p)) :
    QuasiIso ((φ.pullTensorAugmentation P).app N) := by
  have e : φ.pullTensorAugmentation P =
      (φ.externalStepIso P).hom ≫ φ.barAugmentation P ≫ (φ.pullTensorTermwiseIso P).hom := rfl
  have h := φ.quasiIso_barAugmentation P N b hN hflat
  rw [← HomologicalComplex.mem_quasiIso_iff] at h ⊢
  rw [e]
  exact conj_app_mem _ (φ.externalStepIso P) (φ.barAugmentation P) (φ.pullTensorTermwiseIso P) N h

end Map

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  (P : (X.prod Y).Modules)

/-- **The underived transform**: the pullback tensored with `P`, pushed forward. -/
abbrev pullTensorTransform : CochainComplex X.Modules ℤ ⥤ CochainComplex Y.Modules ℤ :=
  ((Map.fst X Y).pullTensor P).mapHomologicalComplex (up ℤ) ⋙ pushforwardComplex X Y

/-- The transform on complexes of a sheaf in degree zero maps to the underived transform. -/
def toPullTensorTransform :
    (fourierMukaiComplex X Y).obj ((HomologicalComplex.single _ (up ℤ) 0).obj P) ⟶
      pullTensorTransform X Y P :=
  pullPushAugment (pullbackComplex (Map.fst X Y)) (externalTotal _ _)
    (pullbackComplex (Map.diagonal _)) (pushforwardComplex X Y) _
    ((Map.fst X Y).pullTensorAugmentation P)

/-- **The transform of a sheaf is computed by complexes bounded above of modules flat on every
open.** -/
theorem isIso_Q_map_toPullTensorTransform (N : CochainComplex X.Modules ℤ) (b : ℤ)
    (hN : ∀ p, b < p → IsZero (N.X p)) (hflat : ∀ p, IsOpenwiseFlat (N.X p)) :
    IsIso (DerivedCategory.Q.map ((toPullTensorTransform X Y P).app N)) := by
  have e : toPullTensorTransform X Y P =
      pullPushAugment (pullbackComplex (Map.fst X Y)) (externalTotal _ _)
        (pullbackComplex (Map.diagonal _)) (pushforwardComplex X Y) _
        ((Map.fst X Y).pullTensorAugmentation P) := rfl
  have h := (Map.fst X Y).quasiIso_pullTensorAugmentation P N b hN hflat
  have : QuasiIso ((pushforwardComplex X Y).map
      (((Map.fst X Y).pullTensorAugmentation P).app N)) :=
    CochainComplex.MapsQuasiIsos.quasiIso_map (F := pushforwardComplex X Y) _
  have : QuasiIso ((toPullTensorTransform X Y P).app N) := by
    rw [← HomologicalComplex.mem_quasiIso_iff] at this ⊢
    rw [e]
    exact pullPushAugment_app_mem _ _ _ _ _ _ _ N this
  infer_instance

end Transform

end AlgebraicGeometry.GradedRingDiagram

end
