/-
The monoidal structures of the operations on nets, defects and sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.HorizontalInterchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VerticalInterchange
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal
import Canon.FieldTheoryResults.ConformalNets.Functors
import Canon.FieldTheoryResults.ConformalNets.TensorProducts
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# The monoidal structures of the operations on nets, defects and sectors

The structure functors of the 3-category of conformal nets are symmetric monoidal: a fusion of
tensor products is the tensor product of the fusions, and the vacuum sector of a tensor product is
the tensor product of the vacuum sectors. Here we say when given symmetric monoidal functors compare
them in this way, factor by factor.

## Main definitions

* `FurtherNotions.ConformalNets.HasTensorOperations`: structure functors with these monoidal structures.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (smc Hom fst snd pullback)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard)

section Comparison

variable {X Y Z : smc.{1, 0}.Obj}

/-- The tensor product of two objects of a symmetric monoidal category. -/
abbrev tensor (X : smc.{1, 0}.Obj) (x y : X.carrier) : X.carrier := X.str.monoidal.tensorObj x y

/-- The comparison of a symmetric monoidal functor `J`: when `κ` maps `z` to the tensor product of
`x` and `y`, the value at `z` maps to the tensor product of the values at `x` and at `y`. -/
def comparison (J : X ⟶ Y) {x y z : X.carrier} (κ : z ⟶ tensor X x y) :
    Hom.obj J z ⟶ tensor Y (Hom.obj J x) (Hom.obj J y) :=
  Hom.map J κ ≫ @Functor.OplaxMonoidal.δ _ _ X.str.monoidal _ _ Y.str.monoidal J.toFunctor
    J.str.toMonoidal.toOplaxMonoidal x y

/-- The components of the pair `z` are the tensor products of those of the pairs `x` and `y`, and
`κ` is their identity. -/
def IsTensorPair (f : X ⟶ Z) (g : Y ⟶ Z) [IsIsofibration g.toFunctor]
    {x y z : (pullback f g).carrier} (κ : z ⟶ tensor (pullback f g) x y) : Prop :=
  IsEqToHom (comparison (fst f g) κ) ∧ IsEqToHom (comparison (snd f g) κ)

end Comparison

variable (T : SpatialTensor) (O : FieldTheoryResults.ConformalNets.Operations)

/-- `V` reads the vacuum sector of the tensor product of `X` and `Y` as the tensor product of their
vacuum sectors, the standard form of a tensor product of algebras as the tensor product of their
standard forms. -/
def IsVacuumTensor (X Y : DefectObj)
    (V : (O.vacuum (T.defect X Y)).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuum X.defect).sector.space (O.vacuum Y.defect).sector.space) : Prop :=
  ∃ w : (O.standard (T.defect X Y)).space ≃ₗᵢ[ℂ]
      HilbertTensor (O.standard X.defect).space (O.standard Y.defect).space,
    IsTensorStandard ((T.product₁ X Y).iso standard) w ∧ ∀ a b,
      V (O.vacuumIso _ (w.symm (tensorVector a b))) =
        tensorVector (O.vacuumIso _ a) (O.vacuumIso _ b)

/-- The monoidal structures of the structure functors of `C`, which are those of nets for the
choices `O`, respect the factors of the tensor products `T`: identity defects, fusions of defects,
vacuum sectors and identity sectors of tensor products are compared with the tensor products of
those of the factors, and `(ξ ⊗ ξ') ⊠ (η ⊗ η')` with `(ξ ⊠ η) ⊗ (ξ' ⊠ η')` in fusions of sectors. -/
structure HasTensorOperations (C : Dicategory.Operations smc.{1, 0}) : Prop where
  /-- The identity defect of a tensor product of nets has the factors of the identity defects. -/
  id₁ : ∀ (A B : FiniteNet) a b, HEq a A → HEq b B →
    ∃ f : (⟨_, _, Defect.identity (T.net A B)⟩ : DefectObj) ⟶
        ⟨_, _, T.defect ⟨A, A, Defect.identity A⟩ ⟨B, B, Defect.identity B⟩⟩,
      HEq (comparison C.id₁ (𝟙 (tensor _ a b))) f ∧ ∀ I : BiInterval,
        IsTensorMap ((T.product₀ A B).iso I.oriented) ((T.product₁ _ _).iso I)
          (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) (f.iso.hom I)
  /-- In a fusion of tensor products of defects, the maps of the two defects are the tensor products
  of those of the factors. -/
  hcomp : ∀ {A B N A' B' N' : FiniteNet} (D : Defect A B) (E : Defect B N) (D' : Defect A' B')
    (E' : Defect B' N') x y z κ, HEq x.fst (⟨A, B, D⟩ : DefectObj) →
      HEq x.snd (⟨B, N, E⟩ : DefectObj) → HEq y.fst (⟨A', B', D'⟩ : DefectObj) →
        HEq y.snd (⟨B', N', E'⟩ : DefectObj) →
          IsTensorPair C.t₀ C.s₀ (x := x) (y := y) (z := z) κ →
    ∃ f : (⟨_, _, O.comp (T.defect ⟨A, B, D⟩ ⟨A', B', D'⟩) (T.defect ⟨B, N, E⟩ ⟨B', N', E'⟩)⟩ :
          DefectObj) ⟶ ⟨_, _, T.defect ⟨A, N, O.comp D E⟩ ⟨A', N', O.comp D' E'⟩⟩,
      HEq (comparison C.hcomp κ) f ∧ ∀ I,
        IsTensorMap ((T.product₁ ⟨A, B, D⟩ ⟨A', B', D'⟩).iso I.leftPart)
          ((T.product₁ ⟨A, N, O.comp D E⟩ ⟨A', N', O.comp D' E'⟩).iso I) ((O.fusion D E).left I)
          ((O.fusion D' E').left I) ((f.iso.hom I).comp ((O.fusion _ _).left I)) ∧
        IsTensorMap ((T.product₁ ⟨B, N, E⟩ ⟨B', N', E'⟩).iso I.rightPart)
          ((T.product₁ ⟨A, N, O.comp D E⟩ ⟨A', N', O.comp D' E'⟩).iso I) ((O.fusion D E).right I)
          ((O.fusion D' E').right I) ((f.iso.hom I).comp ((O.fusion _ _).right I))
  /-- The vacuum sector of a tensor product is the tensor product of the vacuum sectors. -/
  id₂ : ∀ (X Y : DefectObj) x y, HEq x X → HEq y Y →
    ∃ (f : (⟨_, _, _, _, O.vacuum (T.defect X Y)⟩ : SectorObj) ⟶ ⟨_, _, _, _,
          T.sector ⟨_, _, _, _, O.vacuum X.defect⟩ ⟨_, _, _, _, O.vacuum Y.defect⟩⟩) (V : _),
      HEq (comparison C.id₂ (𝟙 (tensor _ x y))) f ∧ IsVacuumTensor T O X Y V ∧
        ∀ v, T.space _ _ (f.toCLM v) = V v
  /-- A vertical fusion of tensor products of sectors is the tensor product of the fusions. -/
  vcomp : ∀ {A B A' B' : FiniteNet} {D E F : Defect A B} {D' E' F' : Defect A' B'}
    (H : DefectSector D E) (K : DefectSector E F) (H' : DefectSector D' E')
    (K' : DefectSector E' F') x y z κ, HEq x.fst (⟨A, B, D, E, H⟩ : SectorObj) →
      HEq x.snd (⟨A, B, E, F, K⟩ : SectorObj) → HEq y.fst (⟨A', B', D', E', H'⟩ : SectorObj) →
        HEq y.snd (⟨A', B', E', F', K'⟩ : SectorObj) →
          IsTensorPair C.t₁ C.s₁ (x := x) (y := y) (z := z) κ →
    ∃ (f : (⟨_, _, _, _, O.vertical (T.sector ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
          (T.sector ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩)⟩ : SectorObj) ⟶ ⟨_, _, _, _,
            T.sector ⟨_, _, _, _, O.vertical H K⟩ ⟨_, _, _, _, O.vertical H' K'⟩⟩) (w : _),
      HEq (comparison C.vcomp κ) f ∧
        IsTensorStandard ((T.product₁ ⟨A, B, E⟩ ⟨A', B', E'⟩).iso standard) w ∧
          IsVerticalInterchange (O.verticalFusion H K) (O.verticalFusion H' K')
            (O.verticalFusion _ _) w (T.space _ _) (T.space _ _) (T.space _ _) f.toCLM
  /-- A right whisker of tensor products is the tensor product of the whiskers. -/
  whiskerR : ∀ {A B N A' B' N' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
    (H : DefectSector D E) (G : Defect B N) (H' : DefectSector D' E') (G' : Defect B' N') x y z κ,
      HEq x.fst (⟨A, B, D, E, H⟩ : SectorObj) → HEq x.snd (⟨B, N, G⟩ : DefectObj) →
        HEq y.fst (⟨A', B', D', E', H'⟩ : SectorObj) → HEq y.snd (⟨B', N', G'⟩ : DefectObj) →
          IsTensorPair (C.t₁ ≫ C.t₀) C.s₀ (x := x) (y := y) (z := z) κ →
    ∃ (f : (⟨_, _, _, _, O.whiskerRight (T.sector ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
          (T.defect ⟨B, N, G⟩ ⟨B', N', G'⟩)⟩ : SectorObj) ⟶ ⟨_, _, _, _,
            T.sector ⟨_, _, _, _, O.whiskerRight H G⟩ ⟨_, _, _, _, O.whiskerRight H' G'⟩⟩) (w : _)
        (V : _),
      HEq (comparison C.whiskerR κ) f ∧
        IsTensorStandard ((T.product₀ B B').iso gluingInterval) w ∧
          IsVacuumTensor T O ⟨B, N, G⟩ ⟨B', N', G'⟩ V ∧
            IsHorizontalInterchange (O.rightFusion H G) (O.rightFusion H' G') (O.rightFusion _ _) w
              (T.space _ _) V (T.space _ _) f.toCLM
  /-- A left whisker of tensor products is the tensor product of the whiskers. -/
  whiskerL : ∀ {A B N A' B' N' : FiniteNet} {E F : Defect B N} {E' F' : Defect B' N'}
    (D : Defect A B) (H : DefectSector E F) (D' : Defect A' B') (H' : DefectSector E' F') x y z κ,
      HEq x.fst (⟨A, B, D⟩ : DefectObj) → HEq x.snd (⟨B, N, E, F, H⟩ : SectorObj) →
        HEq y.fst (⟨A', B', D'⟩ : DefectObj) → HEq y.snd (⟨B', N', E', F', H'⟩ : SectorObj) →
          IsTensorPair C.t₀ (C.s₁ ≫ C.s₀) (x := x) (y := y) (z := z) κ →
    ∃ (f : (⟨_, _, _, _, O.whiskerLeft (T.defect ⟨A, B, D⟩ ⟨A', B', D'⟩)
          (T.sector ⟨B, N, E, F, H⟩ ⟨B', N', E', F', H'⟩)⟩ : SectorObj) ⟶ ⟨_, _, _, _,
            T.sector ⟨_, _, _, _, O.whiskerLeft D H⟩ ⟨_, _, _, _, O.whiskerLeft D' H'⟩⟩) (w : _)
        (V : _),
      HEq (comparison C.whiskerL κ) f ∧
        IsTensorStandard ((T.product₀ B B').iso gluingInterval) w ∧
          IsVacuumTensor T O ⟨A, B, D⟩ ⟨A', B', D'⟩ V ∧
            IsHorizontalInterchange (O.leftFusion D H) (O.leftFusion D' H') (O.leftFusion _ _) w
              V (T.space _ _) (T.space _ _) f.toCLM
  /-- Read as vacuum sectors, the identity sectors of a tensor product are the tensor products of
  the identity sectors. -/
  identities : ∃ (Φ : ℝ → ℝ)
    (u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space)
    (v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space)
    (F G : DefectObj ⥤ SectorObj),
    (IsLeftUnitFunctor O Φ u F ∧ IsRightUnitFunctor O (fun s => -Φ (-s)) v G ∧
      HEq C.leftId.toFunctor F ∧ HEq C.rightId.toFunctor G) ∧
    ∀ (X Y : DefectObj) x y, HEq x X → HEq y Y →
      ∃ (f : (⟨_, _, _, _, O.leftUnit (T.defect X Y)⟩ : SectorObj) ⟶ ⟨_, _, _, _,
            T.sector ⟨_, _, _, _, O.leftUnit X.defect⟩ ⟨_, _, _, _, O.leftUnit Y.defect⟩⟩)
        (g : (⟨_, _, _, _, O.rightUnit (T.defect X Y)⟩ : SectorObj) ⟶ ⟨_, _, _, _,
            T.sector ⟨_, _, _, _, O.rightUnit X.defect⟩ ⟨_, _, _, _, O.rightUnit Y.defect⟩⟩)
        (V : _),
        HEq (comparison C.leftId (𝟙 (tensor _ x y))) f ∧
          HEq (comparison C.rightId (𝟙 (tensor _ x y))) g ∧ IsVacuumTensor T O X Y V ∧ ∀ a b,
            T.space _ _ (f.toCLM (u _ (V.symm (tensorVector a b)))) = tensorVector (u _ a) (u _ b) ∧
            T.space _ _ (g.toCLM (v _ (V.symm (tensorVector a b)))) = tensorVector (v _ a) (v _ b)

end FurtherNotions.ConformalNets

end
