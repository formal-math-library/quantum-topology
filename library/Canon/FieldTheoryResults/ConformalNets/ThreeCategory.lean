/-
The dicategory of conformal nets, defects and sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFunctors
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps
import Canon.FieldTheoryResults.ConformalNets.Functors
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.IdentityCells
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal
import Canon.FieldTheoryResults.Dicategory.Forget
import Mathlib.CategoryTheory.Category.Cat

/-!
# The dicategory of conformal nets, defects and sectors

We say when a dicategory object is that of finite conformal nets, defects and sectors for given
choices of fusions, vacuum sectors and identity sectors: its categories of cells are the three
categories, its structure functors are the operations, and its unit, associativity, expansion and
interchange cells are the canonical maps.

## Main definitions

* `FieldTheoryResults.ConformalNets.HasNetCells`, `FieldTheoryResults.ConformalNets.HasNetTensorCells`: the objects of
  cells.
* `FieldTheoryResults.ConformalNets.HasNetMorphisms`: the morphisms of the associated tricategory.
* `FieldTheoryResults.ConformalNets.HasNetOperations`: the structure functors.
* `FieldTheoryResults.ConformalNets.IsNetsDicategory`: the dicategory of nets, defects and sectors.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FurtherTheory.ConformalNets
open Supplements.ConformalNets

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open Dicategory in
/-- The categories of cells of `C` are those of finite conformal nets, defects and sectors, with
their forgetful functors as sources and targets.

See more: bdh-conformal-nets-iv p.5
Convention: these are the cells of the dicategory object in categories; those with tensor products are in `HasNetTensorCells`. -/
structure HasNetCells (C : Cells ConcreteTwoCategory.cat.{1, 0}) : Prop where
  /-- The three categories, then the four functors. -/
  eq : (Cat.of C.C₀.carrier = Cat.of FiniteNet ∧ Cat.of C.C₁.carrier = Cat.of DefectObj ∧
      Cat.of C.C₂.carrier = Cat.of SectorObj) ∧
    HEq C.s₀.toFunctor DefectObj.srcFunctor ∧ HEq C.t₀.toFunctor DefectObj.tgtFunctor ∧
      HEq C.s₁.toFunctor SectorObj.upperFunctor ∧ HEq C.t₁.toFunctor SectorObj.lowerFunctor

open ConcreteTwoCategory (Hom)

open Dicategory in
/-- Finite conformal nets, defects and sectors, each with the symmetric monoidal structure of the
spatial tensor products `T`, are the three objects of cells of `C`, and its sources and targets are
the symmetric monoidal functors between them. The choice of `T` is harmless: for two choices the
identity functor is symmetric monoidal in exactly one way that keeps the factors
(`FieldTheoryResults.ConformalNets.TensorStructureTests.existsUnique_braided_nets`, and the same for defects
and sectors).

See more: bdh-conformal-nets-iv p.5
Convention: the spatial tensor products with their identifications are the data `T`, none is chosen once and for all. These are the objects of cells alone; the operations and coherence cells of the dicategory object are in `IsNetsDicategory`. -/
structure HasNetTensorCells (T : SpatialTensor)
    (C : Cells ConcreteTwoCategory.smc.{1, 0}) : Prop where
  /-- The three objects, then the four symmetric monoidal functors. -/
  eq : (C.C₀ = T.netObj ∧ C.C₁ = T.defectObj ∧ C.C₂ = T.sectorObj) ∧
    HEq C.s₀ (Hom.mk (X := T.defectObj) (Y := T.netObj) DefectObj.srcFunctor T.srcBraided) ∧
      HEq C.t₀ (Hom.mk (X := T.defectObj) (Y := T.netObj) DefectObj.tgtFunctor T.tgtBraided) ∧
        HEq C.s₁
            (Hom.mk (X := T.sectorObj) (Y := T.defectObj) SectorObj.upperFunctor T.upperBraided) ∧
          HEq C.t₁
            (Hom.mk (X := T.sectorObj) (Y := T.defectObj) SectorObj.lowerFunctor T.lowerBraided)

open Dicategory in
/-- In the tricategory associated with `C` the objects are finite nets, the 1-morphisms the
defects, the 2-morphisms the sectors and the 3-morphisms the intertwiners, composed as maps. With
the tricategory of a dicategory object this is a theorem: nets, defects, sectors and intertwiners
are its objects and its 1-, 2- and 3-morphisms
(`FieldTheoryResults.ConformalNets.HasNetMorphisms.exists_equiv_tricategory`).

See more: bdh-conformal-nets-iv p.5
Convention: the tricategory is given by its morphisms, the 3-morphisms being the morphisms of 2-cells over identities of both ends. -/
structure HasNetMorphisms {K : ConcreteTwoCategory.{1, 0}} (C : Cells K) : Prop where
  /-- The objects of the tricategory are finite nets, and its cells come from the three categories
  of nets, defects and sectors. -/
  cells : HasNetCells C.forget
  /-- The 1-morphisms are defects. -/
  oneCell : ∀ (A B : FiniteNet) a b, HEq a A → HEq b B →
    ∃ e : C.OneCell a b ≃ Defect A B, ∀ x, HEq x.1 (⟨A, B, e x⟩ : DefectObj)
  /-- The 2-morphisms are sectors. -/
  twoCell : ∀ {A B : FiniteNet} (D E : Defect A B) d d',
    HEq d (⟨A, B, D⟩ : DefectObj) → HEq d' (⟨A, B, E⟩ : DefectObj) →
      ∃ e : C.TwoCell d d' ≃ DefectSector D E,
        ∀ x, HEq x.1 (⟨A, B, D, E, e x⟩ : SectorObj)
  /-- The 3-morphisms are intertwiners, with composition that of maps. -/
  threeCell : ∃ e : ∀ {A B : FiniteNet} {D E : Defect A B} (H K : DefectSector D E) h k,
      HEq h (⟨A, B, D, E, H⟩ : SectorObj) → HEq k (⟨A, B, D, E, K⟩ : SectorObj) →
        C.ThreeCell h k ≃ Sector.Hom H.sector K.sector,
    (∀ {A B : FiniteNet} {D E : Defect A B} (H K : DefectSector D E) h k hh hk x,
      ∃ m : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, K⟩,
        HEq x.1 m ∧ m.toCLM = (e H K h k hh hk x).toCLM) ∧
    ∀ {A B : FiniteNet} {D E : Defect A B} (H K L : DefectSector D E) h k l hh hk hl x y,
      (e H L h l hh hl (x.comp y)).toCLM =
        (e K L k l hk hl y).toCLM ∘L (e H K h k hh hk x).toCLM

open Dicategory in
/-- The structure functors of `C` are those of finite conformal nets, defects and sectors for the
choices `O`: the categories of cells are theirs, identities and compositions are identity defects,
fusion of defects, vacuum sectors, Connes fusion, the two whiskers and identity sectors, the right
ones twisted by the reflection of the collapse that twists the left ones. The functors that the
source constructs have this property (`FurtherTheory.ConformalNets.hasNetOperations`). They respect
the factors of tensor products (`FurtherNotions.ConformalNets.hasTensorOperations`), which determines
their symmetric monoidal structures (`FurtherNotions.ConformalNets.hasTensorOperations_unique`).

See more: bdh-conformal-nets-iv p.11
See more: bdh-conformal-nets-iv p.12
See more: bdh-conformal-nets-iv p.14
See more: bdh-conformal-nets-iv p.15
Convention: the functors are compared without their monoidal structures, which are those of `C`. Half circles are centred at `0`, so the reflection `3 - Φ(4 - x)` of the source reads `-Φ(-s)`; a collapse is given on the upper half, the only one that it twists, and by reflection below. -/
structure HasNetOperations (O : FieldTheoryResults.ConformalNets.Operations)
    {K : ConcreteTwoCategory.{1, 0}} (C : Dicategory.Operations K) : Prop where
  /-- The cells are nets, defects and sectors. -/
  cells : HasNetCells C.toCells.forget
  /-- The horizontal identity is the identity defect. -/
  id₁ : HEq C.id₁.toFunctor identityFunctor
  /-- Horizontal composition of defects is fusion. -/
  hcomp : ∃ F : DefectPairs ⥤ DefectObj, HEq C.hcomp.toFunctor F ∧ IsDefectFusionFunctor O.fusion F
  /-- The vertical identity is the vacuum sector. -/
  id₂ : ∃ F : DefectObj ⥤ SectorObj, HEq C.id₂.toFunctor F ∧ IsVacuumFunctor O F
  /-- Vertical composition is Connes fusion. -/
  vcomp : ∃ F : SectorPairs ⥤ SectorObj, HEq C.vcomp.toFunctor F ∧ IsVerticalFusionFunctor O F
  /-- The right whisker is fusion with a vacuum sector. -/
  whiskerR : ∃ F : RightWhiskerPairs ⥤ SectorObj,
    HEq C.whiskerR.toFunctor F ∧ IsRightWhiskerFunctor O F
  /-- The left whisker is fusion with a vacuum sector. -/
  whiskerL : ∃ F : LeftWhiskerPairs ⥤ SectorObj,
    HEq C.whiskerL.toFunctor F ∧ IsLeftWhiskerFunctor O F
  /-- The upper left identity twists by a collapse, the upper right one by its reflection. -/
  identities : ∃ (Φ : ℝ → ℝ)
    (u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space)
    (v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space)
    (F G : DefectObj ⥤ SectorObj), IsLeftUnitFunctor O Φ u F ∧
      IsRightUnitFunctor O (fun s => -Φ (-s)) v G ∧ HEq C.leftId.toFunctor F ∧
        HEq C.rightId.toFunctor G

/-- The structure functors of `C` are those of nets, both vertical identity expansions are the
`1 ⊠ 1` isomorphism, and the dewhiskers, the switch and the associators of two right and of two left
whiskers are the maps that the source builds from it and the associativity of Connes fusion.

See more: bdh-conformal-nets-iv p.18
See more: bdh-conformal-nets-iv p.21
See more: bdh-conformal-nets-iv p.23
See more: bdh-conformal-nets-iv p.24
Convention: these are the cells 2-4 to 2-10. The choices `O` have exactly one `1 ⊠ 1` isomorphism. -/
structure HasInterchangeCells (O : FieldTheoryResults.ConformalNets.Operations)
    {K : ConcreteTwoCategory.{1, 0}} (C : Dicategory.Transformations K) : Prop
    extends HasNetOperations O C.toOperations where
  /-- The two expansions are the `1 ⊠ 1` isomorphism `Ω`, and the right and the left dewhisker, the
  switch and the associators of two right and of two left whiskers are the maps built from it. -/
  vacuumFusion : ∃ Ω : VacuumFusion O,
    (∀ {A B B' : FiniteNet} (D : Defect A B) (E : Defect B B') x y e,
      HEq x (⟨A, B, D⟩ : DefectObj) → HEq y (⟨B, B', E⟩ : DefectObj) →
        ∃ f g, HEq (C.expandR x y e).hom f ∧ HEq (C.expandL x y e).hom g ∧
          IsVacuumExpansion O Ω D E f g) ∧
    (∀ {A B B' : FiniteNet} {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
      (L : DefectSector D₂ D₃) (E : Defect B B') h k y e eE,
      HEq h (⟨A, B, D₁, D₂, H⟩ : SectorObj) → HEq k (⟨A, B, D₂, D₃, L⟩ : SectorObj) →
        HEq y (⟨B, B', E⟩ : DefectObj) →
          ∃ f, HEq (C.dewhiskerR h k y e eE).hom f ∧ IsRightDewhiskerMap O Ω H L E f) ∧
    (∀ {A B B' : FiniteNet} (D : Defect A B) {E₁ E₂ E₃ : Defect B B'}
      (H : DefectSector E₁ E₂) (L : DefectSector E₂ E₃) x h k e eD,
      HEq x (⟨A, B, D⟩ : DefectObj) → HEq h (⟨B, B', E₁, E₂, H⟩ : SectorObj) →
        HEq k (⟨B, B', E₂, E₃, L⟩ : SectorObj) →
          ∃ f, HEq (C.dewhiskerL x h k e eD).hom f ∧ IsLeftDewhiskerMap O Ω D H L f) ∧
    (∀ {A B B' : FiniteNet} {D D' : Defect A B} {E E' : Defect B B'}
      (H : DefectSector D D') (L : DefectSector E E') h k e,
      HEq h (⟨A, B, D, D', H⟩ : SectorObj) → HEq k (⟨B, B', E, E', L⟩ : SectorObj) →
        ∃ f, HEq (C.switch h k e).hom f ∧ IsSwitchMap O H L f) ∧
    (∀ {A B B' N : FiniteNet} {D D' : Defect A B} (H : DefectSector D D')
      (E : Defect B B') (G : Defect B' N) h y z e e',
      HEq h (⟨A, B, D, D', H⟩ : SectorObj) → HEq y (⟨B, B', E⟩ : DefectObj) →
        HEq z (⟨B', N, G⟩ : DefectObj) →
          ∃ f, HEq (C.whiskerAssocR h y z e e').hom f ∧ IsRightWhiskerAssociatorMap O Ω H E G f) ∧
    ∀ {A B B' N : FiniteNet} (D : Defect A B) (E : Defect B B')
      {G G' : Defect B' N} (L : DefectSector G G') x y k e e',
      HEq x (⟨A, B, D⟩ : DefectObj) → HEq y (⟨B, B', E⟩ : DefectObj) →
        HEq k (⟨B', N, G, G', L⟩ : SectorObj) →
          ∃ f, HEq (C.whiskerAssocL x y k e e').hom f ∧ IsLeftWhiskerAssociatorMap O Ω D E L f

/-- `C` has the cells, the structure functors and the coherence cells of the dicategory object in
symmetric monoidal categories of finite conformal nets, defects and sectors, for the choices `O`:
nets, defects and sectors have their spatial tensor products, the unit and associativity cells of
vertical fusion and the associator of defects are the canonical ones, both vertical identity
expansions are the `1 ⊠ 1` isomorphism, and the dewhiskers, the switch, the whisker associators and
the cells made of identity sectors are the maps that the source builds from it. The switch goes
through the horizontal fusion of two sectors, to which two whiskers composed vertically are thus
isomorphic.

See more: bdh-conformal-nets-iv p.17
See more: bdh-conformal-nets-iv p.18
See more: bdh-conformal-nets-iv p.24
Convention: the monoidal structures of the structure functors are those of `C`. The collapse, the identifications of vacuum sectors with identity sectors and the element that gives the flips, picked in the source, are any. -/
structure IsNetsDicategory (O : FieldTheoryResults.ConformalNets.Operations)
    (C : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}) : Prop where
  /-- The structure functors are those of nets, the expansions are the `1 ⊠ 1` isomorphism, and the
  cells built from it are those of the source. -/
  interchange : HasInterchangeCells O C
  /-- The top identity is the unitor. -/
  topId : ∀ {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) x,
    HEq x (⟨A, B, D, E, H⟩ : SectorObj) →
      ∃ f, HEq (C.topId x).hom f ∧ IsTopUnitMap O H f
  /-- The bottom identity is the unitor. -/
  bottomId : ∀ {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) x,
    HEq x (⟨A, B, D, E, H⟩ : SectorObj) →
      ∃ f, HEq (C.bottomId x).hom f ∧ IsBottomUnitMap O H f
  /-- The vertical associator is that of Connes fusion. -/
  vassoc : ∀ {A B : FiniteNet} {D E F G : Defect A B} (H : DefectSector D E)
    (L : DefectSector E F) (M : DefectSector F G) x y z e e',
    HEq x (⟨A, B, D, E, H⟩ : SectorObj) → HEq y (⟨A, B, E, F, L⟩ : SectorObj) →
      HEq z (⟨A, B, F, G, M⟩ : SectorObj) →
        ∃ f, HEq (C.vassoc x y z e e').hom f ∧ IsFusionAssociatorMap O H L M f
  /-- The associator of defects lies over identities of nets and matches the maps of the three
  defects. -/
  hassoc : ∀ {A B B' N : FiniteNet} (D : Defect A B) (E : Defect B B') (G : Defect B' N)
    x y z e e',
    HEq x (⟨A, B, D⟩ : DefectObj) → HEq y (⟨B, B', E⟩ : DefectObj) →
      HEq z (⟨B', N, G⟩ : DefectObj) →
        ∃ (f : (⟨A, N, O.comp (O.comp D E) G⟩ : DefectObj) ⟶
            ⟨A, N, O.comp D (O.comp E G)⟩)
          (α : DefectIsoOver (NetIso.id A.net) (NetIso.id N.net) (O.comp (O.comp D E) G).net
            (O.comp D (O.comp E G)).net),
          HEq (C.hassoc x y z e e').hom f ∧
            (DefectObj.srcFunctor.map f = 𝟙 A ∧ DefectObj.tgtFunctor.map f = 𝟙 N) ∧
            (∀ I y, f.iso.hom I y = α.hom I y) ∧
            BicolouredNet.IsAssociator (O.fusion D E) (O.fusion (O.comp D E) G) (O.fusion E G)
              (O.fusion D (O.comp E G)) α
  /-- The associator of a left and a right whisker. -/
  whiskerAssocM : ∀ {A B B' N : FiniteNet} (D : Defect A B) {E E' : Defect B B'}
    (H : DefectSector E E') (G : Defect B' N) x h z e e',
    HEq x (⟨A, B, D⟩ : DefectObj) → HEq h (⟨B, B', E, E', H⟩ : SectorObj) →
      HEq z (⟨B', N, G⟩ : DefectObj) →
        ∃ f, HEq (C.whiskerAssocM x h z e e').hom f ∧ IsMiddleWhiskerAssociatorMap O D H G f
  /-- The passes, the identity expansions, the flip and the swap are those of nets. -/
  identityCells : HasIdentityCells O C
  /-- The objects of cells are nets, defects and sectors with spatial tensor products. -/
  tensor : ∃ T : SpatialTensor, HasNetTensorCells T C.toCells

/-- The structure functors of a dicategory of nets are those of nets. -/
theorem IsNetsDicategory.operations {O : FieldTheoryResults.ConformalNets.Operations}
    {C : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}} (h : IsNetsDicategory O C) :
    HasNetOperations O C.toOperations :=
  h.interchange.toHasNetOperations

end FieldTheoryResults.ConformalNets
