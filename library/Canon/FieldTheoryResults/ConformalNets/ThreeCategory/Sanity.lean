/-
Tests for the dicategory of conformal nets, defects and sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.IdentityCells.Sanity
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Interchange.Sanity
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps.Sanity
import Canon.FieldTheoryResults.ConformalNets.Functors.Sanity
import Canon.FieldTheoryResults.ConformalNets.Fused.Sanity
import Canon.FieldTheoryResults.ConformalNets.TensorStructure.Sanity
import Canon.FieldTheoryResults.ConformalNets.VacuumFusion.Sanity
import Canon.Lemmas.FurtherTheory.ConformalNets.NetsTransformations
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible
import Canon.Lemmas.Supplements.ConformalNets.Collapses
import Canon.Lemmas.RefinedNotions.ConformalNets.InjectiveFusion
import Canon.Lemmas.FurtherTheory.ConformalNets.TrivialComposites
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.NetMorphisms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CellExamples
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CellFibrations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.NegatedUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationsExamples
import Canon.Lemmas.FieldTheoryResults.ConformalNets.PointTransformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorWitness
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TwistedCells
import Canon.Lemmas.FurtherTheory.ConformalNets.VacuumMorphisms
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeUnique
import Canon.Lemmas.FurtherNotions.ConformalNets.NegatedInterchange
import Canon.Lemmas.FurtherNotions.ConformalNets.OperationChoices
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedAssociator
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedCells
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedPass
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedSymmetry
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedTopIdentity
import Canon.Lemmas.FurtherNotions.ConformalNets.DoubledUnits

/-!
# Tests for the dicategory of conformal nets

The three categories with their forgetful functors are objects of cells; those of a point, those
with upper and lower defects exchanged, and some with the white nets twisted on isomorphisms are
not; with signs in the symmetry of sectors, as for super vector spaces, they are not those of
spatial tensor products.

Structure functors of nets exist, and the choices determine them, the identity sectors up to natural
isomorphisms. Sectors are composed by Connes fusion over the middle defect: on finite sets this is
the fibre product, not the tensor product, a whisker counts points over the middle net, and identity
sectors count the points of the defect. Defects of finite sets over different points of the middle
net have the composite zero, so there are defects with zero algebras. Those whose maps are all
injective include the identities and are closed under composition. On an identity 2-cell the upper
half is the commutant of the lower half. With zero spaces for the vacuum sectors they are none.

They are part of a dicategory of nets, and the choices determine all its cells but those made of
identity sectors: the expansions are associative, and the switch goes through the horizontal fusion
of the two sectors. With signs on the top identity, the vertical associator or the right identity
pass, which keep the data natural and symmetric monoidal, they are no dicategory of nets; nor are
they with one or both expansions, a dewhisker, the switch or an associator of two right or two left
whiskers negated, or with signs on the dewhisker or the switch of sectors between different defects,
which change nothing on vacuum sectors.

The 1-morphisms of nets are the defects, and a morphism of sectors that exchanges defects is no
3-morphism. Every sector is a 2-morphism, every intertwiner a 3-morphism, composed as maps, and a
3-morphism from a vacuum sector to itself is the action of a central element of the upper half.

Little freedom is left in the monoidal structures of the structure functors: that of the horizontal
identity is unique, that of the vertical identity is so up to central elements, and those of the
other functors to sectors are up to 3-morphisms.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.ThreeCategoryTests

open CategoryTheory ConformalNet
open CellExamples (pointCells monoidalPointCells)

/-- The objects of cells formed by nets, defects and sectors. -/
def netCells : Dicategory.Cells ConcreteTwoCategory.cat.{1, 0} where
  C₀ := ⟨FiniteNet, PUnit.unit⟩
  C₁ := ⟨DefectObj, PUnit.unit⟩
  C₂ := ⟨SectorObj, PUnit.unit⟩
  s₀ := ⟨DefectObj.srcFunctor, PUnit.unit⟩
  t₀ := ⟨DefectObj.tgtFunctor, PUnit.unit⟩
  s₁ := ⟨SectorObj.upperFunctor, PUnit.unit⟩
  t₁ := ⟨SectorObj.lowerFunctor, PUnit.unit⟩
  target_source := rfl
  target_target := rfl
  isIso₀ := fun f => IsGroupoid.all_isIso f
  isIso₁ := fun f => IsGroupoid.all_isIso f
  fibration₁ := fun D => exists_lift_defect D
  fibration₂ := fun h {D E} φ ψ hs ht => exists_lift_sector h φ ψ
    (by obtain ⟨e₀, e, w⟩ := hs
        exact ⟨e.symm, (congrArg (· ≫ eqToHom e.symm) w).trans (by simp; rfl)⟩)
    (by obtain ⟨e₀, e, w⟩ := ht
        exact ⟨e.symm, (congrArg (· ≫ eqToHom e.symm) w).trans (by simp; rfl)⟩)

/-- **Nets, defects and sectors are cells of nets.** -/
theorem hasNetCells_netCells : HasNetCells netCells :=
  ⟨⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩

/-- **The cells of a point are not nets, defects and sectors.** -/
theorem not_hasNetCells_point : ¬HasNetCells pointCells :=
  fun h => CellExamples.catOf_point_ne h.eq.1.1

/-- **The cells of a point are no symmetric monoidal categories of nets, defects and sectors.** -/
theorem not_hasNetTensorCells_point (T : SpatialTensor) :
    ¬HasNetTensorCells T monoidalPointCells := fun h =>
  CellExamples.catOf_point_ne
    (congrArg (fun X : ConcreteTwoCategory.smc.{1, 0}.Obj => Cat.of X.carrier) h.eq.1.1)

/-- **Structure functors on the cells of a point are those of no nets.** -/
theorem not_hasNetOperations_point (O : Operations)
    (C : Dicategory.Operations ConcreteTwoCategory.cat.{1, 0})
    (hC : C.toCells = pointCells) : ¬HasNetOperations O C :=
  fun h => not_hasNetCells_point (hC ▸ h.cells)

/-- **Data on the cells of a point are those of no nets.** -/
theorem not_isNetsDicategory_point (O : Operations)
    (C : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0})
    (hC : C.toCells = monoidalPointCells) : ¬IsNetsDicategory O C :=
  fun h => h.tensor.elim fun T hT => not_hasNetTensorCells_point T (hC ▸ hT)

/-- **Cells that are the symmetric monoidal categories are in particular the categories.** -/
theorem hasNetCells_of_hasNetTensorCells {T : SpatialTensor}
    {C : Dicategory.Cells ConcreteTwoCategory.smc.{1, 0}} (h : HasNetTensorCells T C) :
    HasNetCells C.forget := by
  obtain ⟨C₀, C₁, C₂, s₀, t₀, s₁, t₁, _, _, _, _, _, _⟩ := C
  obtain ⟨⟨h₀, h₁, h₂⟩, a, b, c, d⟩ := h
  cases h₀; cases h₁; cases h₂
  obtain rfl := eq_of_heq a
  obtain rfl := eq_of_heq b
  obtain rfl := eq_of_heq c
  obtain rfl := eq_of_heq d
  exact ⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

section CellsOfNets

variable {K : ConcreteTwoCategory.{1, 0}} {C : Dicategory.Operations K}

/-- A 1-cell is a defect between the nets that are its source and target. -/
theorem exists_defect (hC : HasNetCells C.toCells.forget) (x : C.C₁.carrier) :
    ∃ (A B : FiniteNet) (D : Defect A B), HEq x (⟨A, B, D⟩ : DefectObj) ∧ HEq (C.src₀ x) A ∧
      HEq (C.tgt₀ x) B := by
  obtain ⟨⟨h₀, h₁, h₂⟩, a, b, -, -⟩ := hC
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _,
    _, _, _, _, _⟩ := C
  cases h₀
  cases h₁
  obtain rfl := eq_of_heq a
  obtain rfl := eq_of_heq b
  exact ⟨_, _, _, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- A 2-cell is a sector between the defects that are its source and target. -/
theorem exists_sector (hC : HasNetCells C.toCells.forget) (h : C.C₂.carrier) :
    ∃ (A B : FiniteNet) (D E : Defect A B) (H : DefectSector D E),
      HEq h (⟨A, B, D, E, H⟩ : SectorObj) ∧ HEq (C.src₁ h) (⟨A, B, D⟩ : DefectObj) ∧
        HEq (C.tgt₁ h) (⟨A, B, E⟩ : DefectObj) := by
  obtain ⟨⟨h₀, h₁, h₂⟩, -, -, a, b⟩ := hC
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _,
    _, _, _, _, _⟩ := C
  cases h₁
  cases h₂
  obtain rfl := eq_of_heq a
  obtain rfl := eq_of_heq b
  exact ⟨_, _, _, _, _, HEq.rfl, HEq.rfl, HEq.rfl⟩

variable (hC : HasNetCells C.toCells.forget) {A B : FiniteNet} {D E : Defect A B}

include hC

/-- The source and the target of a defect. -/
theorem ends_defect {x : C.C₁.carrier} (hx : HEq x (⟨A, B, D⟩ : DefectObj)) :
    HEq (C.src₀ x) A ∧ HEq (C.tgt₀ x) B := by
  obtain ⟨A', B', D', hx', hs, ht⟩ := exists_defect hC x
  cases eq_of_heq (hx'.symm.trans hx)
  exact ⟨hs, ht⟩

/-- A 1-cell that starts at the target of another is a defect of that net. -/
theorem exists_next_defect {x y : C.C₁.carrier} (hx : HEq x (⟨A, B, D⟩ : DefectObj))
    (e : C.tgt₀ x = C.src₀ y) :
    ∃ (N : FiniteNet) (G : Defect B N), HEq y (⟨B, N, G⟩ : DefectObj) := by
  obtain ⟨B', N, G, hy, hs, -⟩ := exists_defect hC y
  cases eq_of_heq (hs.symm.trans ((heq_of_eq e.symm).trans (ends_defect hC hx).2))
  exact ⟨N, G, hy⟩

/-- A 2-cell that starts at the defect `D` is a sector from it. -/
theorem exists_next_sector {h : C.C₂.carrier} {x : C.C₁.carrier}
    (hx : HEq x (⟨A, B, D⟩ : DefectObj)) (e : x = C.src₁ h) :
    ∃ (F : Defect A B) (L : DefectSector D F), HEq h (⟨A, B, D, F, L⟩ : SectorObj) ∧
      HEq (C.tgt₁ h) (⟨A, B, F⟩ : DefectObj) := by
  obtain ⟨A', B', D', F, L, hh, hs, ht⟩ := exists_sector hC h
  cases eq_of_heq (hs.symm.trans ((heq_of_eq e.symm).trans hx))
  exact ⟨F, L, hh, ht⟩

end CellsOfNets

/-- A 3-morphism between two sectors is the identity on both defects. -/
theorem threeCell_spec {A B : FiniteNet} {D E : Defect A B} {H K : DefectSector D E}
    (x : netCells.ThreeCell (⟨A, B, D, E, H⟩ : SectorObj) (⟨A, B, D, E, K⟩ : SectorObj)) :
    SectorObj.upperFunctor.map x.1 = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map x.1 = 𝟙 (⟨A, B, E⟩ : DefectObj) := by
  obtain ⟨e, he⟩ := x.2.1
  obtain ⟨e', he'⟩ := x.2.2
  exact ⟨he.trans (eqToHom_refl _ e), he'.trans (eqToHom_refl _ e')⟩

/-- 3-morphisms between two sectors are intertwiners. -/
def threeCellEquiv {A B : FiniteNet} {D E : Defect A B} (H K : DefectSector D E) :
    netCells.ThreeCell (⟨A, B, D, E, H⟩ : SectorObj) (⟨A, B, D, E, K⟩ : SectorObj) ≃
      Sector.Hom H.sector K.sector where
  toFun x :=
    let m : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, K⟩ := x.1
    have hs : m.src = NetIso.id A.net := congrArg DefectHom.src (threeCell_spec x).1
    have ht : m.tgt = NetIso.id B.net := congrArg DefectHom.tgt (threeCell_spec x).1
    have hu : ∀ I y, m.upper.hom I y = y := fun I y =>
      congrArg (fun f : DefectHom ⟨A, B, D⟩ ⟨A, B, D⟩ => f.iso.hom I y) (threeCell_spec x).1
    have hl : ∀ I y, m.lower.hom I y = y := fun I y =>
      congrArg (fun f : DefectHom ⟨A, B, E⟩ ⟨A, B, E⟩ => f.iso.hom I y) (threeCell_spec x).2
    { toCLM := m.toCLM
      comm_white := fun J h y => (m.comm_white J h y).trans (by rw [hs]; rfl)
      comm_black := fun J h y => (m.comm_black J h y).trans (by rw [ht]; rfl)
      comm_upper := fun I h y => (m.comm_upper I h y).trans (by rw [hu])
      comm_lower := fun I h y => (m.comm_lower I h y).trans (by rw [hl]) }
  invFun f :=
    ⟨({ src := NetIso.id A.net
        tgt := NetIso.id B.net
        upper := DefectIsoOver.id D.net
        lower := DefectIsoOver.id E.net
        toCLM := f.toCLM
        comm_white := f.comm_white
        comm_black := f.comm_black
        comm_upper := f.comm_upper
        comm_lower := f.comm_lower } : SectorHom ⟨A, B, D, E, H⟩ ⟨A, B, D, E, K⟩),
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  left_inv x := Subtype.ext <| SectorHom.ext (congrArg DefectHom.src (threeCell_spec x).1).symm
    (congrArg DefectHom.tgt (threeCell_spec x).1).symm
    (fun I y => (congrArg (fun f : DefectHom ⟨A, B, D⟩ ⟨A, B, D⟩ => f.iso.hom I y)
      (threeCell_spec x).1).symm)
    (fun I y => (congrArg (fun f : DefectHom ⟨A, B, E⟩ ⟨A, B, E⟩ => f.iso.hom I y)
      (threeCell_spec x).2).symm) rfl
  right_inv _ := rfl

/-- **The morphisms of the tricategory of nets are defects, sectors and intertwiners.** -/
theorem hasNetMorphisms_netCells : HasNetMorphisms netCells := by
  refine ⟨hasNetCells_netCells, fun A B a b ha hb => ?_, fun {A B} D E d d' hd hd' => ?_, ?_⟩
  · cases ha; cases hb
    exact ⟨{ toFun := fun ⟨⟨_, _, D⟩, h₁, h₂⟩ => h₂ ▸ h₁ ▸ D
             invFun := fun D => ⟨⟨A, B, D⟩, rfl, rfl⟩
             left_inv := fun ⟨⟨_, _, D⟩, h₁, h₂⟩ => by cases h₁; cases h₂; rfl
             right_inv := fun _ => rfl },
      fun ⟨⟨_, _, D⟩, h₁, h₂⟩ => by cases h₁; cases h₂; rfl⟩
  · cases hd; cases hd'
    exact ⟨{ toFun := fun ⟨⟨_, _, _, _, H⟩, h₁, h₂⟩ => by
               cases h₁; cases h₂; exact H
             invFun := fun H => ⟨⟨A, B, D, E, H⟩, rfl, rfl⟩
             left_inv := fun ⟨⟨_, _, _, _, H⟩, h₁, h₂⟩ => by cases h₁; cases h₂; rfl
             right_inv := fun _ => rfl },
      fun ⟨⟨_, _, _, _, H⟩, h₁, h₂⟩ => by cases h₁; cases h₂; rfl⟩
  · refine ⟨fun H K h k hh hk => eq_of_heq hh ▸ eq_of_heq hk ▸ threeCellEquiv H K, ?_, ?_⟩
    · intro A B D E H K h k hh hk x
      obtain rfl := eq_of_heq hh
      obtain rfl := eq_of_heq hk
      exact ⟨x.1, HEq.rfl, rfl⟩
    · intro A B D E H K L h k l hh hk hl x y
      obtain rfl := eq_of_heq hh
      obtain rfl := eq_of_heq hk
      obtain rfl := eq_of_heq hl
      rfl

/-- **The cells of a point have no defects for 1-morphisms.** -/
theorem not_hasNetMorphisms_point : ¬HasNetMorphisms pointCells := fun h =>
  not_hasNetCells_point h.cells

/-- The chosen symmetric monoidal categories of nets, defects and sectors as objects of cells. -/
def netTensorCells : Dicategory.Cells ConcreteTwoCategory.smc.{1, 0} where
  C₀ := spatialTensor.netObj
  C₁ := spatialTensor.defectObj
  C₂ := spatialTensor.sectorObj
  s₀ := ⟨DefectObj.srcFunctor, spatialTensor.srcBraided⟩
  t₀ := ⟨DefectObj.tgtFunctor, spatialTensor.tgtBraided⟩
  s₁ := ⟨SectorObj.upperFunctor, spatialTensor.upperBraided⟩
  t₁ := ⟨SectorObj.lowerFunctor, spatialTensor.lowerBraided⟩
  target_source := rfl
  target_target := rfl
  isIso₀ := netCells.isIso₀
  isIso₁ := netCells.isIso₁
  fibration₁ := netCells.fibration₁
  fibration₂ := netCells.fibration₂

/-- **The chosen symmetric monoidal categories are cells of nets with their tensor products.** -/
theorem hasNetTensorCells_netTensorCells : HasNetTensorCells spatialTensor netTensorCells :=
  ⟨⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩

/-- **Their categories are nets, defects and sectors with their morphisms.** -/
theorem hasNetCells_netTensorCells : HasNetCells netTensorCells.forget :=
  hasNetCells_of_hasNetTensorCells hasNetTensorCells_netTensorCells

/-- **An identity of sectors is a 3-morphism.** -/
theorem exists_threeCell_id (H : SectorObj) : ∃ x : netCells.ThreeCell H H, x.1 = 𝟙 H :=
  ⟨⟨𝟙 H, ⟨rfl, CategoryTheory.Functor.map_id _ _⟩,
    ⟨rfl, CategoryTheory.Functor.map_id _ _⟩⟩, rfl⟩

/-- **A morphism of sectors that exchanges the upper defect is no 3-morphism.** -/
theorem threeCell_ne_halfSwap
    (x : netCells.ThreeCell BasicTests.halfSectorObj BasicTests.halfSectorObj) :
    x.1 ≠ BasicTests.halfSwap := fun h => by
  obtain ⟨e, he⟩ := x.2.1
  exact BasicTests.upperFunctor_halfSwap_ne (h ▸ he.trans (eqToHom_refl _ e))

/-- **Cells with upper and lower defects exchanged are not those of nets.** -/
theorem not_hasNetCells_exchanged : ¬HasNetCells exchangedCells.forget := fun h =>
  upperFunctor_ne_lowerFunctor (eq_of_heq h.eq.2.2.2.1).symm

/-- **Nor are they with any tensor products.** -/
theorem not_hasNetTensorCells_exchanged (T : SpatialTensor) :
    ¬HasNetTensorCells T exchangedCells := fun h =>
  not_hasNetCells_exchanged (hasNetCells_of_hasNetTensorCells h)

/-- **With signs in the symmetry of sectors they are not those of spatial tensor products**,
although they are the categories of nets, defects and sectors. -/
theorem not_hasNetTensorCells_signed :
    HasNetCells FurtherNotions.ConformalNets.signedCells.forget ∧
      ∀ T : SpatialTensor, ¬HasNetTensorCells T FurtherNotions.ConformalNets.signedCells :=
  ⟨⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
    fun T h => FurtherNotions.ConformalNets.sectorObj_ne T h.eq.1.2.2.symm⟩

/-- **Data on cells with such signs are those of no nets.** -/
theorem not_isNetsDicategory_signed (O : Operations)
    (C : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0})
    (hC : C.toCells = FurtherNotions.ConformalNets.signedCells) : ¬IsNetsDicategory O C :=
  fun h => h.tensor.elim fun T hT => not_hasNetTensorCells_signed.2 T (hC ▸ hT)

/-- **They do not give the morphisms of the tricategory.** -/
theorem not_hasNetMorphisms_exchanged : ¬HasNetMorphisms exchangedCells := fun h =>
  not_hasNetCells_exchanged h.cells

/-- **Twisting the white nets on isomorphisms gives cells that are not those of nets.** -/
theorem exists_not_hasNetMorphisms_twisted :
    ∃ θ : ∀ A : FiniteNet, A ≅ A, ¬HasNetMorphisms (twistedCells θ) :=
  exists_netTwist_ne.imp fun _ hθ h =>
    hθ (congrArg (fun F => identityFunctor ⋙ F) (eq_of_heq h.cells.eq.2.1))

/-- **Data on exchanged cells are those of no nets.** -/
theorem not_hasNetOperations_exchanged (O : Operations)
    (C : Dicategory.Operations ConcreteTwoCategory.smc.{1, 0})
    (hC : C.toCells = exchangedCells) : ¬HasNetOperations O C :=
  fun h => not_hasNetCells_exchanged (hC ▸ h.cells)

/-- **Structure functors of nets exist.** -/
theorem exists_hasNetOperations :
    ∃ (O : FieldTheoryResults.ConformalNets.Operations)
      (C : Dicategory.Operations ConcreteTwoCategory.cat.{1, 0}), HasNetOperations O C := by
  obtain ⟨O⟩ := nonempty_operations
  obtain ⟨C, -, -⟩ := exists_choices O
  have key : ∀ {Φ Ψ : ℝ → ℝ}, Φ = Ψ → ∀ v F, IsRightUnitFunctor C.op Ψ v F →
    IsRightUnitFunctor C.op Φ v F := fun e _ _ h => e ▸ h
  exact ⟨C.op, OperationsExamples.operations C,
    ⟨⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩, HEq.rfl,
    ⟨_, HEq.rfl, C.op.isDefectFusionFunctor_compFunctor⟩, ⟨_, HEq.rfl, C.op.isVacuumFunctor⟩,
    ⟨_, HEq.rfl, C.op.isVerticalFusionFunctor_vertFunctor⟩,
    ⟨_, HEq.rfl, C.op.isRightWhiskerFunctor_whiskerRightFunctor⟩,
    ⟨_, HEq.rfl, C.op.isLeftWhiskerFunctor_whiskerLeftFunctor⟩,
    _, _, _, _, _, C.op.isLeftUnitFunctor C.gap.isLeftCollapse C.isLeftTwist,
    key C.gap.reflection_left _ _ (C.op.isRightUnitFunctor C.gap.isRightCollapse C.isRightTwist),
    HEq.rfl, HEq.rfl⟩

/-- **With zero spaces for the vacuum sectors they are no structure functors of nets**, whatever
the choices are. -/
theorem not_hasNetOperations_zeroVacuum : Nonempty Choices ∧
    ∀ C : Choices, ¬HasNetOperations C.op (OperationsExamples.zeroVacuumOperations C) := by
  refine ⟨nonempty_choices, fun C h => ?_⟩
  obtain ⟨F, hF, hV⟩ := h.id₂
  cases eq_of_heq hF
  exact OperationsExamples.not_isVacuumFunctor_zero C hV

section Operations

open FunctorsTests FusedTests FurtherNotions.ConformalNets GroupVonNeumann VonNeumannAlgebra
open scoped InnerProductSpace

variable {O : FieldTheoryResults.ConformalNets.Operations} {K : ConcreteTwoCategory.{1, 0}}
  {C C' : Dicategory.Operations K}

/-- **Identity sectors apart, the structure functors of nets are determined by the choices.** -/
theorem hasNetOperations_unique (h : HasNetOperations O C) (h' : HasNetOperations O C') :
    HEq C.id₁.toFunctor C'.id₁.toFunctor ∧ HEq C.hcomp.toFunctor C'.hcomp.toFunctor ∧
      HEq C.id₂.toFunctor C'.id₂.toFunctor ∧ HEq C.vcomp.toFunctor C'.vcomp.toFunctor ∧
        HEq C.whiskerR.toFunctor C'.whiskerR.toFunctor ∧
          HEq C.whiskerL.toFunctor C'.whiskerL.toFunctor := by
  obtain ⟨-, hi, ⟨_, hc, fc⟩, ⟨_, hv, fv⟩, ⟨_, ht, ft⟩, ⟨_, hr, fr⟩, ⟨_, hl, fl⟩, -⟩ := h
  obtain ⟨-, hi', ⟨_, hc', gc⟩, ⟨_, hv', gv⟩, ⟨_, ht', gt⟩, ⟨_, hr', gr⟩, ⟨_, hl', gl⟩, -⟩ := h'
  cases (existsUnique_isDefectFusionFunctor O).unique fc gc
  cases (existsUnique_isVacuumFunctor O).unique fv gv
  cases (existsUnique_isVerticalFusionFunctor O).unique ft gt
  cases (existsUnique_isRightWhiskerFunctor O).unique fr gr
  cases (existsUnique_isLeftWhiskerFunctor O).unique fl gl
  exact ⟨hi.trans hi'.symm, hc.trans hc'.symm, hv.trans hv'.symm, ht.trans ht'.symm,
    hr.trans hr'.symm, hl.trans hl'.symm⟩

/-- An isomorphism of functors to sectors that lies over the identities of the defects. -/
def IsOverEqualities {F G : DefectObj ⥤ SectorObj} (σ : F ≅ G) : Prop :=
  ∀ X, (∃ h, SectorObj.upperFunctor.map (σ.hom.app X) = eqToHom h) ∧
    ∃ h, SectorObj.lowerFunctor.map (σ.hom.app X) = eqToHom h

/-- **So are the identity sectors, up to natural isomorphisms** over the identities of the defects:
they depend neither on the collapse of the gap nor on the identifications with vacuum sectors. -/
theorem exists_iso_identities (h : HasNetOperations O C) (h' : HasNetOperations O C') :
    ∃ F F' G G' : DefectObj ⥤ SectorObj,
      (HEq C.leftId.toFunctor F ∧ HEq C'.leftId.toFunctor F' ∧ HEq C.rightId.toFunctor G ∧
        HEq C'.rightId.toFunctor G') ∧
      (∃ σ : F ≅ F', IsOverEqualities σ) ∧ ∃ τ : G ≅ G', IsOverEqualities τ := by
  obtain ⟨Φ, u, v, F, G, hF, hG, hl, hr⟩ := h.identities
  obtain ⟨Φ', u', v', F', G', hF', hG', hl', hr'⟩ := h'.identities
  exact ⟨F, F', G, G', ⟨hl, hl', hr, hr'⟩,
    Supplements.ConformalNets.exists_iso_leftUnitFunctor hF hF',
    Supplements.ConformalNets.exists_iso_rightUnitFunctor hG hG'⟩

/-- **On finite sets they compose by fibre products, and identities consist of functions.** -/
theorem hasNetOperations_setDefect (h : HasNetOperations O C) {X Y Z S T : Type} [DecidableEq X]
    [Finite X] [DecidableEq Y] [Finite Y] [DecidableEq Z] [Finite Z] [DecidableEq S] [Finite S]
    [DecidableEq T] [Finite T] (w : S → X) (k : S → Y) (v : T → Y) (l : T → Z) :
    (∃ F : DefectPairs ⥤ DefectObj, HEq C.hcomp.toFunctor F ∧
      Nonempty (F.obj ⟨⟨_, _, setDefect w k⟩, ⟨_, _, setDefect v l⟩, rfl⟩ ≅
        (⟨_, _, fibreDefect w k v l⟩ : DefectObj))) ∧
      ∃ V : DefectObj ⥤ SectorObj, HEq C.id₂.toFunctor V ∧
        Nonempty ((V.obj ⟨_, _, setDefect w k⟩).sector.sector.space ≃ₗᵢ[ℂ] GroupL2 S) := by
  obtain ⟨F, hF, hF'⟩ := h.hcomp
  obtain ⟨V, hV, hV'⟩ := h.id₂
  exact ⟨⟨F, hF, ⟨(isDefectFusionFunctor_setDefect O hF' w k v l).choose⟩⟩,
    V, hV, ⟨(isVacuumFunctor_setDefect O hV' w k).choose⟩⟩

/-- The algebras of a finite set over two others are zero exactly if it is empty. -/
theorem subsingleton_setDefect_iff {X Y S : Type} [DecidableEq X] [Finite X] [DecidableEq Y]
    [Finite Y] [DecidableEq S] [Finite S] (w : S → X) (k : S → Y) (I : BiInterval) :
    Subsingleton ((setDefect w k).net.alg I).Elements ↔ IsEmpty S := by
  have hc := (isPointDefect_setPoint w k).coordinates I
  refine ⟨fun h => ⟨fun s => ?_⟩, fun h => ⟨fun x y => hc.ext fun s => (h.false s).elim⟩⟩
  obtain ⟨x, hx⟩ := hc.exists_eq (fun _ => 1) 1 fun _ => norm_one.le
  obtain ⟨y, hy⟩ := hc.exists_eq (fun _ => 0) 1 fun _ => norm_zero.le.trans zero_le_one
  exact one_ne_zero ((hx s).symm.trans ((congrArg _ (h.elim x y)).trans (hy s)))

/-- **The composite of two finite sets is zero exactly if they lie over different points** of the
middle net. -/
theorem hasNetOperations_subsingleton_iff (h : HasNetOperations O C) {X Y Z S T : Type}
    [DecidableEq X] [Finite X] [DecidableEq Y] [Finite Y] [DecidableEq Z] [Finite Z] [DecidableEq S]
    [Finite S] [DecidableEq T] [Finite T] (w : S → X) (k : S → Y) (v : T → Y) (l : T → Z) :
    ∃ F : DefectPairs ⥤ DefectObj, HEq C.hcomp.toFunctor F ∧ ∀ I,
      Subsingleton ((F.obj ⟨⟨_, _, setDefect w k⟩, ⟨_, _, setDefect v l⟩, rfl⟩).defect.net.alg
        I).Elements ↔ Disjoint (Set.range k) (Set.range v) := by
  obtain ⟨F, hF, hF'⟩ := h.hcomp
  obtain ⟨i, -⟩ := isDefectFusionFunctor_setDefect O hF' w k v l
  refine ⟨F, hF, fun I => ((Equiv.ofBijective _ (i.hom.iso.bijective I)).subsingleton_congr).trans
    ((subsingleton_setDefect_iff _ _ I).trans ?_)⟩
  rw [Set.disjoint_range_iff]
  exact ⟨fun h s t e => h.false ⟨(s, t), e⟩, fun h => ⟨fun p => h _ _ p.2⟩⟩

/-- The net of a point is irreducible. -/
theorem isIrreducible_setNet_unit : (setNet Unit).net.IsIrreducible := by
  have hv : ∀ z, scalarValue (StarAlgHom.ofId ℂ scalarAlgebra.Elements z) = z :=
    AlgHomClass.commutes scalarValue
  refine Net.isIrreducible_of_bijective (B := Net.trivial)
    (fun _ => (StarAlgHom.ofId ℂ scalarAlgebra.Elements).comp (SubsetNet.value ()))
    (fun I => ⟨fun x y h => isCoordinates_value.ext fun k => ?_, fun c => ?_⟩) isIrreducible_trivial
  · have h1 := congrArg scalarValue h
    change scalarValue (StarAlgHom.ofId ℂ _ (SubsetNet.value () x)) =
      scalarValue (StarAlgHom.ofId ℂ _ (SubsetNet.value () y)) at h1
    rwa [hv, hv] at h1
  · exact ⟨algebraMap ℂ _ (scalarValue c), isCoordinates_scalarValue.ext fun _ => (hv _).trans
      (AlgHomClass.commutes (SubsetNet.value ()) _)⟩

/-- **Two defects that are not zero can have the composite zero**, also between irreducible nets,
when the middle net is a sum: so the defects with zero algebras are 1-morphisms too. -/
theorem exists_hcomp_eq_zero (h : HasNetOperations O C) :
    ∃ (F : DefectPairs ⥤ DefectObj) (P : DefectPairs), HEq C.hcomp.toFunctor F ∧
      P.fst.src.net.IsIrreducible ∧ P.snd.tgt.net.IsIrreducible ∧
        ∀ I, Nontrivial (P.fst.defect.net.alg I).Elements ∧
          Nontrivial (P.snd.defect.net.alg I).Elements ∧
            Subsingleton ((F.obj P).defect.net.alg I).Elements := by
  obtain ⟨F, hF, hz⟩ := hasNetOperations_subsingleton_iff h (fun _ : Unit => ())
    (fun _ => (0 : Fin 2)) (fun _ : Unit => 1) fun _ => ()
  refine ⟨F, _, hF, isIrreducible_setNet_unit, isIrreducible_setNet_unit,
    fun I => ⟨?_, ?_, (hz I).2 (by simp)⟩⟩ <;>
  exact not_subsingleton_iff_nontrivial.1 fun h => ((subsingleton_setDefect_iff _ _ I).1 h).false ()

/-- All maps of the defect are injective, those of intervals of one colour too. -/
def IsFaithful (X : DefectObj) : Prop :=
  (∀ {J : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb J I),
    Function.Injective (X.defect.net.white g)) ∧
  ∀ {J : Interval} {I : BiInterval} (g : BiInterval.BlackEmb J I),
    Function.Injective (X.defect.net.black g)

/-- **The defects whose maps are all injective** contain the identities and are closed under
composition. -/
theorem isFaithful_hcomp (h : HasNetOperations O C) :
    (∃ F : FiniteNet ⥤ DefectObj, HEq C.id₁.toFunctor F ∧ ∀ A, IsFaithful (F.obj A)) ∧
      ∃ F : DefectPairs ⥤ DefectObj, HEq C.hcomp.toFunctor F ∧
        ∀ P, IsFaithful P.fst → IsFaithful P.snd → IsFaithful (F.obj P) := by
  obtain ⟨F, hF, hF'⟩ := h.hcomp
  refine ⟨⟨_, h.id₁, fun A => ⟨fun _ => A.net.map_injective _, fun _ => A.net.map_injective _⟩⟩,
    F, hF, ?_⟩
  rintro ⟨⟨X, Y, D⟩, ⟨_, Z, E⟩, e⟩ hD hE
  cases e
  rw [isDefectFusionFunctor_obj O hF' D E]
  exact ⟨RefinedNotions.ConformalNets.white_injective (O.fusion D E) Y.isConformal Z.isConformal
      E.isDefect hD.1 hE.1,
    RefinedNotions.ConformalNets.black_injective (O.fusion D E) X.isConformal Y.isConformal
      D.isDefect hD.2 hE.2⟩

/-- The vectors of a sector that are bounded for the upper half of its lower defect. -/
abbrev Bounded (O : FieldTheoryResults.ConformalNets.Operations) {A B : FiniteNet} {D E : Defect A B}
    (H : DefectSector D E) : Type _ :=
  (O.standard E).boundedVectors H.sector.toBimodule

/-- **Sectors are composed by Connes fusion over the upper half of the middle defect**: the
composite of `H` and `L` is spanned by vectors `ξ ⊠ η`, and `ξ* ξ'` acts in their inner products
through that algebra. -/
theorem hasNetOperations_vertical (h : HasNetOperations O C) {A B : FiniteNet} {D E G : Defect A B}
    (H : DefectSector D E) (L : DefectSector E G) :
    ∃ (F : SectorPairs ⥤ SectorObj) (V : DefectSector D G)
      (t : Bounded O H → L.sector.space → V.sector.space),
      HEq C.vcomp.toFunctor F ∧ F.obj ⟨H.toObj, L.toObj, rfl⟩ = V.toObj ∧
        Dense (Submodule.span ℂ (Set.range fun p : _ × _ => t p.1 p.2) : Set V.sector.space) ∧
        ∀ ξ ξ' η η', ⟪t ξ η, t ξ' η'⟫_ℂ =
          ⟪η, L.sector.upper _ BiInterval.isUpper_standard (StandardForm.innerN ξ ξ') η'⟫_ℂ := by
  obtain ⟨F, hF, hm⟩ := h.vcomp
  obtain ⟨-, hX, -⟩ := hm.map_eq (𝟙 (⟨_, _, _, _, H⟩ : SectorObj)) (𝟙 (⟨_, _, _, _, L⟩ : SectorObj))
    rfl
  let P := (O.verticalFusion H L).product
  let U := (O.verticalFusion H L).iso
  refine ⟨F, _, fun ξ η => U (P.tmul ξ η), hF, hX, ?_, fun ξ ξ' η η' =>
    (U.inner_map_map _ _).trans (P.inner_tmul _ _ _ _)⟩
  have h := U.surjective.denseRange.dense_image U.continuous P.dense_span
  have e : Submodule.map U.toLinearEquiv.toLinearMap (Submodule.span ℂ
      (Set.range fun p : _ × _ => P.tmul p.1 p.2)) =
      Submodule.span ℂ (Set.range fun p : _ × _ => U (P.tmul p.1 p.2)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  exact e ▸ h

/-- **Over finite sets sectors are composed by the fibre product** over the points of the middle
defect. -/
theorem hasNetOperations_setSector (h : HasNetOperations O C) {X Y S T R U V : Type}
    [DecidableEq X] [Finite X] [DecidableEq Y] [Finite Y] [DecidableEq S] [Finite S]
    [DecidableEq T] [Finite T] [DecidableEq R] [Finite R] [Finite U] [Finite V] {s : S → X}
    {s' : S → Y} {t : T → X} {t' : T → Y} {r : R → X} {r' : R → Y} (p : U → S) (q : U → T)
    (h₁ : ∀ i, s (p i) = t (q i)) (h₂ : ∀ i, s' (p i) = t' (q i)) (p' : V → T) (q' : V → R)
    (h₃ : ∀ i, t (p' i) = r (q' i)) (h₄ : ∀ i, t' (p' i) = r' (q' i)) :
    ∃ F : SectorPairs ⥤ SectorObj, HEq C.vcomp.toFunctor F ∧
      Nonempty (F.obj
          ⟨⟨_, _, _, _, setSector p q h₁ h₂⟩, ⟨_, _, _, _, setSector p' q' h₃ h₄⟩, rfl⟩ ≅
        ⟨_, _, _, _, setSector (fun i : Fibre q p' => p i.1.1) (fun i => q' i.1.2)
          (fun i => (h₁ _).trans ((congrArg t i.2).trans (h₃ _)))
          fun i => (h₂ _).trans ((congrArg t' i.2).trans (h₄ _))⟩) := by
  obtain ⟨F, hF, hm⟩ := h.vcomp
  exact ⟨F, hF, ⟨(exists_iso_fibreProduct hm p q h₁ h₂ p' q' h₃ h₄).choose⟩⟩

/-- The line at the point `i`, as a sector of the defect of two points. -/
abbrev pointLine (i : Fin 2) : DefectSector (setDefect (fun _ : Fin 2 => ()) fun _ => ())
    (setDefect (fun _ : Fin 2 => ()) fun _ => ()) :=
  setSector (fun _ : Unit => i) (fun _ => i) (fun _ => rfl) fun _ => rfl

/-- **The composite of the lines at two points of the middle defect is a line if the points are
equal and zero otherwise**, so it is not the tensor product of the two spaces. -/
theorem finrank_pointLine (h : HasNetOperations O C) :
    ∃ F : SectorPairs ⥤ SectorObj, HEq C.vcomp.toFunctor F ∧ ∀ i j : Fin 2,
      Module.finrank ℂ (F.obj ⟨⟨_, _, _, _, pointLine i⟩, ⟨_, _, _, _, pointLine j⟩,
        rfl⟩ : SectorObj).sector.sector.space = if i = j then 1 else 0 := by
  obtain ⟨F, hF, hm⟩ := h.vcomp
  refine ⟨F, hF, fun i j => ?_⟩
  let u : Fin 2 → Unit := fun _ => ()
  obtain ⟨e, -⟩ := exists_iso_fibreProduct hm (s := u) (s' := u) (t := u) (t' := u) (r := u)
    (r' := u) (fun _ : Unit => i) (fun _ => i) (fun _ => rfl) (fun _ => rfl) (fun _ : Unit => j)
    (fun _ => j) (fun _ => rfl) fun _ => rfl
  have h₁ := (LinearEquiv.ofBijective e.hom.toCLM.toLinearMap
    (SectorObj.bijective_toCLM e.hom)).finrank_eq
  refine h₁.trans ((finrank_groupL2 (Fibre (fun _ : Unit => i) fun _ : Unit => j)).trans ?_)
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨((), ()), h⟩, fun _ => rfl⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun r => h r.2⟩

/-- The line over the points `i` and `j` of the two nets. -/
abbrev netLine {X Y : Type} [DecidableEq X] [Finite X] [DecidableEq Y] [Finite Y] (i : X) (j : Y) :
    DefectSector (setDefect (fun _ : Unit => i) fun _ => j)
      (setDefect (fun _ : Unit => i) fun _ => j) :=
  setSector (fun _ : Unit => ()) (fun _ => ()) (fun _ => rfl) fun _ => rfl

/-- **A whisker with a defect counts its points over the middle net**: for the line over the point
`i` of that net and a defect with points `v` over it, the whisker on either side has as dimension
the number of points with `v t = i`. -/
theorem finrank_whiskers (h : HasNetOperations O C) {T : Type} [Fintype T] [DecidableEq T]
    (v : T → Fin 2) (i : Fin 2) :
    (∃ F : RightWhiskerPairs ⥤ SectorObj, HEq C.whiskerR.toFunctor F ∧
      Module.finrank ℂ (F.obj ⟨(netLine () i).toObj, ⟨_, _, setDefect v fun _ => ()⟩,
        rfl⟩).sector.sector.space = Fintype.card {t // i = v t}) ∧
      ∃ F : LeftWhiskerPairs ⥤ SectorObj, HEq C.whiskerL.toFunctor F ∧
        Module.finrank ℂ (F.obj ⟨⟨_, _, setDefect (fun _ => ()) v⟩, (netLine i ()).toObj,
          rfl⟩).sector.sector.space = Fintype.card {t // v t = i} := by
  obtain ⟨F, hF, hm⟩ := h.whiskerR
  obtain ⟨G, hG, hn⟩ := h.whiskerL
  refine ⟨⟨F, hF, ?_⟩, G, hG, ?_⟩
  · obtain ⟨e⟩ := nonempty_rightWhisker_iso hm (w := fun _ : Unit => ()) (k := fun _ => i)
      (w' := fun _ : Unit => ()) (k' := fun _ => i) (fun _ : Unit => ()) (fun _ => ())
      (fun _ => rfl) (fun _ => rfl) v fun _ => ()
    refine (LinearEquiv.ofBijective e.hom.toCLM.toLinearMap
      (SectorObj.bijective_toCLM e.hom)).finrank_eq.trans
        ((finrank_groupL2 (Fibre (fun _ : Unit => i) v)).trans (Fintype.card_congr ?_))
    exact (Equiv.punitProd T).subtypeEquiv fun _ => Iff.rfl
  · obtain ⟨e⟩ := nonempty_leftWhisker_iso hn (fun _ : T => ()) v (v := fun _ : Unit => i)
      (l := fun _ => ()) (v' := fun _ : Unit => i) (l' := fun _ => ()) (fun _ : Unit => ())
      (fun _ => ()) (fun _ => rfl) fun _ => rfl
    refine (LinearEquiv.ofBijective e.hom.toCLM.toLinearMap
      (SectorObj.bijective_toCLM e.hom)).finrank_eq.trans
        ((finrank_groupL2 (Fibre v fun _ : Unit => i)).trans (Fintype.card_congr ?_))
    exact (Equiv.prodPUnit T).subtypeEquiv fun _ => Iff.rfl

/-- **The upper left and the upper right identity of a finite set** have one dimension for every
point. -/
theorem finrank_identities (h : HasNetOperations O C) {X Y S : Type} [DecidableEq X] [Finite X]
    [DecidableEq Y] [Finite Y] [DecidableEq S] [Fintype S] (w : S → X) (k : S → Y) :
    ∃ F G : DefectObj ⥤ SectorObj, HEq C.leftId.toFunctor F ∧ HEq C.rightId.toFunctor G ∧
      Module.finrank ℂ (F.obj ⟨_, _, setDefect w k⟩).sector.sector.space = Fintype.card S ∧
        Module.finrank ℂ (G.obj ⟨_, _, setDefect w k⟩).sector.sector.space = Fintype.card S := by
  obtain ⟨Φ, u, v, F, G, hF, hG, hl, hr⟩ := h.identities
  obtain ⟨U, -⟩ := isLeftUnitFunctor_setDefect O hF w k
  obtain ⟨V, -⟩ := isRightUnitFunctor_setDefect O hG w k
  exact ⟨F, G, hl, hr, U.toLinearEquiv.finrank_eq.symm.trans (finrank_groupL2 S),
    V.toLinearEquiv.finrank_eq.symm.trans (finrank_groupL2 S)⟩

/-- **The upper left and the upper right identity of a defect are invertible** under vertical
composition. -/
theorem isInvertible_identities (h : HasNetOperations O C) {A B : FiniteNet} (D : Defect A B) :
    ∃ F G : DefectObj ⥤ SectorObj, HEq C.leftId.toFunctor F ∧ HEq C.rightId.toFunctor G ∧
      (∃ L : DefectSector (O.comp (Defect.identity A) D) D,
        F.obj (⟨A, B, D⟩ : DefectObj) = ⟨A, B, _, D, L⟩ ∧ L.sector.IsInvertible) ∧
      ∃ R : DefectSector (O.comp D (Defect.identity B)) D,
        G.obj (⟨A, B, D⟩ : DefectObj) = ⟨A, B, _, D, R⟩ ∧ R.sector.IsInvertible := by
  obtain ⟨Φ, u, v, F, G, hF, hG, hl, hr⟩ := h.identities
  obtain ⟨-, -, -, hX, -⟩ := hF.twist.2 (𝟙 (⟨A, B, D⟩ : DefectObj))
  obtain ⟨_, _, -, -, hG⟩ := hG.exists_twist
  obtain ⟨-, -, -, hY, -⟩ := hG (𝟙 (⟨A, B, D⟩ : DefectObj))
  exact ⟨F, G, hl, hr, ⟨_, hX, (O.isLeftIdentity_leftUnit D).isInvertible A.isConformal D.isDefect⟩,
    _, hY, (O.isRightIdentity_rightUnit D).isInvertible B.isConformal D.isDefect⟩

/-- **On an identity 2-cell the upper half of a defect is the commutant of the lower half.** -/
theorem hasNetOperations_commutant (h : HasNetOperations O C) {A B : FiniteNet} (D : Defect A B) :
    ∃ (F : DefectObj ⥤ SectorObj) (V : DefectSector D D), HEq C.id₂.toFunctor F ∧
      F.obj (⟨A, B, D⟩ : DefectObj) = ⟨A, B, D, D, V⟩ ∧
        ∀ T : V.sector.space →L[ℂ] V.sector.space,
          (∀ y, Commute T (V.sector.lower _ BiInterval.isLower_standard_reverse y)) ↔
            ∃ x, T = V.sector.upper _ BiInterval.isUpper_standard x := by
  obtain ⟨F, hF, hm⟩ := h.id₂
  obtain ⟨-, hX, -⟩ := hm.map_eq (𝟙 (⟨A, B, D⟩ : DefectObj))
  refine ⟨F, O.vacuum D, hF, hX, fun T => ?_⟩
  have h := FurtherTheory.ConformalNets.vacuum_comm_right_iff O (𝟙 (⟨A, B, D⟩ : DefectObj)) T
  rw [O.vacuumFunctor.map_id] at h
  refine Iff.trans ⟨fun hT y v => ?_, fun hT y => ?_⟩ (h.trans (exists_congr fun b =>
    ⟨fun hb => ContinuousLinearMap.ext hb, fun hb v => DFunLike.congr_fun hb v⟩))
  · exact DFunLike.congr_fun (hT _) v
  · obtain ⟨y, rfl⟩ := D.net.map_flip_surjective BiInterval.standard y
    exact ContinuousLinearMap.ext (hT y)

end Operations

/-- **Nets, defects and sectors form such data.** -/
theorem exists_isNetsDicategory :
    ∃ (O : FieldTheoryResults.ConformalNets.Operations)
      (T : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}), IsNetsDicategory O T := by
  obtain ⟨O⟩ := nonempty_operations
  exact ⟨O, FurtherTheory.ConformalNets.exists_isNetsDicategory O⟩

/-- **Every choice of operations belongs to a dicategory of nets.** -/
theorem exists_isNetsDicategory_operations (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ T : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}, IsNetsDicategory O T :=
  FurtherTheory.ConformalNets.exists_isNetsDicategory O

/-- **With signs on the top identity they are no dicategory of nets**, although the data are still
natural and symmetric monoidal. -/
theorem not_isNetsDicategory_signedTop (C : LawfulChoices) :
    ¬IsNetsDicategory C.op (FurtherNotions.ConformalNets.signedTop C) := fun h => by
  let D := Defect.identity BasicTests.twoPointFiniteNet
  have : Nontrivial (D.net.alg BiInterval.standard).Elements :=
    (FurtherNotions.ConformalNets.nontrivial_elements_iff VonNeumannAlgebra.Plane.diag).2 inferInstance
  have := FurtherNotions.ConformalNets.nontrivial_vacuum C.op D
  obtain ⟨f, hf, hu⟩ := h.topId (C.op.vacuum D) _ HEq.rfl
  cases eq_of_heq hf
  have hd := NetTests.isDirectSum_twoPointNet
  rw [show ![Net.trivial, Net.trivial] = fun _ => Net.trivial from
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at hd
  exact FurtherNotions.ConformalNets.not_isTopUnitMap_signHom C.op (C.op.vacuum D)
    (FurtherNotions.ConformalNets.not_even_exponent hd)
    (C.op.exists_isTopUnit (C.op.vacuum D)).choose_spec hu

/-- **With signs on the right identity pass the data of a dicategory object of nets are none**,
although they are still natural and symmetric monoidal. -/
theorem not_isNetsDicategory_signedPass (C : LawfulChoices) :
    ¬IsNetsDicategory C.op (FurtherNotions.ConformalNets.signedPass C) := fun h => by
  let I := Defect.identity BasicTests.twoPointFiniteNet
  have : Nontrivial (I.net.alg BiInterval.standard).Elements :=
    (FurtherNotions.ConformalNets.nontrivial_elements_iff VonNeumannAlgebra.Plane.diag).2 inferInstance
  have hd := NetTests.isDirectSum_twoPointNet
  rw [show ![Net.trivial, Net.trivial] = fun _ => Net.trivial from
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at hd
  obtain ⟨Ω, Φ, u, v, F, G, J, w, -, hp, -⟩ := h.identityCells.exists_choices
  obtain ⟨Ω', Φ', u', v', F', G', J', w', -, hp', -⟩ :=
    (FurtherTheory.ConformalNets.isNetsDicategory C).identityCells.exists_choices
  obtain rfl := Subsingleton.elim Ω Ω'
  obtain ⟨f, g, hf, hg, hfg⟩ := hp (C.op.vacuum I) _ HEq.rfl
  obtain ⟨f', g', hf', hg', hfg'⟩ := hp' (C.op.vacuum I) _ HEq.rfl
  have key := (congrArg SectorHom.toCLM (eq_of_heq hg)).trans
    ((congrArg (fun e => SectorHom.toCLM e.hom)
      (Supplements.ConformalNets.IdentityCellsTests.isIdentityPass_vacuum_unique hfg hfg').2).trans
        (congrArg SectorHom.toCLM (eq_of_heq hg')).symm)
  have := FurtherNotions.ConformalNets.nontrivial_vacuum C.op I
  have hn := FurtherNotions.ConformalNets.nontrivial_vertical C.op (C.op.rightUnit I) (C.op.vacuum I)
    (FurtherNotions.ConformalNets.injective_right_rightUnit C.op I)
  let e := C.passRight ⟨_, _, _, _, C.op.vacuum I⟩
  exact @FurtherNotions.ConformalNets.comp_signHom_ne _ _ e hn
    (FurtherNotions.ConformalNets.not_even_exponent hd) (Operations.sectorHom_eq
      ((Functor.map_comp _ e.hom _).trans
        ((congrArg _ (FurtherNotions.ConformalNets.upper_signHom _)).trans (Category.comp_id _)))
      ((Functor.map_comp _ e.hom _).trans
        ((congrArg _ (FurtherNotions.ConformalNets.lower_signHom _)).trans (Category.comp_id _)))
      (DFunLike.congr_fun key))

/-- **With doubled unitors of sectors they are no dicategory of nets**, as spatial tensor products
have isometric unitors, although the functors and the cells are those of nets and satisfy the axioms
of a dicategory object. -/
theorem not_isNetsDicategory_doubledUnits (C : LawfulChoices) :
    ¬IsNetsDicategory C.op (FurtherNotions.ConformalNets.doubledUnits C) := fun h =>
  h.tensor.elim fun T hT =>
    FurtherNotions.ConformalNets.sectorObj_ne_doubledUnits C T hT.eq.1.2.2.symm

/-- **Some data of nets are built from the `1 ⊠ 1` isomorphism.** -/
theorem exists_hasInterchangeCells :
    ∃ (O : FieldTheoryResults.ConformalNets.Operations)
      (T : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}), HasInterchangeCells O T := by
  obtain ⟨O, T, h⟩ := exists_isNetsDicategory
  exact ⟨O, T, h.interchange⟩

/-- **A dicategory with one cell in every dimension is not**: its structure functors are not those
of nets. -/
theorem not_hasInterchangeCells_point (O : FieldTheoryResults.ConformalNets.Operations) :
    ¬HasInterchangeCells O CellExamples.pointTransformations :=
  fun h => not_hasNetOperations_point O _ rfl h.toHasNetOperations

/-- **With the right dewhisker negated they are not**, although the data are still natural. -/
theorem not_hasInterchangeCells_negRightDewhisker (C : LawfulChoices) :
    ¬HasInterchangeCells C.op (FurtherNotions.ConformalNets.negRightDewhisker C) := fun h => by
  obtain ⟨Ω, hv, hd, -⟩ := h.vacuumFusion
  let D := Defect.identity FiniteNet.trivial
  have := nontrivial_vacuum C.op
  have := FurtherTheory.ConformalNets.nontrivial_vertical_trivial C.op
  have := FurtherTheory.ConformalNets.nontrivial_horizontalFusion
    (C.op.rightFusion (C.op.vertical (C.op.vacuum D) (C.op.vacuum D)) D)
  obtain ⟨r, l, hr, -, he⟩ := hv D D _ _ rfl HEq.rfl HEq.rfl
  cases eq_of_heq hr
  obtain ⟨f, hf, hm⟩ := hd (C.op.vacuum D) (C.op.vacuum D) D _ _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl
  cases eq_of_heq hf
  refine FurtherTheory.ConformalNets.InterchangeTests.iso_ne_negHom _
    ((FurtherTheory.ConformalNets.isRightDewhiskerMap_dewhiskerRight (C.op.vacuum D) (C.op.vacuum D)
      (he.1 ▸ FurtherTheory.ConformalNets.expandRight_value C.toChoices D D)).unique ?_)
  rw [← comp_negation]
  exact hm

/-- **With the right expansion alone negated they are not either**: it must match the left one. -/
theorem not_hasInterchangeCells_negExpansion (C : LawfulChoices) :
    ¬HasInterchangeCells C.op (FurtherNotions.ConformalNets.negExpansion C) := fun h => by
  obtain ⟨Ω, hv, -⟩ := h.vacuumFusion
  let D := Defect.identity FiniteNet.trivial
  have := nontrivial_vacuum C.op
  have hn := FurtherTheory.ConformalNets.nontrivial_horizontalFusion
    (C.op.rightFusion (C.op.vacuum D) D)
  obtain ⟨Ω₀, h₀⟩ := exists_vacuumFusion C.toChoices
  obtain ⟨r, l, hr, hl, hr', hl'⟩ := hv D D _ _ rfl HEq.rfl HEq.rfl
  cases eq_of_heq hr
  cases eq_of_heq hl
  obtain ⟨h₁, h₂⟩ := C.isVacuumExpansion (h₀ D D)
  exact @FurtherTheory.ConformalNets.InterchangeTests.iso_ne_negHom _ _
    (C.expandRight (X := ⟨_, _, D⟩) (Y := ⟨_, _, D⟩) rfl) hn
    ((h₁.trans h₂.symm).trans ((hl'.trans hr'.symm).trans (comp_negation _)))

section Negated

open FurtherTheory.ConformalNets InterchangeTests
open FurtherNotions.ConformalNets (negLeftDewhisker negSwitch negRightAssociator negLeftAssociator)

variable (C : LawfulChoices)

/-- **With the left dewhisker negated they are not.** -/
theorem not_hasInterchangeCells_negLeftDewhisker :
    ¬HasInterchangeCells C.op (negLeftDewhisker C) := fun h => by
  obtain ⟨Ω, hv, -, hd, -⟩ := h.vacuumFusion
  let D := Defect.identity FiniteNet.trivial
  have := nontrivial_vacuum C.op
  have := nontrivial_vertical_trivial C.op
  have := nontrivial_horizontalFusion
    (C.op.leftFusion D (C.op.vertical (C.op.vacuum D) (C.op.vacuum D)))
  obtain ⟨r, l, hr, -, he⟩ := hv D D _ _ rfl HEq.rfl HEq.rfl
  cases eq_of_heq hr
  obtain ⟨f, hf, hm⟩ := hd D (C.op.vacuum D) (C.op.vacuum D) _ _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl
  cases eq_of_heq hf
  refine iso_ne_negHom _ ((isLeftDewhiskerMap_dewhiskerLeft (C.op.vacuum D) (C.op.vacuum D)
    (he.1 ▸ expandRight_value C.toChoices D D)).unique ?_)
  rw [← comp_negation]
  exact hm

/-- **With the switch negated they are not.** -/
theorem not_hasInterchangeCells_negSwitch :
    ¬HasInterchangeCells C.op (negSwitch C) := fun h => by
  obtain ⟨Ω, hv, -, -, hd, -⟩ := h.vacuumFusion
  let D := Defect.identity FiniteNet.trivial
  have := nontrivial_vacuum C.op
  have := nontrivial_horizontalFusion (C.op.rightFusion (C.op.vacuum D) D)
  obtain ⟨l, hl⟩ := (Supplements.ConformalNets.vacuumFusion C.op).exists_expansionLeft D D
  obtain ⟨σ, -⟩ := exists_firstHalfSwitch (H := C.op.vacuum D) (K := C.op.vacuum D)
    (C.op.rightFusion (C.op.vacuum D) D) hl
  have := nontrivial_of_iso σ
  obtain ⟨r, l, hr, -, he⟩ := hv D D _ _ rfl HEq.rfl HEq.rfl
  cases eq_of_heq hr
  have he := he.1 ▸ expandRight_value C.toChoices D D
  obtain ⟨f, hf, hm⟩ := hd (C.op.vacuum D) (C.op.vacuum D) _ _ rfl HEq.rfl HEq.rfl
  cases eq_of_heq hf
  refine iso_ne_negHom _ ((isSwitchMap_switchIso (C.op.vacuum D) (C.op.vacuum D) he he).unique ?_)
  rw [← comp_negation]
  exact hm

/-- **With the associator of two right whiskers negated they are not.** -/
theorem not_hasInterchangeCells_negRightAssociator :
    ¬HasInterchangeCells C.op (negRightAssociator C) := fun h => by
  obtain ⟨Ω, hv, -, -, -, hd, -⟩ := h.vacuumFusion
  let D := Defect.identity FiniteNet.trivial
  have := nontrivial_vacuum C.op
  have := nontrivial_horizontalFusion (C.op.rightFusion (C.op.vacuum D) D)
  have := nontrivial_horizontalFusion (C.op.rightFusion (C.op.whiskerRight (C.op.vacuum D) D) D)
  obtain ⟨r, l, hr, -, he⟩ := hv D D _ _ rfl HEq.rfl HEq.rfl
  cases eq_of_heq hr
  obtain ⟨f, hf, hm⟩ := hd (C.op.vacuum D) D D _ _ _ rfl rfl HEq.rfl HEq.rfl HEq.rfl
  cases eq_of_heq hf
  refine iso_ne_negHom _ ((isRightWhiskerAssociatorMap_whiskerCompositeRight (C.op.vacuum D)
    (he.1 ▸ expandRight_value C.toChoices D D)).unique ?_)
  rw [← comp_negation]
  exact hm

/-- **With the associator of two left whiskers negated they are not.** -/
theorem not_hasInterchangeCells_negLeftAssociator :
    ¬HasInterchangeCells C.op (negLeftAssociator C) := fun h => by
  obtain ⟨Ω, hv, -, -, -, -, hd⟩ := h.vacuumFusion
  let D := Defect.identity FiniteNet.trivial
  have := nontrivial_vacuum C.op
  have := nontrivial_vacuum_comp_trivial C.op
  have := nontrivial_horizontalFusion (C.op.leftFusion (C.op.comp D D) (C.op.vacuum D))
  obtain ⟨r, l, hr, -, he⟩ := hv D D _ _ rfl HEq.rfl HEq.rfl
  cases eq_of_heq hr
  obtain ⟨f, hf, hm⟩ := hd D D (C.op.vacuum D) _ _ _ rfl rfl HEq.rfl HEq.rfl HEq.rfl
  cases eq_of_heq hf
  refine iso_ne_negHom _ ((isLeftWhiskerAssociatorMap_whiskerCompositeLeft (C.op.vacuum D)
    (he.1 ▸ expandRight_value C.toChoices D D)).unique ?_)
  rw [← comp_negation]
  exact hm

end Negated

section DifferentDefects

open FurtherNotions.ConformalNets FusedTests FurtherTheory.ConformalNets

/-- **With both expansions negated they are not**, although these coincide. -/
theorem not_hasInterchangeCells_negExpansions (C : LawfulChoices) :
    ¬HasInterchangeCells C.op (negExpansions C) := fun h => by
  obtain ⟨Ω, hv, -⟩ := h.vacuumFusion
  obtain ⟨Ω', hv', -⟩ := exists_interchange C
  obtain rfl := Subsingleton.elim Ω Ω'
  let D := Defect.identity FiniteNet.trivial
  have := nontrivial_vacuum C.op
  have hn := nontrivial_horizontalFusion (C.op.rightFusion (C.op.vacuum D) D)
  obtain ⟨f, -, hf, -, hm, -⟩ := hv D D _ _ rfl HEq.rfl HEq.rfl
  obtain ⟨f', -, hf', -, hm', -⟩ := hv' D D _ _ rfl HEq.rfl HEq.rfl
  exact @InterchangeTests.iso_ne_negHom _ _ (C.expandRight (X := ⟨_, _, D⟩) (Y := ⟨_, _, D⟩) rfl)
    hn ((eq_of_heq hf').trans (hm'.trans (hm.symm.trans
      ((eq_of_heq hf).symm.trans (comp_negation _)))))

/-- The defect of `n` points between two points. -/
abbrev pointsDefect (n : ℕ) : Defect (setNet Unit) (setNet Unit) :=
  setDefect (fun _ : Fin n => ()) fun _ => ()

/-- The line from the defect of one point to that of two points. -/
abbrev lineToTwo : DefectSector (pointsDefect 1) (pointsDefect 2) :=
  setSector (fun _ : Unit => 0) (fun _ => 0) (fun _ => rfl) fun _ => rfl

/-- Isomorphic sectors have one dimension. -/
theorem finrank_eq_of_iso {X Y : SectorObj} (e : X ≅ Y) :
    Module.finrank ℂ X.sector.sector.space = Module.finrank ℂ Y.sector.sector.space :=
  (LinearEquiv.ofBijective e.hom.toCLM.toLinearMap (SectorObj.bijective_toCLM e.hom)).finrank_eq

/-- The vacuum sector of `n` points composed with one point has dimension `n`. -/
theorem finrank_vacuum_comp (O : FieldTheoryResults.ConformalNets.Operations) (n : ℕ) :
    Module.finrank ℂ (O.vacuum (O.comp (pointsDefect n) (pointsDefect 1))).sector.space = n := by
  let u (m : ℕ) : Fin m → Unit := fun _ => ()
  let F := fibreDefect (u n) (u n) (u 1) (u 1)
  obtain ⟨κ, -⟩ := exists_compIso O (u n) (u n) (u 1) (u 1)
  let j : (⟨_, _, O.comp (pointsDefect n) (pointsDefect 1)⟩ : DefectObj) ⟶ ⟨_, _, F⟩ :=
    (⟨NetIso.id _, NetIso.id _, κ⟩ : DefectHom ⟨_, _, O.comp _ _⟩ ⟨_, _, F⟩)
  have : IsIso j := IsGroupoid.all_isIso j
  obtain ⟨U, -⟩ := exists_standardIso (O.standard F)
  refine (finrank_eq_of_iso (O.vacuumFunctor.mapIso (asIso j))).trans
    (((O.vacuumIso F).symm.trans U).toLinearEquiv.finrank_eq.trans
      ((finrank_groupL2 (Fibre (u n) (u 1))).trans ?_))
  simp [Fintype.card_subtype]

/-- Composed with one point, the defects of one and of two points are not isomorphic. -/
theorem not_hasIsoDefects (O : FieldTheoryResults.ConformalNets.Operations)
    (X : DefectSector (O.comp (pointsDefect 1) (pointsDefect 1))
      (O.comp (pointsDefect 2) (pointsDefect 1))) : ¬HasIsoDefects X.toObj := fun ⟨e⟩ =>
  absurd ((finrank_vacuum_comp O 1).symm.trans
    ((finrank_eq_of_iso (O.vacuumFunctor.mapIso e)).trans (finrank_vacuum_comp O 2))) (by decide)

/-- The whisker of the line with one point, on top of a whisker of a vacuum sector, is nonzero. -/
theorem nontrivial_lineToTwo (O : FieldTheoryResults.ConformalNets.Operations) :
    Nontrivial (O.vertical (O.whiskerRight lineToTwo (pointsDefect 1))
      (O.whiskerLeft (pointsDefect 2) (O.vacuum (pointsDefect 1)))).sector.space := by
  obtain ⟨σ, -⟩ := InterchangeTests.exists_firstHalfSwitch (H := lineToTwo)
    (K := O.vacuum (pointsDefect 1)) (O.rightFusion lineToTwo (pointsDefect 1)) ⟨rfl, rfl⟩
  obtain ⟨e⟩ := nonempty_whiskerRight_iso (fun _ : Unit => (0 : Fin 1)) (fun _ => (0 : Fin 2))
    (w := fun _ => ()) (k := fun _ => ()) (w' := fun _ => ()) (k' := fun _ => ())
    (fun _ => rfl) (fun _ => rfl) (fun _ : Fin 1 => ()) (fun _ => ()) O
  exact Module.nontrivial_of_finrank_pos (R := ℂ) (((finrank_eq_of_iso (σ ≪≫ e)).trans
    (finrank_groupL2 (Fibre (fun _ : Unit => ()) fun _ : Fin 1 => ()))).symm ▸
      Fintype.card_pos_iff.2 ⟨⟨((), 0), rfl⟩⟩)

/-- An isomorphism to a nonzero sector between different defects is changed by the signs. -/
theorem signedIso_ne {X Y : SectorObj} {i : X ≅ Y} (hY : Nontrivial Y.sector.sector.space)
    (h : ¬HasIsoDefects Y) : (signedIso i).hom ≠ i.hom := fun e => by
  rw [signedIso, unequalSign_of_not h] at e
  exact @InterchangeTests.iso_ne_negHom _ _ i (nontrivial_of_iso i)
    (e.symm.trans (comp_negation i.hom))

/-- **With signs on the right dewhisker of sectors between different defects they are not**,
although it is still natural and unchanged on vacuum sectors. -/
theorem not_hasInterchangeCells_unequalDewhisker (C : LawfulChoices) :
    ¬HasInterchangeCells C.op (unequalDewhisker C) := fun h => by
  obtain ⟨Ω, -, hd, -⟩ := h.vacuumFusion
  obtain ⟨Ω', -, hd', -⟩ := exists_interchange C
  obtain rfl := Subsingleton.elim Ω Ω'
  obtain ⟨f, hf, hm⟩ := hd lineToTwo (C.op.vacuum _) (pointsDefect 1) _ _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl
  obtain ⟨f', hf', hm'⟩ := hd' lineToTwo (C.op.vacuum _) (pointsDefect 1) _ _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl
  exact signedIso_ne (nontrivial_lineToTwo C.op) (not_hasIsoDefects C.op _)
    ((eq_of_heq hf).trans ((hm.unique hm').trans (eq_of_heq hf').symm))

/-- **Nor are they with signs on the switch of such sectors.** -/
theorem not_hasInterchangeCells_unequalSwitch (C : LawfulChoices) :
    ¬HasInterchangeCells C.op (unequalSwitch C) := fun h => by
  obtain ⟨_, -, -, -, hs, -⟩ := h.vacuumFusion
  obtain ⟨_, -, -, -, hs', -⟩ := exists_interchange C
  obtain ⟨f, hf, hm⟩ := hs lineToTwo (C.op.vacuum (pointsDefect 1)) _ _ rfl HEq.rfl HEq.rfl
  obtain ⟨f', hf', hm'⟩ := hs' lineToTwo (C.op.vacuum (pointsDefect 1)) _ _ rfl HEq.rfl HEq.rfl
  obtain ⟨i, -⟩ := InterchangeTests.exists_switch (O := C.op) lineToTwo
    (C.op.vacuum (pointsDefect 1))
  have := nontrivial_lineToTwo C.op
  exact signedIso_ne (nontrivial_of_iso i.symm) (not_hasIsoDefects C.op _)
    ((eq_of_heq hf).trans ((hm.unique hm').trans (eq_of_heq hf').symm))

end DifferentDefects

section TensorsAndMorphisms

open Dicategory (Cells)

/-- **The cells with tensor products have the morphisms of the tricategory.** -/
theorem hasNetMorphisms_smcCells : HasNetMorphisms FieldTheoryResults.ConformalNets.netCells :=
  HasNetCells.hasNetMorphisms ⟨⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩

/-- **The morphisms are those of nets exactly when the cells are.** -/
theorem hasNetMorphisms_iff_hasNetCells {K : ConcreteTwoCategory.{1, 0}} (C : Cells K) :
    HasNetMorphisms C ↔ HasNetCells C.forget :=
  ⟨HasNetMorphisms.cells, HasNetCells.hasNetMorphisms⟩

/-- **Every sector from `D` to `E` is a 2-morphism from `D` to `E`.** -/
theorem exists_twoCell {K : ConcreteTwoCategory.{1, 0}} {C : Cells K} (h : HasNetMorphisms C)
    {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) (d d')
    (hd : HEq d (⟨A, B, D⟩ : DefectObj)) (hd' : HEq d' (⟨A, B, E⟩ : DefectObj)) :
    ∃ x : C.TwoCell d d', HEq x.1 (⟨A, B, D, E, H⟩ : SectorObj) := by
  obtain ⟨e, he⟩ := h.twoCell D E d d' hd hd'
  exact ⟨e.symm H, by simpa using he (e.symm H)⟩

/-- **Every intertwiner is the map of a 3-morphism.** -/
theorem exists_threeCell {K : ConcreteTwoCategory.{1, 0}} {C : Cells K} (h : HasNetMorphisms C)
    {A B : FiniteNet} {D E : Defect A B} (H L : DefectSector D E) (a b)
    (ha : HEq a (⟨A, B, D, E, H⟩ : SectorObj)) (hb : HEq b (⟨A, B, D, E, L⟩ : SectorObj))
    (f : Sector.Hom H.sector L.sector) :
    ∃ (x : C.ThreeCell a b) (m : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, L⟩),
      HEq x.1 m ∧ m.toCLM = f.toCLM := by
  obtain ⟨e, he, -⟩ := h.threeCell
  obtain ⟨m, hm, ht⟩ := he H L a b ha hb ((e H L a b ha hb).symm f)
  exact ⟨_, m, hm, ht.trans (by rw [Equiv.apply_symm_apply])⟩

/-- **The map of a composite of 3-morphisms is the second map after the first.** -/
theorem threeCell_comp_toCLM {K : ConcreteTwoCategory.{1, 0}} {C : Cells K}
    (h : HasNetMorphisms C) {A B : FiniteNet} {D E : Defect A B} (H L M : DefectSector D E)
    (a b c) (ha : HEq a (⟨A, B, D, E, H⟩ : SectorObj)) (hb : HEq b (⟨A, B, D, E, L⟩ : SectorObj))
    (hc : HEq c (⟨A, B, D, E, M⟩ : SectorObj)) (x : C.ThreeCell a b) (y : C.ThreeCell b c)
    (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, L⟩)
    (g : (⟨A, B, D, E, L⟩ : SectorObj) ⟶ ⟨A, B, D, E, M⟩)
    (k : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, M⟩)
    (hf : HEq x.1 f) (hg : HEq y.1 g) (hk : HEq (x.comp y).1 k) :
    k.toCLM = g.toCLM ∘L f.toCLM := by
  obtain ⟨e, he, hcomp⟩ := h.threeCell
  obtain ⟨m₁, h₁, t₁⟩ := he H L a b ha hb x
  obtain ⟨m₂, h₂, t₂⟩ := he L M b c hb hc y
  obtain ⟨m₃, h₃, t₃⟩ := he H M a c ha hc (x.comp y)
  rw [eq_of_heq (hf.symm.trans h₁), eq_of_heq (hg.symm.trans h₂),
    eq_of_heq (hk.symm.trans h₃), t₁, t₂, t₃]
  exact hcomp H L M a b c ha hb hc x y

/-- **A 3-morphism from a vacuum sector to itself is the action of a central element of the
upper half.** -/
theorem threeCell_vacuum {K : ConcreteTwoCategory.{1, 0}} {C : Cells K} (h : HasNetMorphisms C)
    (O : FieldTheoryResults.ConformalNets.Operations) (X : DefectObj) (a)
    (ha : HEq a (O.vacuumFunctor.obj X)) (x : C.ThreeCell a a) :
    ∃ (m : O.vacuumFunctor.obj X ⟶ O.vacuumFunctor.obj X)
      (b : (X.defect.net.alg BiInterval.standard).Elements),
      HEq x.1 m ∧ (∀ y, b * y = y * b) ∧
        ∀ v, m.toCLM v =
          (O.vacuum X.defect).sector.upper _ BiInterval.isUpper_standard b v := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨e, he, -⟩ := h.threeCell
  obtain ⟨m, hm, ht⟩ := he (O.vacuum D) (O.vacuum D) a a ha ha x
  let f := e (O.vacuum D) (O.vacuum D) a a ha ha x
  have hu : ∀ y v, f.toCLM ((O.vacuum D).sector.upper _ BiInterval.isUpper_standard y v) =
      (O.vacuum D).sector.upper _ BiInterval.isUpper_standard y (f.toCLM v) := fun y v =>
    DFunLike.congr_fun (f.comm_upper _ _ y) v
  have hl : ∀ y v, f.toCLM (((O.vacuum D).sector.toBimodule.right y).unop v) =
      ((O.vacuum D).sector.toBimodule.right y).unop (f.toCLM v) := fun y v =>
    DFunLike.congr_fun (f.comm_lower _ BiInterval.isLower_standard_reverse _) v
  obtain ⟨b, hb, hT⟩ := (FurtherTheory.ConformalNets.vacuum_comm_both_iff O
    (𝟙 (⟨A, B, D⟩ : DefectObj)) f.toCLM).1 ⟨hu, hl⟩
  refine ⟨m, b, hm, hb, fun v => ?_⟩
  rw [ht]
  refine (hT v).trans (congrArg _ ?_)
  rw [O.vacuumFunctor.map_id]
  rfl

end TensorsAndMorphisms

section Determined

open FurtherTheory.ConformalNets CanonicalMapsTests

variable {O : FieldTheoryResults.ConformalNets.Operations} {A B B' : FiniteNet}

/-- **With signs on the vertical associator nets form no dicategory of nets**, although the data
are still natural and symmetric monoidal. -/
theorem not_isNetsDicategory_signedAssociator (C : LawfulChoices) :
    ¬IsNetsDicategory C.op (FurtherNotions.ConformalNets.signedAssociator C) := fun h => by
  let D := Defect.identity BasicTests.twoPointFiniteNet
  have : Nontrivial (D.net.alg BiInterval.standard).Elements :=
    (FurtherNotions.ConformalNets.nontrivial_elements_iff VonNeumannAlgebra.Plane.diag).2 inferInstance
  have := FurtherNotions.ConformalNets.nontrivial_vacuum C.op D
  have := nontrivial_of_iso (C.op.exists_isTopUnit (C.op.vacuum D)).choose
  have := nontrivial_of_iso
    (C.op.exists_isTopUnit (C.op.vertical (C.op.vacuum D) (C.op.vacuum D))).choose
  have hd := NetTests.isDirectSum_twoPointNet
  rw [show ![Net.trivial, Net.trivial] = fun _ => Net.trivial from
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at hd
  obtain ⟨f, hf, hm⟩ := h.vassoc (C.op.vacuum D) (C.op.vacuum D) (C.op.vacuum D) _ _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl
  obtain ⟨e, he⟩ := isFusionAssociatorMap_iff C.op (C.op.vacuum D) (C.op.vacuum D) (C.op.vacuum D)
  have ha := C.op.exists_isAssociatorIso (C.op.vacuum D) (C.op.vacuum D) (C.op.vacuum D)
  have h1 : ha.choose.hom ≫ FurtherNotions.ConformalNets.signHom _ = f := eq_of_heq hf
  exact FurtherNotions.ConformalNets.comp_signHom_ne ha.choose
    (FurtherNotions.ConformalNets.not_even_exponent hd)
    (h1.trans (((he f).1 hm).trans ((he _).1 ha.choose_spec.isFusionAssociatorMap).symm))

/-- Isomorphisms given by equal maps are equal. -/
theorem iso_eq_of_heq {A B : Type*} [Category A] [Category B] {X Y : A} {P Q : B} {i j : X ≅ Y}
    {f g : P ⟶ Q} (hf : HEq i.hom f) (hg : HEq j.hom g) (e : f = g) : i = j :=
  Iso.ext (eq_of_heq (hf.trans ((heq_of_eq e).trans hg.symm)))

variable {K : ConcreteTwoCategory.{1, 0}} {T T' : Dicategory.Transformations K}

/-- **The interchange cells are determined by the choices**: there is one pair of expansions, one of
dewhiskers, one switch and one associator of two right and of two left whiskers. -/
theorem hasInterchangeCells_unique (h : HasInterchangeCells O T) (h' : HasInterchangeCells O T')
    (e : T.toOperations = T'.toOperations) :
    (HEq T.expandR T'.expandR ∧ HEq T.expandL T'.expandL) ∧
      (HEq T.dewhiskerR T'.dewhiskerR ∧ HEq T.dewhiskerL T'.dewhiskerL ∧
        HEq T.switch T'.switch) ∧
        HEq T.whiskerAssocR T'.whiskerAssocR ∧ HEq T.whiskerAssocL T'.whiskerAssocL := by
  obtain ⟨C, W, A⟩ := T
  obtain ⟨C', W', A'⟩ := T'
  obtain rfl : C = C' := e
  have hC := h.cells
  obtain ⟨Ω, hv, hr, hl, hs, ha, hb⟩ := h.vacuumFusion
  obtain ⟨Ω', hv', hr', hl', hs', ha', hb'⟩ := h'.vacuumFusion
  obtain rfl := Subsingleton.elim Ω' Ω
  have e₀ : W.expandR = W'.expandR ∧ W.expandL = W'.expandL := by
    refine ⟨?_, ?_⟩
    all_goals
      funext x y e
      obtain ⟨A, B, D, hx, -⟩ := exists_defect hC x
      obtain ⟨N, E, hy⟩ := exists_next_defect hC hx e
      obtain ⟨f, g, hf, hg, hm⟩ := hv D E x y e hx hy
      obtain ⟨f', g', hf', hg', hm'⟩ := hv' D E x y e hx hy
      obtain ⟨a, ha⟩ := (isVacuumExpansion_iff O).2 D E
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro ((ha _ _ _).1 hm) ((ha _ _ _).1 hm')
    exacts [iso_eq_of_heq hf hf' rfl, iso_eq_of_heq hg hg' rfl]
  have e₁ : W.dewhiskerR = W'.dewhiskerR := by
    funext h k y e eE
    obtain ⟨A, B, D₁, D₂, H, hh, hu, ht⟩ := exists_sector hC h
    obtain ⟨D₃, L, hk, -⟩ := exists_next_sector hC ht e
    obtain ⟨N, E, hy⟩ := exists_next_defect hC hu eE
    obtain ⟨f, hf, hm⟩ := hr H L E h k y e eE hh hk hy
    obtain ⟨f', hf', hm'⟩ := hr' H L E h k y e eE hh hk hy
    exact iso_eq_of_heq hf hf' (hm.unique hm')
  have e₂ : W.dewhiskerL = W'.dewhiskerL := by
    funext x h k e eD
    obtain ⟨A, B, D, hx, -⟩ := exists_defect hC x
    obtain ⟨N, E₁, hu⟩ := exists_next_defect hC hx eD
    obtain ⟨E₂, H, hh, ht⟩ := exists_next_sector hC hu rfl
    obtain ⟨E₃, L, hk, -⟩ := exists_next_sector hC ht e
    obtain ⟨f, hf, hm⟩ := hl D H L x h k e eD hx hh hk
    obtain ⟨f', hf', hm'⟩ := hl' D H L x h k e eD hx hh hk
    exact iso_eq_of_heq hf hf' (hm.unique hm')
  have e₃ : W.switch = W'.switch := by
    funext h k e
    obtain ⟨A, B, D, D', H, hh, hu, -⟩ := exists_sector hC h
    obtain ⟨N, E, hv⟩ := exists_next_defect hC hu e
    obtain ⟨E', L, hk, -⟩ := exists_next_sector hC hv rfl
    obtain ⟨f, hf, hm⟩ := hs H L h k e hh hk
    obtain ⟨f', hf', hm'⟩ := hs' H L h k e hh hk
    exact iso_eq_of_heq hf hf' (hm.unique hm')
  have e₄ : A.whiskerAssocR = A'.whiskerAssocR := by
    funext h y z e e'
    obtain ⟨A, B, D, D', H, hh, hu, -⟩ := exists_sector hC h
    obtain ⟨M, E, hy⟩ := exists_next_defect hC hu e
    obtain ⟨N, G, hz⟩ := exists_next_defect hC hy e'
    obtain ⟨f, hf, hm⟩ := ha H E G h y z e e' hh hy hz
    obtain ⟨f', hf', hm'⟩ := ha' H E G h y z e e' hh hy hz
    exact iso_eq_of_heq hf hf' (hm.unique hm')
  have e₅ : A.whiskerAssocL = A'.whiskerAssocL := by
    funext x y k e e'
    obtain ⟨A, B, D, hx, -⟩ := exists_defect hC x
    obtain ⟨M, E, hy⟩ := exists_next_defect hC hx e
    obtain ⟨N, G, hu⟩ := exists_next_defect hC hy e'
    obtain ⟨G', L, hk, -⟩ := exists_next_sector hC hu rfl
    obtain ⟨f, hf, hm⟩ := hb D E L x y k e e' hx hy hk
    obtain ⟨f', hf', hm'⟩ := hb' D E L x y k e e' hx hy hk
    exact iso_eq_of_heq hf hf' (hm.unique hm')
  exact ⟨⟨heq_of_eq e₀.1, heq_of_eq e₀.2⟩, ⟨heq_of_eq e₁, heq_of_eq e₂, heq_of_eq e₃⟩,
    heq_of_eq e₄, heq_of_eq e₅⟩

/-- **The cells of a dicategory of nets that are not made of identity sectors are determined by the
choices.** -/
theorem isNetsDicategory_unique {T T' : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}}
    (h : IsNetsDicategory O T) (h' : IsNetsDicategory O T') (e : T.toOperations = T'.toOperations) :
    HEq T.toComposition T'.toComposition ∧ HEq T.toAssociator T'.toAssociator := by
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄, e₅⟩, e₆, e₇⟩ :=
    hasInterchangeCells_unique h.interchange h'.interchange e
  obtain ⟨C, W, A⟩ := T
  obtain ⟨C', W', A'⟩ := T'
  obtain rfl : C = C' := e
  have hC := h.interchange.cells
  constructor
  · have u : W.topId = W'.topId := by
      funext x
      obtain ⟨A, B, D, E, H, hx, -⟩ := exists_sector hC x
      obtain ⟨f, hf, hm⟩ := h.topId H x hx
      obtain ⟨f', hf', hm'⟩ := h'.topId H x hx
      obtain ⟨a, ha⟩ := isTopUnitMap_iff O H
      exact iso_eq_of_heq hf hf' (((ha f).1 hm).trans ((ha f').1 hm').symm)
    have b : W.bottomId = W'.bottomId := by
      funext x
      obtain ⟨A, B, D, E, H, hx, -⟩ := exists_sector hC x
      obtain ⟨f, hf, hm⟩ := h.bottomId H x hx
      obtain ⟨f', hf', hm'⟩ := h'.bottomId H x hx
      obtain ⟨a, ha⟩ := isBottomUnitMap_iff O H
      exact iso_eq_of_heq hf hf' (((ha f).1 hm).trans ((ha f').1 hm').symm)
    have v : W.vassoc = W'.vassoc := by
      funext x y z e e'
      obtain ⟨A, B, D, E, H, hx, -, ht⟩ := exists_sector hC x
      obtain ⟨F, L, hy, ht'⟩ := exists_next_sector hC ht e
      obtain ⟨G, M, hz, -⟩ := exists_next_sector hC ht' e'
      obtain ⟨f, hf, hm⟩ := h.vassoc H L M x y z e e' hx hy hz
      obtain ⟨f', hf', hm'⟩ := h'.vassoc H L M x y z e e' hx hy hz
      obtain ⟨a, ha⟩ := isFusionAssociatorMap_iff O H L M
      exact iso_eq_of_heq hf hf' (((ha f).1 hm).trans ((ha f').1 hm').symm)
    obtain ⟨⟨_, _, _, _, _⟩, _, _, _⟩ := W
    obtain ⟨⟨_, _, _, _, _⟩, _, _, _⟩ := W'
    cases u
    cases b
    cases v
    cases e₁
    cases e₂
    cases e₃
    cases e₄
    cases e₅
    rfl
  · have m : A.whiskerAssocM = A'.whiskerAssocM := by
      funext x k z e e'
      obtain ⟨A, B, D, hx, -⟩ := exists_defect hC x
      obtain ⟨M, E, hu⟩ := exists_next_defect hC hx e
      obtain ⟨E', H, hk, -⟩ := exists_next_sector hC hu rfl
      obtain ⟨N, G, hz⟩ := exists_next_defect hC hu e'
      obtain ⟨f, hf, hm⟩ := h.whiskerAssocM D H G x k z e e' hx hk hz
      obtain ⟨f', hf', hm'⟩ := h'.whiskerAssocM D H G x k z e e' hx hk hz
      exact iso_eq_of_heq hf hf' (hm.unique hm')
    have a : A.hassoc = A'.hassoc := by
      funext x y z e e'
      obtain ⟨A, B, D, hx, -⟩ := exists_defect hC x
      obtain ⟨M, E, hy⟩ := exists_next_defect hC hx e
      obtain ⟨N, G, hz⟩ := exists_next_defect hC hy e'
      obtain ⟨f, α, hf, ⟨hs, ht⟩, hα, hm⟩ := h.hassoc D E G x y z e e' hx hy hz
      obtain ⟨f', α', hf', ⟨hs', ht'⟩, hα', hm'⟩ := h'.hassoc D E G x y z e e' hx hy hz
      obtain rfl := isAssociator_unique hm hm'
      exact iso_eq_of_heq hf hf' (DefectHom.ext (hs.trans hs'.symm) (ht.trans ht'.symm)
        fun I y => (hα I y).trans (hα' I y).symm)
    obtain ⟨_, _, _, _⟩ := A
    obtain ⟨_, _, _, _⟩ := A'
    cases m
    cases a
    cases e₆
    cases e₇
    rfl

/-- The isomorphism `σ` of sectors lies over the identities of the defects. -/
def IsOverIdentities {D E : Defect A B} {H L : DefectSector D E} (σ : H.toObj ≅ L.toObj) : Prop :=
  SectorObj.upperFunctor.map σ.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map σ.hom = 𝟙 _

/-- **The switch goes through the horizontal fusion of the two sectors**, by isomorphisms over the
identities of the defects. -/
theorem exists_switch_eq (hT : HasInterchangeCells O T) {D D' : Defect A B} {E E' : Defect B B'}
    {H : DefectSector D D'} {L : DefectSector E E'} {h k e}
    (hh : HEq h H.toObj) (hk : HEq k L.toObj) :
    ∃ (σ : (O.vertical (O.whiskerRight H E) (O.whiskerLeft D' L)).toObj ≅ (O.horizontal H L).toObj)
      (τ : (O.horizontal H L).toObj ≅ (O.vertical (O.whiskerLeft D L) (O.whiskerRight H E')).toObj),
      IsOverIdentities σ ∧ IsOverIdentities τ ∧ HEq (T.switch h k e).hom (σ ≪≫ τ).hom := by
  obtain ⟨_, -, -, -, hs, -⟩ := hT.vacuumFusion
  obtain ⟨f, hf, Y, c, σ, τ, ⟨-, ⟨hσ, hσ'⟩, -⟩, ⟨-, ⟨hτ, hτ'⟩, -⟩, rfl⟩ :=
    hs H L h k e hh hk
  obtain ⟨i, hi, hi'⟩ := Operations.exists_horizontal_iso (O := O) (O' := O) (L := Y)
    (L' := O.horizontal H L) c.isHorizontalFusionUnitary.isHorizontalFusion
    (O.horizontalFusion H L).isHorizontalFusionUnitary.isHorizontalFusion
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩
    (κ := DefectIsoOver.id _) (μ := DefectIsoOver.id _) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  have comp {X : DefectObj} {f g : X ⟶ X} (hf : f = 𝟙 X) (hg : g = 𝟙 X) : f ≫ g = 𝟙 X := by
    rw [hf, hg, Category.id_comp]
  have inv {X : DefectObj} {f g : X ⟶ X} (hf : f = 𝟙 X) (h : f ≫ g = 𝟙 X) : g = 𝟙 X := by
    rwa [hf, Category.id_comp] at h
  have h₁ : SectorObj.upperFunctor.map i.inv = 𝟙 (⟨A, B', O.comp D E⟩ : DefectObj) :=
    inv hi ((SectorObj.upperFunctor.map_comp _ _).symm.trans
      ((congrArg SectorObj.upperFunctor.map i.hom_inv_id).trans (SectorObj.upperFunctor.map_id _)))
  have h₂ : SectorObj.lowerFunctor.map i.inv = 𝟙 (⟨A, B', O.comp D' E'⟩ : DefectObj) :=
    inv hi' ((SectorObj.lowerFunctor.map_comp _ _).symm.trans
      ((congrArg SectorObj.lowerFunctor.map i.hom_inv_id).trans (SectorObj.lowerFunctor.map_id _)))
  refine ⟨σ ≪≫ i, i.symm ≪≫ τ, ⟨(SectorObj.upperFunctor.map_comp _ _).trans (comp hσ hi),
    (SectorObj.lowerFunctor.map_comp _ _).trans (comp hσ' hi')⟩,
    ⟨(SectorObj.upperFunctor.map_comp _ _).trans (comp h₁ hτ),
      (SectorObj.lowerFunctor.map_comp _ _).trans (comp h₂ hτ')⟩, ?_⟩
  simpa using hf

/-- The products of vectors of vacuum sectors with values in the vacuum sector of the composite. -/
abbrev Products (O : FieldTheoryResults.ConformalNets.Operations) : Type _ :=
  ∀ ⦃A B N : FiniteNet⦄ (D : Defect A B) (E : Defect B N),
    (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule → (O.vacuum E).sector.space →
      (O.vacuum (O.comp D E)).sector.space

/-- `m ξ η` is the value of the right expansion at the vector `ξ ⊠ η`. -/
def IsExpansionProduct (T : Dicategory.Transformations K) (m : Products O) : Prop :=
  ∀ ⦃A B N : FiniteNet⦄ (D : Defect A B) (E : Defect B N) x y e, HEq x (⟨A, B, D⟩ : DefectObj) →
    HEq y (⟨B, N, E⟩ : DefectObj) →
      ∃ f : (O.whiskerRight (O.vacuum D) E).toObj ⟶ (O.vacuum (O.comp D E)).toObj,
        HEq (T.expandR x y e).hom f ∧ ∀ ξ η, f.toCLM ((O.rightFusion (O.vacuum D) E).iso
          ((O.rightFusion (O.vacuum D) E).product.tmul ξ η)) = m D E ξ η

/-- **The expansions are associative**: `(ξ ⊠ η) ⊠ ζ` and `ξ ⊠ (η ⊠ ζ)` are the same vector of the
vacuum sector of three composed defects, up to the associator of these. -/
theorem expand_associative (hT : HasInterchangeCells O T) : ∃ m : Products O,
    IsExpansionProduct T m ∧ ∀ {A B B' N : FiniteNet} (D : Defect A B) (E : Defect B B')
      (G : Defect B' N) ξ η θ ζ, (∀ v, θ.1 v = m D E ξ (η.1 v)) →
        (O.vacuumFunctor.map (O.compAssociator D E G).hom).toCLM (m (O.comp D E) G θ ζ) =
          m D (O.comp E G) ξ (m E G η ζ) := by
  obtain ⟨Ω, hv, -⟩ := hT.vacuumFusion
  refine ⟨fun _ _ _ D E => VacuumFusionTests.fuse Ω D E, fun _ _ _ D E x y e hx hy => ?_,
    fun D E G ξ η θ ζ => VacuumFusionTests.associative Ω D E G ξ η θ ζ⟩
  obtain ⟨f, _, hf, -, rfl, -⟩ := hv D E x y e hx hy
  exact ⟨_, hf, fun _ _ => rfl⟩

end Determined

section MonoidalStructures

open Dicategory FunctorsTests
open ConcreteTwoCategory (smc Hom)

variable {O : FieldTheoryResults.ConformalNets.Operations} {X Y Z : smc.{1, 0}.Obj}

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  VonNeumannAlgebra.instHomCoe ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The tensor product of two objects of a symmetric monoidal category. -/
abbrev tensorCell (x y : X.carrier) : X.carrier := X.str.monoidal.tensorObj x y

/-- The comparison of a symmetric monoidal functor with tensor products. -/
def comparison (f : X ⟶ Y) (x y : X.carrier) :
    tensorCell (f.toFunctor.obj x) (f.toFunctor.obj y) ≅ f.toFunctor.obj (tensorCell x y) :=
  letI := X.str.monoidal
  letI := X.str.symmetric
  letI := Y.str.monoidal
  letI := Y.str.symmetric
  letI : f.toFunctor.Braided := f.str
  Functor.Monoidal.μIso f.toFunctor x y

/-- The comparison of a symmetric monoidal functor with units. -/
def unitComparison (f : X ⟶ Y) :
    Y.str.monoidal.tensorUnit ≅ f.toFunctor.obj X.str.monoidal.tensorUnit :=
  letI := X.str.monoidal
  letI := X.str.symmetric
  letI := Y.str.monoidal
  letI := Y.str.symmetric
  letI : f.toFunctor.Braided := f.str
  Functor.Monoidal.εIso f.toFunctor

/-- If two structures on a functor have the same composite with `g`, then `g` maps their comparisons
to the same morphisms. -/
theorem map_comparison_eq {f : X ⟶ Y} {s : smc.{1, 0}.MapStr X.str Y.str f.toFunctor} {g : Y ⟶ Z}
    (h : (Hom.mk f.toFunctor s : X ⟶ Y) ≫ g = f ≫ g) :
    (∀ x y, g.toFunctor.map (comparison (Hom.mk f.toFunctor s : X ⟶ Y) x y).hom =
        g.toFunctor.map (comparison f x y).hom) ∧
      g.toFunctor.map (unitComparison (Hom.mk f.toFunctor s : X ⟶ Y)).hom =
        g.toFunctor.map (unitComparison f).hom := by
  have h' : smc.{1, 0}.compStr s g.str = smc.{1, 0}.compStr f.str g.str := by
    injection h
  have key {F : X.carrier ⥤ Z.carrier} {t t' : smc.{1, 0}.MapStr X.str Z.str F} (e : t = t') :
      (∀ x y, (comparison (Hom.mk F t : X ⟶ Z) x y).hom =
          (comparison (Hom.mk F t' : X ⟶ Z) x y).hom) ∧
        (unitComparison (Hom.mk F t : X ⟶ Z)).hom =
          (unitComparison (Hom.mk F t' : X ⟶ Z)).hom := by
    rw [e]
    exact ⟨fun _ _ => rfl, rfl⟩
  exact ⟨fun x y => (cancel_epi (comparison g (f.toFunctor.obj x) (f.toFunctor.obj y)).hom).1
    ((key h').1 x y), (cancel_epi (unitComparison g).hom).1 (key h').2⟩

/-- The identity defect has one automorphism over the identities of the nets: nothing sits at its
colour change. -/
theorem identity_end_eq {A : FiniteNet} (f : identityFunctor.obj A ⟶ identityFunctor.obj A)
    (hs : DefectObj.srcFunctor.map f = 𝟙 A) (ht : DefectObj.tgtFunctor.map f = 𝟙 A) : f = 𝟙 _ := by
  refine DefectHom.ext hs ht fun I x => congrArg (fun g => g x)
    (show f.iso.hom I = VonNeumannAlgebra.NormalStarAlgHom.id _ from ?_)
  refine VonNeumannAlgebra.NormalStarAlgHom.ext fun z => Subtype.ext (DFunLike.congr_fun
    (VonNeumannAlgebra.IsNormalMap.eq_of_eqOn_generators
      ((FurtherNotions.ConformalNets.isGeneratedBy_colours A.isConformal I).2
        (VonNeumannAlgebra.subset_generated _)) (f.iso.hom I).rep
      (VonNeumannAlgebra.NormalStarAlgHom.id _).rep (f.iso.hom I).isNormalMap_rep
      (VonNeumannAlgebra.NormalStarAlgHom.id _).isNormalMap_rep ?_) z)
  rintro _ (h | h) <;> simp only [Set.mem_iUnion] at h <;> obtain ⟨K, g, y, rfl⟩ := h
  · exact ⟨_, rfl, congrArg Subtype.val ((f.iso.natural_white g y).trans (congrArg
      (fun α : NetIso A.net A.net => (BicolouredNet.identity A.net).white g (α.hom K y)) hs))⟩
  · exact ⟨_, rfl, congrArg Subtype.val ((f.iso.natural_black g y).trans (congrArg
      (fun α : NetIso A.net A.net => (BicolouredNet.identity A.net).black g (α.hom K y)) ht))⟩

variable {T : Dicategory.Operations smc.{1, 0}}

/-- An identity 1-cell has one automorphism over the identities of its ends. -/
theorem idCell₁_end_eq (h : HasNetOperations O T) {z : T.C₀.carrier}
    (f : T.id₁.toFunctor.obj z ⟶ T.id₁.toFunctor.obj z) (hs : T.s₀.toFunctor.map f = 𝟙 _)
    (ht : T.t₀.toFunctor.map f = 𝟙 _) : f = 𝟙 _ := by
  obtain ⟨⟨⟨h₀, h₁, -⟩, a, b, -, -⟩, c, -⟩ := h
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _,
    _, _, _, _, _⟩ := T
  cases h₀
  cases h₁
  cases a
  cases b
  cases c
  exact identity_end_eq f hs ht

/-- **The horizontal identity is symmetric monoidal in one way**: its source and its target, as
symmetric monoidal functors, determine its structure. -/
theorem id₁_unique (h : HasNetOperations O T) {i : T.C₀ ⟶ T.C₁}
    (e : i.toFunctor = T.id₁.toFunctor) (hs : i ≫ T.s₀ = 𝟙 _) (ht : i ≫ T.t₀ = 𝟙 _) :
    i = T.id₁ := by
  obtain ⟨F, s⟩ := i
  obtain rfl : F = T.id₁.toFunctor := e
  obtain ⟨a, a'⟩ := map_comparison_eq (hs.trans T.id₁_source.symm)
  obtain ⟨b, b'⟩ := map_comparison_eq (ht.trans T.id₁_target.symm)
  have key {x : T.C₁.carrier} {z : T.C₀.carrier} {f g : x ≅ T.id₁.toFunctor.obj z}
      (k : T.s₀.toFunctor.map f.hom = T.s₀.toFunctor.map g.hom)
      (k' : T.t₀.toFunctor.map f.hom = T.t₀.toFunctor.map g.hom) : f.hom = g.hom :=
    ((Iso.inv_comp_eq g).1 (idCell₁_end_eq h (g.inv ≫ f.hom)
      (by rw [Functor.map_comp, k, ← Functor.map_comp, g.inv_hom_id, CategoryTheory.Functor.map_id])
      (by rw [Functor.map_comp, k', ← Functor.map_comp, g.inv_hom_id,
        CategoryTheory.Functor.map_id]))).trans (Category.comp_id _)
  let := T.C₀.str.monoidal
  let := T.C₀.str.symmetric
  let := T.C₁.str.monoidal
  let := T.C₁.str.symmetric
  exact congrArg (Hom.mk _) (ConcreteTwoCategory.braided_eq (key a' b') fun x y =>
    key (a x y) (b x y))

/-- **Operations with values in sectors are symmetric monoidal in one way up to 3-morphisms**: two
structures with the same sources and targets have comparisons that differ by these. -/
theorem exists_threeCell_comparison {C : Cells smc.{1, 0}} {f : X ⟶ C.C₂}
    {s : smc.{1, 0}.MapStr X.str C.C₂.str f.toFunctor}
    (hs : (Hom.mk f.toFunctor s : X ⟶ C.C₂) ≫ C.s₁ = f ≫ C.s₁)
    (ht : (Hom.mk f.toFunctor s : X ⟶ C.C₂) ≫ C.t₁ = f ≫ C.t₁) (x y : X.carrier) :
    ∃ a : C.ThreeCell (f.toFunctor.obj (tensorCell x y)) (f.toFunctor.obj (tensorCell x y)),
      (comparison (Hom.mk f.toFunctor s : X ⟶ C.C₂) x y).hom = (comparison f x y).hom ≫ a.1 := by
  have key {g : C.C₂ ⟶ C.C₁} (h : (Hom.mk f.toFunctor s : X ⟶ C.C₂) ≫ g = f ≫ g) :
      IsEqToHom (g.toFunctor.map ((comparison f x y).inv ≫
        (comparison (Hom.mk f.toFunctor s : X ⟶ C.C₂) x y).hom)) :=
    ⟨rfl, by
      rw [Functor.map_comp, (map_comparison_eq h).1, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id]
      rfl⟩
  exact ⟨⟨_, key hs, key ht⟩, by simp⟩

/-- The identity 2-cell of a defect is its vacuum sector. -/
theorem idCell₂_heq (h : HasNetOperations O T) {x : T.C₁.carrier} {D : DefectObj} (hx : HEq x D) :
    HEq (T.id₂.toFunctor.obj x) (O.vacuumFunctor.obj D) := by
  obtain ⟨F, hF, hm⟩ := h.id₂
  cases (existsUnique_isVacuumFunctor O).unique hm O.isVacuumFunctor
  obtain ⟨⟨-, h₁, h₂⟩, -⟩ := h.cells
  obtain ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, ⟨_, _⟩, _, _, _, _,
    _, _, _⟩ := T
  cases h₁
  cases h₂
  cases hF
  cases hx
  rfl

/-- **The vacuum sector of a tensor product of defects is the tensor product of their vacuum sectors
in one way up to a central element** of the upper half of the tensor product. -/
theorem exists_central_comparison (h : HasNetOperations O T)
    {s : smc.{1, 0}.MapStr T.C₁.str T.C₂.str T.id₂.toFunctor}
    (hs : (Hom.mk T.id₂.toFunctor s : T.C₁ ⟶ T.C₂) ≫ T.s₁ = 𝟙 _)
    (ht : (Hom.mk T.id₂.toFunctor s : T.C₁ ⟶ T.C₂) ≫ T.t₁ = 𝟙 _) (x y : T.C₁.carrier) :
    ∃ (D : DefectObj) (m : O.vacuumFunctor.obj D ⟶ O.vacuumFunctor.obj D)
      (b : (D.defect.net.alg BiInterval.standard).Elements)
      (a : T.ThreeCell (T.id₂.toFunctor.obj (tensorCell x y))
        (T.id₂.toFunctor.obj (tensorCell x y))),
      (comparison (Hom.mk T.id₂.toFunctor s : T.C₁ ⟶ T.C₂) x y).hom =
          (comparison T.id₂ x y).hom ≫ a.1 ∧
        HEq (tensorCell x y) D ∧ HEq a.1 m ∧ (∀ c, b * c = c * b) ∧
          ∀ v, m.toCLM v = (O.vacuum D.defect).sector.upper _ BiInterval.isUpper_standard b v := by
  obtain ⟨a, ha⟩ := exists_threeCell_comparison (hs.trans T.id₂_source.symm)
    (ht.trans T.id₂_target.symm) x y
  obtain ⟨A, B, D, hx, -⟩ := exists_defect h.cells (tensorCell x y)
  obtain ⟨m, b, hm, hb, hv⟩ := threeCell_vacuum
    ((hasNetMorphisms_iff_hasNetCells T.toCells).2 h.cells) O ⟨A, B, D⟩ _ (idCell₂_heq h hx) a
  exact ⟨_, m, b, a, ha, hx, hm, hb, hv⟩

end MonoidalStructures

end FieldTheoryResults.ConformalNets.ThreeCategoryTests

end
