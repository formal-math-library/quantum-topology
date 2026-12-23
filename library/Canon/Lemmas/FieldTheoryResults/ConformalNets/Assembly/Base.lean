/-
The cells and the structure morphisms of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Choices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalIdentity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftFunctor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightFunctor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityPairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingEnds
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# Cells and structure morphisms

Finite nets, defects and sectors with their tensor products are objects of symmetric monoidal
categories, sources and targets are morphisms, and so are identity defects, composition of
defects, vacuum sectors, whiskers and identity sectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.netCells`: the cells.
* `FieldTheoryResults.ConformalNets.identityHom`, `FieldTheoryResults.ConformalNets.Operations.compHom`,
  `FieldTheoryResults.ConformalNets.Operations.vacuumHom`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerRightHom`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerLeftHom`,
  `FieldTheoryResults.ConformalNets.Choices.leftIdHom`, `FieldTheoryResults.ConformalNets.Choices.rightIdHom`: the
  structure morphisms.
-/

noncomputable section

namespace FieldTheoryResults

open CategoryTheory

/-- Two morphisms out of one object that are equal up to equalities of their ends differ by the
equality of their targets. -/
theorem IsEqUpTo.exists_comp_eqToHom {C : Type*} [Category C] {x y y' : C} {f : x ⟶ y}
    {g : x ⟶ y'} (h : IsEqUpTo f g) : ∃ e : y = y', f ≫ eqToHom e = g := by
  obtain ⟨_, e, h⟩ := h
  exact ⟨e.symm, by simp [h]⟩

end FieldTheoryResults

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided
  identityBraided Operations.compBraided Operations.vacuumBraided

open SectorObj (upperFunctor lowerFunctor)

/-- Finite nets as an object of symmetric monoidal categories. -/
abbrev netCellObj : smc.{1, 0}.Obj :=
  ⟨FiniteNet, ⟨FiniteNet.monoidalCategory, FiniteNet.symmetricCategory⟩⟩

/-- Defects as an object of symmetric monoidal categories. -/
abbrev defectCellObj : smc.{1, 0}.Obj :=
  ⟨DefectObj, ⟨DefectObj.monoidalCategory, DefectObj.symmetricCategory⟩⟩

/-- Sectors as an object of symmetric monoidal categories. -/
abbrev sectorCellObj : smc.{1, 0}.Obj :=
  ⟨SectorObj, ⟨SectorObj.monoidalCategory, SectorObj.symmetricCategory⟩⟩

/-- Upper and lower defects have one source, with the structures. -/
theorem lowerFunctor_src :
    (⟨lowerFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ : Σ J : SectorObj ⥤ FiniteNet,
        J.Braided) = ⟨upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
  sigma_braided_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm)
    ((Category.comp_id _).trans rfl) fun _ _ => (Category.comp_id _).trans rfl

/-- Upper and lower defects have one target, with the structures. -/
theorem lowerFunctor_tgt :
    (⟨lowerFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ : Σ J : SectorObj ⥤ FiniteNet,
        J.Braided) = ⟨upperFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :=
  sigma_braided_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm)
    ((Category.comp_id _).trans rfl) fun _ _ => (Category.comp_id _).trans rfl

/-- Source and target of sectors lift isomorphisms with one source and one target. -/
theorem exists_lift_cell (H : SectorObj) {D E : DefectObj} (φ : upperFunctor.obj H ≅ D)
    (ψ : lowerFunctor.obj H ≅ E)
    (hs : IsEqUpTo (DefectObj.srcFunctor.map φ.hom) (DefectObj.srcFunctor.map ψ.hom))
    (ht : IsEqUpTo (DefectObj.tgtFunctor.map φ.hom) (DefectObj.tgtFunctor.map ψ.hom)) :
    ∃ (K : SectorObj) (e : H ≅ K) (hu : upperFunctor.obj K = D) (hl : lowerFunctor.obj K = E),
      upperFunctor.map e.hom ≫ eqToHom hu = φ.hom ∧
        lowerFunctor.map e.hom ≫ eqToHom hl = ψ.hom := by
  exact exists_lift_sector H φ ψ (IsEqUpTo.exists_comp_eqToHom hs)
    (IsEqUpTo.exists_comp_eqToHom ht)

/-- **The cells**: nets, defects and sectors with their sources and targets. -/
abbrev netCells : Dicategory.Cells smc.{1, 0} where
  C₀ := netCellObj
  C₁ := defectCellObj
  C₂ := sectorCellObj
  s₀ := ⟨DefectObj.srcFunctor, DefectObj.srcBraided⟩
  t₀ := ⟨DefectObj.tgtFunctor, DefectObj.tgtBraided⟩
  s₁ := ⟨upperFunctor, SectorObj.upperBraided⟩
  t₁ := ⟨lowerFunctor, SectorObj.lowerBraided⟩
  target_source := ConcreteTwoCategory.hom_eq_of_sigma lowerFunctor_src
  target_target := ConcreteTwoCategory.hom_eq_of_sigma lowerFunctor_tgt
  isIso₀ f := IsGroupoid.all_isIso (C := FiniteNet) f
  isIso₁ f := IsGroupoid.all_isIso (C := DefectObj) f
  fibration₁ X _ _ φ ψ := exists_lift_defect X φ ψ
  fibration₂ H _ _ φ ψ := exists_lift_cell H φ ψ

/-- The identity defects as a morphism. -/
abbrev identityHom : netCells.C₀ ⟶ netCells.C₁ :=
  ⟨identityFunctor, identityBraided⟩

/-- The source of the identity defect is the net. -/
theorem identityHom_source : identityHom ≫ netCells.s₀ = 𝟙 netCells.C₀ :=
  ConcreteTwoCategory.hom_eq_of_sigma <| sigma_braided_ext
    (J := identityFunctor ⋙ DefectObj.srcFunctor) (K := 𝟭 FiniteNet)
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (((Category.comp_id _).trans (Category.id_comp _)).trans (by rfl))
    fun a b => ((Category.comp_id _).trans (Category.id_comp _)).trans
      ((src_identityComparison a b).trans (by rfl))

/-- The target of the identity defect is the net. -/
theorem identityHom_target : identityHom ≫ netCells.t₀ = 𝟙 netCells.C₀ :=
  ConcreteTwoCategory.hom_eq_of_sigma <| sigma_braided_ext
    (J := identityFunctor ⋙ DefectObj.tgtFunctor) (K := 𝟭 FiniteNet)
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (((Category.comp_id _).trans (Category.id_comp _)).trans (by rfl))
    fun a b => ((Category.comp_id _).trans (Category.id_comp _)).trans
      ((tgt_identityComparison a b).trans (by rfl))

namespace Operations

variable (O : Operations)

/-- Composition of defects as a morphism. -/
abbrev compHom : netCells.H ⟶ netCells.C₁ :=
  ⟨O.compFunctor, O.compBraided⟩

/-- The source of a composite is that of the first defect. -/
theorem compHom_source : O.compHom ≫ netCells.s₀ = netCells.hLeft ≫ netCells.s₀ :=
  ConcreteTwoCategory.hom_eq_of_sigma O.compFunctor_src

/-- The target of a composite is that of the second defect. -/
theorem compHom_target : O.compHom ≫ netCells.t₀ = netCells.hRight ≫ netCells.t₀ :=
  ConcreteTwoCategory.hom_eq_of_sigma O.compFunctor_tgt

/-- The vacuum sectors as a morphism. -/
abbrev vacuumHom : netCells.C₁ ⟶ netCells.C₂ :=
  ⟨O.vacuumFunctor, O.vacuumBraided⟩

/-- The upper defect of a vacuum sector is the defect. -/
theorem vacuumHom_source : O.vacuumHom ≫ netCells.s₁ = 𝟙 netCells.C₁ :=
  ConcreteTwoCategory.hom_eq_of_sigma <| sigma_braided_ext
    (J := O.vacuumFunctor ⋙ upperFunctor) (K := 𝟭 DefectObj) O.vacuumFunctor_upper
    (((Category.comp_id _).trans (Category.id_comp _)).trans (O.upper_vacuumUnit.trans (by rfl)))
    fun X Y => ((Category.comp_id _).trans (Category.id_comp _)).trans
      ((O.upper_vacuumComparison X Y).trans (by rfl))

/-- The lower defect of a vacuum sector is the defect. -/
theorem vacuumHom_target : O.vacuumHom ≫ netCells.t₁ = 𝟙 netCells.C₁ :=
  ConcreteTwoCategory.hom_eq_of_sigma <| sigma_braided_ext
    (J := O.vacuumFunctor ⋙ lowerFunctor) (K := 𝟭 DefectObj) O.vacuumFunctor_lower
    (((Category.comp_id _).trans (Category.id_comp _)).trans (O.lower_vacuumUnit.trans (by rfl)))
    fun X Y => ((Category.comp_id _).trans (Category.id_comp _)).trans
      ((O.lower_vacuumComparison X Y).trans (by rfl))

/-- The right whisker as a morphism. -/
abbrev whiskerRightHom (M : O.MiddleSplitting) : netCells.R ⟶ netCells.C₂ :=
  ⟨O.whiskerRightFunctor, O.whiskerRightBraided M⟩

/-- The upper defect of a right whisker is the composite of the upper defect and the defect. -/
theorem whiskerRightHom_source (M : O.MiddleSplitting) :
    O.whiskerRightHom M ≫ netCells.s₁ = netCells.rSource ≫ O.compHom := by
  have e : (ConcreteTwoCategory.fst (netCells.t₁ ≫ netCells.t₀) netCells.s₀ ≫ netCells.s₁) ≫
      netCells.t₀ = ConcreteTwoCategory.snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀ ≫
        netCells.s₀ := by
    rw [Category.assoc, ← netCells.target_target]
    exact ConcreteTwoCategory.pullback_square _ _
  have s : (⟨(StrictPullback.π₁ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
        upperFunctor) ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : RightWhiskerPairs ⥤ FiniteNet, J.Braided) =
      ⟨StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
        DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.R ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : RightWhiskerPairs ⥤ FiniteNet, J.Braided)) e
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq s
  exact ConcreteTwoCategory.hom_eq_of_sigma
    (O.whiskerRightFunctor_upper M (congrArg Sigma.fst s))

/-- The lower defect of a right whisker is the composite of the lower defect and the defect. -/
theorem whiskerRightHom_target (M : O.MiddleSplitting) :
    O.whiskerRightHom M ≫ netCells.t₁ = netCells.rTarget ≫ O.compHom := by
  have e : (ConcreteTwoCategory.fst (netCells.t₁ ≫ netCells.t₀) netCells.s₀ ≫ netCells.t₁) ≫
      netCells.t₀ = ConcreteTwoCategory.snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀ ≫
        netCells.s₀ := by
    rw [Category.assoc]
    exact ConcreteTwoCategory.pullback_square _ _
  have s : (⟨(StrictPullback.π₁ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
        lowerFunctor) ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : RightWhiskerPairs ⥤ FiniteNet, J.Braided) =
      ⟨StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
        DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.R ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : RightWhiskerPairs ⥤ FiniteNet, J.Braided)) e
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq s
  exact ConcreteTwoCategory.hom_eq_of_sigma
    (O.whiskerRightFunctor_lower M (congrArg Sigma.fst s))

/-- The left whisker as a morphism. -/
abbrev whiskerLeftHom (M : O.MiddleSplitting) : netCells.L ⟶ netCells.C₂ :=
  ⟨O.whiskerLeftFunctor, O.whiskerLeftBraided M⟩

/-- The upper defect of a left whisker is the composite of the defect and the upper defect. -/
theorem whiskerLeftHom_source (M : O.MiddleSplitting) :
    O.whiskerLeftHom M ≫ netCells.s₁ = netCells.lSource ≫ O.compHom := by
  have : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor :=
    inferInstanceAs (IsIsofibration (upperFunctor ⋙ DefectObj.srcFunctor))
  have e : ConcreteTwoCategory.fst netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₀ =
      (ConcreteTwoCategory.snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.s₁) ≫
        netCells.s₀ := by
    rw [Category.assoc]
    exact ConcreteTwoCategory.pullback_square _ _
  have s : (⟨StrictPullback.π₁ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
        DefectObj.tgtFunctor, inferInstance⟩ : Σ J : LeftWhiskerPairs ⥤ FiniteNet, J.Braided) =
      ⟨(StrictPullback.π₂ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
        upperFunctor) ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.L ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftWhiskerPairs ⥤ FiniteNet, J.Braided)) e
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq s
  exact ConcreteTwoCategory.hom_eq_of_sigma
    (O.whiskerLeftFunctor_upper M (congrArg Sigma.fst s))

/-- The lower defect of a left whisker is the composite of the defect and the lower defect. -/
theorem whiskerLeftHom_target (M : O.MiddleSplitting) :
    O.whiskerLeftHom M ≫ netCells.t₁ = netCells.lTarget ≫ O.compHom := by
  have : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor :=
    inferInstanceAs (IsIsofibration (upperFunctor ⋙ DefectObj.srcFunctor))
  have e : ConcreteTwoCategory.fst netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₀ =
      (ConcreteTwoCategory.snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₁) ≫
        netCells.s₀ := by
    rw [Category.assoc, netCells.target_source]
    exact ConcreteTwoCategory.pullback_square _ _
  have s : (⟨StrictPullback.π₁ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
        DefectObj.tgtFunctor, inferInstance⟩ : Σ J : LeftWhiskerPairs ⥤ FiniteNet, J.Braided) =
      ⟨(StrictPullback.π₂ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
        lowerFunctor) ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.L ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftWhiskerPairs ⥤ FiniteNet, J.Braided)) e
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq s
  exact ConcreteTwoCategory.hom_eq_of_sigma
    (O.whiskerLeftFunctor_lower M (congrArg Sigma.fst s))

end Operations

namespace Choices

variable (C : Choices)

/-- The upper left identities as a morphism. -/
abbrev leftIdHom : netCells.C₁ ⟶ netCells.C₂ :=
  letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  ⟨(C.op.leftTwisting C.isLeftTwist).functor,
    Operations.Twisting.functorBraided (C.op.leftUnit_isTensorCompatible C.isLeftTwist)⟩

/-- Its lower defect is the defect. -/
theorem leftIdHom_target : C.leftIdHom ≫ netCells.t₁ = 𝟙 netCells.C₁ :=
  letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  ConcreteTwoCategory.hom_eq_of_sigma
    (Operations.Twisting.functorBraided_lower (C.op.leftUnit_isTensorCompatible C.isLeftTwist))

/-- Its upper defect is the composite with the identity defect on the left. -/
theorem leftIdHom_source : C.leftIdHom ≫ netCells.s₁ =
    netCells.leftUnitPair identityHom identityHom_target ≫ C.op.compHom :=
  letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  ConcreteTwoCategory.hom_eq_of_sigma
    (Operations.Twisting.functorBraided_upper (C.op.leftUnit_isTensorCompatible C.isLeftTwist))

/-- The upper right identities as a morphism. -/
abbrev rightIdHom : netCells.C₁ ⟶ netCells.C₂ :=
  letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  ⟨(C.op.rightTwisting C.isRightTwist).functor,
    Operations.Twisting.functorBraided (C.op.rightUnit_isTensorCompatible C.isRightTwist)⟩

/-- Its lower defect is the defect. -/
theorem rightIdHom_target : C.rightIdHom ≫ netCells.t₁ = 𝟙 netCells.C₁ :=
  letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  ConcreteTwoCategory.hom_eq_of_sigma
    (Operations.Twisting.functorBraided_lower (C.op.rightUnit_isTensorCompatible C.isRightTwist))

/-- Its upper defect is the composite with the identity defect on the right. -/
theorem rightIdHom_source : C.rightIdHom ≫ netCells.s₁ =
    netCells.rightUnitPair identityHom identityHom_source ≫ C.op.compHom :=
  letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  ConcreteTwoCategory.hom_eq_of_sigma
    (Operations.Twisting.functorBraided_upper (C.op.rightUnit_isTensorCompatible C.isRightTwist))

end Choices

end FieldTheoryResults.ConformalNets

end
