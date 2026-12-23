/-
The right identity pass and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityPasses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassGapTensorRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassMonoidal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassTwistTensorRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassTensorRight

/-!
# The right identity pass is monoidal

On the right the quasi-identity is a second unit, so tensor products of bounded vectors for the
gluing interval enter besides the comparisons of whiskers, of identity defects and of identity
sectors with tensor products. Read through these, the pass at a tensor product of sectors is on
vectors the tensor product of the passes.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.passRight_tensor_apply`: the pass of a tensor product.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
open Functor.LaxMonoidal (μ)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)
open BiInterval (standard)

/-- A tensor product of bounded vectors of two vacuum sectors for the gluing intervals is one of
the vacuum sector of the tensor product. -/
theorem exists_boundedVector_vacuumTensor {O : Operations} (M : O.MiddleSplitting)
    (Y Y' : DefectObj)
    (ξ₁ : (O.middle Y.tgt).boundedVectors (O.vacuum Y.defect).sector.firstBimodule)
    (ξ₂ : (O.middle Y'.tgt).boundedVectors (O.vacuum Y'.defect).sector.firstBimodule) :
    ∃ ξ : (O.middle (Y.tgt.tensor Y'.tgt)).boundedVectors
        (O.vacuum (DefectObj.tensor Y Y').defect).sector.firstBimodule,
      ∀ v, O.vacuumTensorSpace Y Y' (ξ.1 v) = map ξ₁.1 ξ₂.1 (M.iso Y.tgt Y'.tgt v) := by
  have hU := O.isTensor_vacuumTensorSpace Y Y'
  exact exists_tensor_boundedVector ((Y.tgt.tensorProduct Y'.tgt).bijective gluingInterval)
    (M.isTensorSplit Y.tgt Y'.tgt) (X₁ := (O.vacuum Y.defect).sector.firstBimodule)
    (X₂ := (O.vacuum Y'.defect).sector.firstBimodule)
    (X := (O.vacuum (DefectObj.tensor Y Y').defect).sector.firstBimodule)
    (U := O.vacuumTensorSpace Y Y')
    (fun z x hz v => (hU.2.1 _ _ _ v).1 _
      ((Y.tgt.tensorProduct Y'.tgt).map_left toGluingBlack z x hz))
    (fun z y hz v => (hU.2.1 _ _ _ v).2 _
      ((Y.tgt.tensorProduct Y'.tgt).map_right toGluingBlack z y hz)) ξ₁ ξ₂

namespace Choices

variable (C : Choices)

/-- The comparison of right identity sectors with tensor products. -/
abbrev rightUnitComparison (X Y : DefectObj) :
    SectorObj.tensor (C.op.rightUnitObj X) (C.op.rightUnitObj Y) ⟶
      C.op.rightUnitObj (DefectObj.tensor X Y) :=
  letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist) X Y

/-- Its defects. -/
theorem rightUnitComparison_boundary (X Y : DefectObj) :
    (C.op.splitTensor (X := X) (Y := identityFunctor.obj X.tgt)
          (X' := Y) (Y' := identityFunctor.obj Y.tgt) rfl rfl ≫
        upperFunctor.map (C.rightUnitComparison X Y) =
      C.op.compMap (X := DefectObj.tensor X Y) (X' := DefectObj.tensor X Y)
        (Y := DefectObj.tensor (identityFunctor.obj X.tgt) (identityFunctor.obj Y.tgt))
        (Y' := identityFunctor.obj (X.tgt.tensor Y.tgt)) rfl rfl (𝟙 _)
        (identityComparison X.tgt Y.tgt)
        (comp_eqToHom_of_id rfl (src_identityComparison X.tgt Y.tgt))) ∧
    lowerFunctor.map (C.rightUnitComparison X Y) = 𝟙 (DefectObj.tensor X Y) := by
  let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  have h := Operations.Twisting.isTwistHom_comparison
    (C.op.rightUnit_isTensorCompatible C.isRightTwist) X Y
  exact ⟨(congrArg (_ ≫ ·) h.1).trans (C.op.isRightPairComparison_μ X Y), h.2.1⟩

/-- The tensor product of two right pass twists reads through a unitary as the twist of the tensor
product. -/
theorem exists_rightUnitTensor (hab : C.rightFirst.IsPreserving ∧ C.rightSecond.IsPreserving)
    (X Y : DefectObj) :
    ∃ U : (C.op.rightUnit (DefectObj.tensor X Y).defect).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (C.op.rightUnit X.defect).sector.space (C.op.rightUnit Y.defect).sector.space,
      (∀ x, U ((C.rightUnitComparison X Y).toCLM x) =
        SectorObj.space (C.op.rightUnitObj X) (C.op.rightUnitObj Y) x) ∧
      ∀ v, U (C.rightPassTwist (DefectObj.tensor X Y).defect v) = map
        ((C.rightPassTwist X.defect).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.rightUnit X.defect).sector.space)
        ((C.rightPassTwist Y.defect).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.rightUnit Y.defect).sector.space)
        (C.op.tensorStandardIso X Y v) := by
  let t := Operations.tensorTwist (H := C.op.rightUnitObj X) (K := C.op.rightUnitObj Y)
    (C.rightPassTwist X.defect) (C.rightPassTwist Y.defect)
  let p := C.rightPassTwist (DefectObj.tensor X Y).defect
  refine ⟨p.symm.trans (t.trans (SectorObj.space (C.op.rightUnitObj X) (C.op.rightUnitObj Y))),
    fun x => ?_, fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := t.surjective x
    exact (congrArg (fun z => SectorObj.space (C.op.rightUnitObj X) (C.op.rightUnitObj Y)
      (t (p.symm z))) (C.rightPassTwist_tensor hab X Y v)).trans
      (congrArg (fun z => SectorObj.space (C.op.rightUnitObj X) (C.op.rightUnitObj Y) (t z))
        (p.symm_apply_apply v))
  · exact (congrArg (fun z => SectorObj.space (C.op.rightUnitObj X) (C.op.rightUnitObj Y) (t z))
      (p.symm_apply_apply v)).trans (Operations.space_tensorTwist _ _ v)

/-- An operator that undoes the comparison of right whiskers with an identity and then splits. -/
theorem whiskerRightComparison_spec (h h' : SectorObj)
    (a : SectorObj.tensor (C.op.whiskerRightObj h (identityFunctor.obj h.tgt) rfl)
        (C.op.whiskerRightObj h' (identityFunctor.obj h'.tgt) rfl) ⟶
      C.op.whiskerRightObj (SectorObj.tensor h h') (identityFunctor.obj (h.tgt.tensor h'.tgt)) rfl)
    (ha : C.op.splitWhiskerRight C.middleSplitting (Y := identityFunctor.obj h.tgt)
        (Y' := identityFunctor.obj h'.tgt) (H := h) (H' := h') rfl rfl ≫ a =
      C.whiskerRightIdentitySplit h h') :
    IsIso a ∧
      C.op.splitTensor (X := upperFunctor.obj h) (Y := identityFunctor.obj h.tgt)
          (X' := upperFunctor.obj h') (Y' := identityFunctor.obj h'.tgt) rfl rfl ≫
          upperFunctor.map a =
        C.op.compMap
          (X := DefectObj.tensor (upperFunctor.obj h) (upperFunctor.obj h'))
          (X' := DefectObj.tensor (upperFunctor.obj h) (upperFunctor.obj h'))
          (Y := DefectObj.tensor (identityFunctor.obj h.tgt) (identityFunctor.obj h'.tgt))
          (Y' := identityFunctor.obj (h.tgt.tensor h'.tgt)) rfl rfl (𝟙 _)
          (identityComparison h.tgt h'.tgt)
          (comp_eqToHom_of_id rfl (src_identityComparison h.tgt h'.tgt)) ∧
      C.op.splitTensor (X := lowerFunctor.obj h) (Y := identityFunctor.obj h.tgt)
          (X' := lowerFunctor.obj h') (Y' := identityFunctor.obj h'.tgt) rfl rfl ≫
          lowerFunctor.map a =
        C.op.compMap
          (X := DefectObj.tensor (lowerFunctor.obj h) (lowerFunctor.obj h'))
          (X' := DefectObj.tensor (lowerFunctor.obj h) (lowerFunctor.obj h'))
          (Y := DefectObj.tensor (identityFunctor.obj h.tgt) (identityFunctor.obj h'.tgt))
          (Y' := identityFunctor.obj (h.tgt.tensor h'.tgt)) rfl rfl (𝟙 _)
          (identityComparison h.tgt h'.tgt)
          (comp_eqToHom_of_id rfl (src_identityComparison h.tgt h'.tgt)) := by
  refine ⟨?_, ?_, ?_⟩
  · have := C.isIso_whiskerRightIdentitySplit h h'
    have := C.op.isIso_splitWhiskerRight C.middleSplitting (Y := identityFunctor.obj h.tgt)
      (Y' := identityFunctor.obj h'.tgt) (H := h) (H' := h') rfl rfl
    exact IsIso.of_isIso_fac_left (h := C.whiskerRightIdentitySplit h h') ha
  · exact ((congrArg (· ≫ upperFunctor.map a) (C.op.upper_splitWhiskerRight C.middleSplitting
      (Y := identityFunctor.obj h.tgt) (Y' := identityFunctor.obj h'.tgt) (H := h) (H' := h')
        rfl rfl).symm).trans
      ((upperFunctor.map_comp _ _).symm.trans (congrArg upperFunctor.map ha))).trans
      ((C.op.upper_whiskerRightMap _ _ _ _ _).trans
        (C.op.compMap_congr (upperFunctor.map_id _) rfl _ _))
  · exact ((congrArg (· ≫ lowerFunctor.map a) (C.op.lower_splitWhiskerRight C.middleSplitting
      (Y := identityFunctor.obj h.tgt) (Y' := identityFunctor.obj h'.tgt) (H := h) (H' := h')
        rfl rfl).symm).trans
      ((lowerFunctor.map_comp _ _).symm.trans (congrArg lowerFunctor.map ha))).trans
      ((C.op.lower_whiskerRightMap _ _ _ _ _).trans
        (C.op.compMap_congr (lowerFunctor.map_id _) rfl _ _))

set_option maxHeartbeats 1600000 in
-- the Connes fusion makes the unification of instances slow
/-- **The map of the right identity pass at a tensor product of sectors is the tensor product of
the maps of the passes.** -/
theorem passRight_tensor_apply (hab : C.rightFirst.IsPreserving ∧ C.rightSecond.IsPreserving)
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {A B A' B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'} (H : DefectSector D E)
    (H' : DefectSector D' E')
    (a : SectorObj.tensor ⟨A, B, _, _, C.op.whiskerRight H (Defect.identity B)⟩
        ⟨A', B', _, _, C.op.whiskerRight H' (Defect.identity B')⟩ ⟶
      ⟨_, _, _, _, C.op.whiskerRight
        (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
        (Defect.identity (B.tensor B'))⟩)
    (ha : C.op.splitWhiskerRight C.middleSplitting (Y := identityFunctor.obj B)
        (Y' := identityFunctor.obj B') (H := ⟨A, B, D, E, H⟩) (H' := ⟨A', B', D', E', H'⟩) rfl rfl ≫
        a = C.whiskerRightIdentitySplit ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (haE : lowerFunctor.map a = upperFunctor.map (C.rightUnitComparison ⟨A, B, E⟩ ⟨A', B', E'⟩))
    {F : (C.op.tensorVertObj (C.op.whiskerRight H (Defect.identity B)) (C.op.rightUnit E)
          (C.op.whiskerRight H' (Defect.identity B')) (C.op.rightUnit E')).sector.sector.space →L[ℂ]
        (C.op.vertical (C.op.whiskerRight
            (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
            (Defect.identity (B.tensor B')))
          (C.op.rightUnit (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)).sector.space}
    (hFv : C.op.IsVerticalValue a (C.rightUnitComparison ⟨A, B, E⟩ ⟨A', B', E'⟩) F)
    {G : (C.op.tensorVertObj (C.op.rightUnit D) H (C.op.rightUnit D') H').sector.sector.space →L[ℂ]
        (C.op.vertical (C.op.rightUnit (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect)
          (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector).sector.space}
    (hGv : C.op.IsVerticalValue (C.rightUnitComparison ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (SectorHom.id (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)) G)
    {S : (C.op.tensorVertObj (C.op.whiskerRight H (Defect.identity B)) (C.op.rightUnit E)
          (C.op.whiskerRight H' (Defect.identity B')) (C.op.rightUnit E')).sector.sector.space →L[ℂ]
        (SectorObj.tensor
          ⟨A, B, _, E, C.op.vertical (C.op.whiskerRight H (Defect.identity B)) (C.op.rightUnit E)⟩
          ⟨A', B', _, E', C.op.vertical (C.op.whiskerRight H' (Defect.identity B'))
            (C.op.rightUnit E')⟩).sector.sector.space}
    (hS : C.op.IsVerticalSplit (C.op.whiskerRight H (Defect.identity B)) (C.op.rightUnit E)
      (C.op.whiskerRight H' (Defect.identity B')) (C.op.rightUnit E') S)
    {R : (C.op.tensorVertObj (C.op.rightUnit D) H (C.op.rightUnit D') H').sector.sector.space →L[ℂ]
        (SectorObj.tensor ⟨A, B, _, E, C.op.vertical (C.op.rightUnit D) H⟩
          ⟨A', B', _, E', C.op.vertical (C.op.rightUnit D') H'⟩).sector.sector.space}
    (hR : C.op.IsVerticalSplit (C.op.rightUnit D) H (C.op.rightUnit D') H' R)
    {T₂ : (C.op.vertical (C.op.whiskerRight
            (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
            (Defect.identity (B.tensor B')))
          (C.op.rightUnit (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)).sector.space →L[ℂ]
        (SectorObj.tensor
          ⟨A, B, _, E, C.op.vertical (C.op.whiskerRight H (Defect.identity B)) (C.op.rightUnit E)⟩
          ⟨A', B', _, E', C.op.vertical (C.op.whiskerRight H' (Defect.identity B'))
            (C.op.rightUnit E')⟩).sector.sector.space}
    (hF : ∀ y, T₂ (F y) = S y)
    {T₁ : (C.op.vertical (C.op.rightUnit (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect)
          (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector).sector.space →L[ℂ]
        (SectorObj.tensor ⟨A, B, _, E, C.op.vertical (C.op.rightUnit D) H⟩
          ⟨A', B', _, E', C.op.vertical (C.op.rightUnit D') H'⟩).sector.sector.space}
    (hG : ∀ y, T₁ (G y) = R y)
    (z : (C.op.vertical (C.op.whiskerRight
            (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
            (Defect.identity (B.tensor B')))
          (C.op.rightUnit (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)).sector.space) :
    T₁ (SectorHom.toCLM
        (C.rightPassIso (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector).hom z) =
      (SectorObj.tensorMap (C.rightPassIso H).hom (C.rightPassIso H').hom).toCLM (T₂ z) := by
  let h : SectorObj := ⟨A, B, D, E, H⟩
  let h' : SectorObj := ⟨A', B', D', E', H'⟩
  let T := SectorObj.tensor h h'
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y : DefectObj := ⟨A, B, E⟩
  let Y' : DefectObj := ⟨A', B', E'⟩
  let L : SectorObj := ⟨A, B, _, _, C.op.whiskerRight H (Defect.identity B)⟩
  let L' : SectorObj := ⟨A', B', _, _, C.op.whiskerRight H' (Defect.identity B')⟩
  let cD := C.rightUnitComparison X X'
  let cE := C.rightUnitComparison Y Y'
  obtain ⟨ia, -, hla⟩ := C.whiskerRightComparison_spec h h' a ha
  have ic : ∀ P Q, IsIso (C.rightUnitComparison P Q) := fun P Q => by
    let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
    exact (Operations.Twisting.isTwistHom_comparison
      (C.op.rightUnit_isTensorCompatible C.isRightTwist) P Q).isIso
  obtain ⟨U, hU, hgap⟩ := C.exists_identityVacuumSplitRight B B'
  obtain ⟨Va, hVa⟩ := C.exists_whiskerRightIdentityTensor h h'
  let Um := Va.trans (SectorObj.space L L')
  have hUma : ∀ y, Um (a.toCLM y) = SectorObj.space L L' y := fun y => by
    have := C.op.isIso_splitWhiskerRight C.middleSplitting (Y := identityFunctor.obj B)
      (Y' := identityFunctor.obj B') (H := h) (H' := h') rfl rfl
    obtain ⟨y, rfl⟩ := SectorObj.surjective_toCLM (C.op.splitWhiskerRight C.middleSplitting
      (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B') (H := h) (H' := h') rfl rfl) y
    exact (congrArg (fun f : SectorHom _ _ => Um (f.toCLM y)) ha).trans
      (congrArg (SectorObj.space L L') (hVa y))
  have hm := C.whiskerRightIdentity_interchange H H' hU
    (m := Va.toLinearIsometry.toContinuousLinearMap) hVa
  have ila : IsIso (lowerFunctor.map a) := @Functor.map_isIso _ _ _ _ _ _ lowerFunctor a ia
  obtain ⟨Wc, W₂, hW₂, hWc, hp⟩ := C.exists_presentation_splitRight hC E E' hU
    (comp_eqToHom_of_id rfl (src_identityComparison B B'))
    (@inv _ _ _ _ (lowerFunctor.map a) ila) ((@IsIso.comp_inv_eq _ _ _ _ _ _ ila _ _).2 hla.symm)
  let w₂ := W₂.trans (C.op.tensorStandardIso ⟨A, B, C.op.comp E (Defect.identity B)⟩
    ⟨A', B', C.op.comp E' (Defect.identity B')⟩)
  have hw₂ : ∀ W, IsCanonicalUnitary (C.op.standard (DefectObj.tensor (lowerFunctor.obj L)
      (lowerFunctor.obj L')).defect) (C.op.standard (C.op.comp T.lower
        (Defect.identity (B.tensor B')))) ((lowerFunctor.map a).iso.hom standard) W →
      ∀ v, w₂ (W v) = C.op.tensorStandardIso (lowerFunctor.obj L) (lowerFunctor.obj L') v :=
    fun W hW v => by
      have h₀ := (hW.trans hW₂).eq_refl (NormalStarAlgHom.ext fun y =>
        (congrArg (fun q : DefectHom _ _ => q.iso.hom standard y)
          (@IsIso.hom_inv_id _ _ _ _ (lowerFunctor.map a) ila) :))
      exact congrArg (C.op.tensorStandardIso _ _) (congrArg (fun f => f v) h₀)
  obtain ⟨Ua, hUac, hua⟩ := C.exists_rightUnitTensor hab X X'
  obtain ⟨Ub, hUbc, hub⟩ := C.exists_rightUnitTensor hab Y Y'
  obtain ⟨-, -, v, P, hv, hP, he⟩ := C.rightPassIso_spec H
  obtain ⟨-, -, v', P', hv', hP', he'⟩ := C.rightPassIso_spec H'
  obtain ⟨-, -, v'', P'', hv'', hP'', he''⟩ := C.rightPassIso_spec T.sector
  have hub' := IsRightExpandedTwist.tensor hgap hv hv' hv''
    (V := C.op.vacuumTensorSpace Y Y') (w₁ := C.op.tensorStandardIso Y Y')
    (fun η => Operations.vacuumTensorSpace_apply Y Y' η) (w₂ := w₂) hWc hp
    (exists_boundedVector_vacuumTensor C.middleSplitting Y Y') (Ub := Ub) hub
  obtain ⟨-, -, -, hD₁⟩ := C.isRightPassTwist D
  obtain ⟨-, -, -, hD₂⟩ := C.isRightPassTwist D'
  obtain ⟨-, -, -, hD₃⟩ := C.isRightPassTwist T.upper
  have hw₁ : ∀ W, IsCanonicalUnitary (C.op.standard (DefectObj.tensor X X').defect)
      (C.op.standard T.upper) ((lowerFunctor.map cD).iso.hom standard) W →
      ∀ v, C.op.tensorStandardIso X X' (W v) = C.op.tensorStandardIso X X' v := fun W hW v => by
    have h₀ := hW.eq_refl (NormalStarAlgHom.ext fun y =>
      (congrArg (fun q : DefectHom _ _ => q.iso.hom standard y)
        (C.rightUnitComparison_boundary X X').2 :))
    exact congrArg (C.op.tensorStandardIso X X') (congrArg (fun f => f v) h₀)
  have hT₁ := splitVert_moved C.op (H := C.op.rightUnit D) (H' := C.op.rightUnit D') (K := H)
    (K' := H') (H'' := C.op.rightUnit T.upper) (K'' := T.sector) cD hUac hw₁ (ic X X')
    (SectorHom.id T)
    (C.rightUnitComparison_boundary X X').2 (U₂ := SectorObj.space h h') (fun _ => rfl)
    hGv hR hG
  have hT₂ := splitVert_moved C.op (H := C.op.whiskerRight H (Defect.identity B))
    (H' := C.op.whiskerRight H' (Defect.identity B')) (K := C.op.rightUnit E)
    (K' := C.op.rightUnit E') (H'' := C.op.whiskerRight T.sector (Defect.identity (B.tensor B')))
    (K'' := C.op.rightUnit T.lower) a hUma hw₂ ia cE haE hUbc hFv hS hF
  have key := IsRightPass.tensor hgap hP hP' hP'' hD₁ hD₂ hD₃
    (V := SectorObj.space h h')
    (exists_boundedVector_firstTensor C.middleSplitting h h') hm
    (w₁ := C.op.tensorStandardIso X X') (Ua := Ua) hua (w₂ := w₂) (Ub := Ub) hub'
    (Um := Um) (fun _ => rfl)
    (exists_boundedVector_moved C.op (H := C.op.whiskerRight H (Defect.identity B))
      (H' := C.op.whiskerRight H' (Defect.identity B'))
      (H'' := C.op.whiskerRight T.sector (Defect.identity (B.tensor B'))) a hUma hw₂)
    hT₁ hT₂ z
  refine (congrArg T₁ (he'' z)).trans ((SectorObj.space _ _).injective (key.trans ?_))
  exact (space_tensorMap (C.rightPassIso H).hom (C.rightPassIso H').hom he he' _).symm

end Choices

end FieldTheoryResults.ConformalNets

end
