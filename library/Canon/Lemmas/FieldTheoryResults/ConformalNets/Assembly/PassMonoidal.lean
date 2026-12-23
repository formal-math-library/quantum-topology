/-
The left identity pass and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityPasses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassTwistTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassUnitaries
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplit

/-!
# The left identity pass is monoidal

The pass at a tensor product of sectors, read through the comparisons of vertical composites, of
whiskers, of identity defects and of identity sectors with tensor products, is on vectors the
tensor product of the passes. The presentations are supposed positive for real gap units, and the
diffeomorphisms of the conversion of the collapse orientation preserving.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.passLeft_tensor_apply`: the pass of a tensor product.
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

namespace Choices

variable (C : Choices)

/-- The comparison of left identity sectors with tensor products. -/
abbrev leftUnitComparison (X Y : DefectObj) :
    SectorObj.tensor (C.op.leftUnitObj X) (C.op.leftUnitObj Y) ⟶
      C.op.leftUnitObj (DefectObj.tensor X Y) :=
  letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist) X Y

/-- Its defects. -/
theorem leftUnitComparison_boundary (X Y : DefectObj) :
    (C.op.splitTensor (X := identityFunctor.obj X.src) (Y := X)
          (X' := identityFunctor.obj Y.src) (Y' := Y) rfl rfl ≫
        upperFunctor.map (C.leftUnitComparison X Y) =
      C.op.compMap (X := DefectObj.tensor (identityFunctor.obj X.src) (identityFunctor.obj Y.src))
        (X' := identityFunctor.obj (X.src.tensor Y.src)) (Y := DefectObj.tensor X Y)
        (Y' := DefectObj.tensor X Y) rfl rfl (identityComparison X.src Y.src) (𝟙 _)
        (comp_eqToHom_of_id (tgt_identityComparison X.src Y.src) rfl)) ∧
    lowerFunctor.map (C.leftUnitComparison X Y) = 𝟙 (DefectObj.tensor X Y) := by
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  have h := Operations.Twisting.isTwistHom_comparison
    (C.op.leftUnit_isTensorCompatible C.isLeftTwist) X Y
  exact ⟨(congrArg (_ ≫ ·) h.1).trans (C.op.isLeftPairComparison_μ X Y), h.2.1⟩

/-- It is an isomorphism. -/
theorem isIso_leftUnitComparison (X Y : DefectObj) : IsIso (C.leftUnitComparison X Y) := by
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  exact (Operations.Twisting.isTwistHom_comparison
    (C.op.leftUnit_isTensorCompatible C.isLeftTwist) X Y).isIso

/-- The tensor product of two pass twists reads through a unitary as the twist of the tensor
product. -/
theorem exists_leftUnitTensor (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving)
    (X Y : DefectObj) :
    ∃ U : (C.op.leftUnit (DefectObj.tensor X Y).defect).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (C.op.leftUnit X.defect).sector.space (C.op.leftUnit Y.defect).sector.space,
      (∀ x, U ((C.leftUnitComparison X Y).toCLM x) =
        SectorObj.space (C.op.leftUnitObj X) (C.op.leftUnitObj Y) x) ∧
      ∀ v, U (C.leftPassTwist (DefectObj.tensor X Y).defect v) = map
        ((C.leftPassTwist X.defect).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.leftUnit X.defect).sector.space)
        ((C.leftPassTwist Y.defect).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.leftUnit Y.defect).sector.space)
        (C.op.tensorStandardIso X Y v) := by
  let t := Operations.tensorTwist (H := C.op.leftUnitObj X) (K := C.op.leftUnitObj Y)
    (C.leftPassTwist X.defect) (C.leftPassTwist Y.defect)
  let p := C.leftPassTwist (DefectObj.tensor X Y).defect
  refine ⟨p.symm.trans (t.trans (SectorObj.space (C.op.leftUnitObj X) (C.op.leftUnitObj Y))),
    fun x => ?_, fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := t.surjective x
    exact (congrArg (fun z => SectorObj.space (C.op.leftUnitObj X) (C.op.leftUnitObj Y)
      (t (p.symm z))) (C.leftPassTwist_tensor hab X Y v)).trans
      (congrArg (fun z => SectorObj.space (C.op.leftUnitObj X) (C.op.leftUnitObj Y) (t z))
        (p.symm_apply_apply v))
  · exact (congrArg (fun z => SectorObj.space (C.op.leftUnitObj X) (C.op.leftUnitObj Y) (t z))
      (p.symm_apply_apply v)).trans (Operations.space_tensorTwist _ _ v)

/-- An operator that undoes the comparison of left whiskers with an identity and then splits. -/
theorem whiskerComparison_spec (h h' : SectorObj)
    (a : SectorObj.tensor (C.op.whiskerLeftObj (identityFunctor.obj h.src) h rfl)
        (C.op.whiskerLeftObj (identityFunctor.obj h'.src) h' rfl) ⟶
      C.op.whiskerLeftObj (identityFunctor.obj (h.src.tensor h'.src)) (SectorObj.tensor h h') rfl)
    (ha : C.op.splitWhiskerLeft C.middleSplitting (Y := identityFunctor.obj h.src)
        (Y' := identityFunctor.obj h'.src) (H := h) (H' := h') rfl rfl ≫ a =
      C.whiskerIdentitySplit h h') :
    IsIso a ∧
      C.op.splitTensor (X := identityFunctor.obj h.src) (Y := upperFunctor.obj h)
          (X' := identityFunctor.obj h'.src) (Y' := upperFunctor.obj h') rfl rfl ≫
          upperFunctor.map a =
        C.op.compMap
          (X := DefectObj.tensor (identityFunctor.obj h.src) (identityFunctor.obj h'.src))
          (X' := identityFunctor.obj (h.src.tensor h'.src))
          (Y := DefectObj.tensor (upperFunctor.obj h) (upperFunctor.obj h'))
          (Y' := DefectObj.tensor (upperFunctor.obj h) (upperFunctor.obj h')) rfl rfl
          (identityComparison h.src h'.src) (𝟙 _)
          (comp_eqToHom_of_id (tgt_identityComparison h.src h'.src) rfl) ∧
      C.op.splitTensor (X := identityFunctor.obj h.src) (Y := lowerFunctor.obj h)
          (X' := identityFunctor.obj h'.src) (Y' := lowerFunctor.obj h') rfl rfl ≫
          lowerFunctor.map a =
        C.op.compMap
          (X := DefectObj.tensor (identityFunctor.obj h.src) (identityFunctor.obj h'.src))
          (X' := identityFunctor.obj (h.src.tensor h'.src))
          (Y := DefectObj.tensor (lowerFunctor.obj h) (lowerFunctor.obj h'))
          (Y' := DefectObj.tensor (lowerFunctor.obj h) (lowerFunctor.obj h')) rfl rfl
          (identityComparison h.src h'.src) (𝟙 _)
          (comp_eqToHom_of_id (tgt_identityComparison h.src h'.src) rfl) := by
  refine ⟨?_, ?_, ?_⟩
  · have := C.isIso_whiskerIdentitySplit h h'
    have := C.op.isIso_splitWhiskerLeft C.middleSplitting (Y := identityFunctor.obj h.src)
      (Y' := identityFunctor.obj h'.src) (H := h) (H' := h') rfl rfl
    exact IsIso.of_isIso_fac_left (h := C.whiskerIdentitySplit h h') ha
  · exact ((congrArg (· ≫ upperFunctor.map a) (C.op.upper_splitWhiskerLeft C.middleSplitting
      (Y := identityFunctor.obj h.src) (Y' := identityFunctor.obj h'.src) (H := h) (H' := h')
        rfl rfl).symm).trans
      ((upperFunctor.map_comp _ _).symm.trans (congrArg upperFunctor.map ha))).trans
      ((C.op.upper_whiskerLeftMap _ _ _ _ _).trans
        (C.op.compMap_congr rfl (upperFunctor.map_id _) _ _))
  · exact ((congrArg (· ≫ lowerFunctor.map a) (C.op.lower_splitWhiskerLeft C.middleSplitting
      (Y := identityFunctor.obj h.src) (Y' := identityFunctor.obj h'.src) (H := h) (H' := h')
        rfl rfl).symm).trans
      ((lowerFunctor.map_comp _ _).symm.trans (congrArg lowerFunctor.map ha))).trans
      ((C.op.lower_whiskerLeftMap _ _ _ _ _).trans
        (C.op.compMap_congr rfl (lowerFunctor.map_id _) _ _))

/-- A morphism between tensor products applied after the inverse identification. -/
theorem space_tensorMap {H K H' K' : SectorObj} (f : H ⟶ H') (g : K ⟶ K')
    {p : H.sector.sector.space →L[ℂ] H'.sector.sector.space} (hp : ∀ x, f.toCLM x = p x)
    {q : K.sector.sector.space →L[ℂ] K'.sector.sector.space} (hq : ∀ y, g.toCLM y = q y)
    (z : (SectorObj.tensor H K).sector.sector.space) :
    SectorObj.space H' K' ((SectorObj.tensorMap f g).toCLM z) =
      map p q (SectorObj.space H K z) := by
  refine DFunLike.congr_fun (SectorObj.operator_ext (SectorObj.space H K)
    (S := (SectorObj.space H' K').toLinearIsometry.toContinuousLinearMap ∘L
      (SectorObj.tensorMap f g).toCLM)
    (T := map p q ∘L (SectorObj.space H K).toLinearIsometry.toContinuousLinearMap)
    fun x y => ?_) z
  refine (congrArg (SectorObj.space H' K') (SectorObj.tensorMap_apply f g x y)).trans
    (((SectorObj.space H' K').apply_symm_apply _).trans ?_)
  exact ((congrArg (map p q) ((SectorObj.space H K).apply_symm_apply _)).trans
    ((map_tensorVector _ _ _ _).trans (congrArg₂ tensorVector (hp x).symm (hq y).symm))).symm

set_option maxHeartbeats 1600000 in
-- the Connes fusion makes the unification of instances slow
/-- **The map of the left identity pass at a tensor product of sectors is the tensor product of the
maps of the passes.** -/
theorem passLeft_tensor_apply (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving)
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {A B A' B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'} (H : DefectSector D E)
    (H' : DefectSector D' E')
    (a : SectorObj.tensor ⟨A, B, _, _, C.op.whiskerLeft (Defect.identity A) H⟩
        ⟨A', B', _, _, C.op.whiskerLeft (Defect.identity A') H'⟩ ⟶
      ⟨_, _, _, _, C.op.whiskerLeft (Defect.identity (A.tensor A'))
        (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector⟩)
    (ha : C.op.splitWhiskerLeft C.middleSplitting (Y := identityFunctor.obj A)
        (Y' := identityFunctor.obj A') (H := ⟨A, B, D, E, H⟩) (H' := ⟨A', B', D', E', H'⟩) rfl rfl ≫
        a = C.whiskerIdentitySplit ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (haE : lowerFunctor.map a = upperFunctor.map (C.leftUnitComparison ⟨A, B, E⟩ ⟨A', B', E'⟩))
    {F : (C.op.tensorVertObj (C.op.whiskerLeft (Defect.identity A) H) (C.op.leftUnit E)
          (C.op.whiskerLeft (Defect.identity A') H') (C.op.leftUnit E')).sector.sector.space →L[ℂ]
        (C.op.vertical (C.op.whiskerLeft (Defect.identity (A.tensor A'))
            (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector)
          (C.op.leftUnit (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)).sector.space}
    (hFv : C.op.IsVerticalValue a (C.leftUnitComparison ⟨A, B, E⟩ ⟨A', B', E'⟩) F)
    {G : (C.op.tensorVertObj (C.op.leftUnit D) H (C.op.leftUnit D') H').sector.sector.space →L[ℂ]
        (C.op.vertical (C.op.leftUnit (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect)
          (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector).sector.space}
    (hGv : C.op.IsVerticalValue (C.leftUnitComparison ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (SectorHom.id (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)) G)
    {S : (C.op.tensorVertObj (C.op.whiskerLeft (Defect.identity A) H) (C.op.leftUnit E)
          (C.op.whiskerLeft (Defect.identity A') H') (C.op.leftUnit E')).sector.sector.space →L[ℂ]
        (SectorObj.tensor
          ⟨A, B, _, E, C.op.vertical (C.op.whiskerLeft (Defect.identity A) H) (C.op.leftUnit E)⟩
          ⟨A', B', _, E', C.op.vertical (C.op.whiskerLeft (Defect.identity A') H')
            (C.op.leftUnit E')⟩).sector.sector.space}
    (hS : C.op.IsVerticalSplit (C.op.whiskerLeft (Defect.identity A) H) (C.op.leftUnit E)
      (C.op.whiskerLeft (Defect.identity A') H') (C.op.leftUnit E') S)
    {R : (C.op.tensorVertObj (C.op.leftUnit D) H (C.op.leftUnit D') H').sector.sector.space →L[ℂ]
        (SectorObj.tensor ⟨A, B, _, E, C.op.vertical (C.op.leftUnit D) H⟩
          ⟨A', B', _, E', C.op.vertical (C.op.leftUnit D') H'⟩).sector.sector.space}
    (hR : C.op.IsVerticalSplit (C.op.leftUnit D) H (C.op.leftUnit D') H' R)
    {T₂ : (C.op.vertical (C.op.whiskerLeft (Defect.identity (A.tensor A'))
            (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector)
          (C.op.leftUnit (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)).sector.space →L[ℂ]
        (SectorObj.tensor
          ⟨A, B, _, E, C.op.vertical (C.op.whiskerLeft (Defect.identity A) H) (C.op.leftUnit E)⟩
          ⟨A', B', _, E', C.op.vertical (C.op.whiskerLeft (Defect.identity A') H')
            (C.op.leftUnit E')⟩).sector.sector.space}
    (hF : ∀ y, T₂ (F y) = S y)
    {T₁ : (C.op.vertical (C.op.leftUnit (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect)
          (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector).sector.space →L[ℂ]
        (SectorObj.tensor ⟨A, B, _, E, C.op.vertical (C.op.leftUnit D) H⟩
          ⟨A', B', _, E', C.op.vertical (C.op.leftUnit D') H'⟩).sector.sector.space}
    (hG : ∀ y, T₁ (G y) = R y)
    (z : (C.op.vertical (C.op.whiskerLeft (Defect.identity (A.tensor A'))
            (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector)
          (C.op.leftUnit (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)).sector.space) :
    T₁ (SectorHom.toCLM
        (C.leftPassIso (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector).hom z) =
      (SectorObj.tensorMap (C.leftPassIso H).hom (C.leftPassIso H').hom).toCLM (T₂ z) := by
  let h : SectorObj := ⟨A, B, D, E, H⟩
  let h' : SectorObj := ⟨A', B', D', E', H'⟩
  let T := SectorObj.tensor h h'
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y : DefectObj := ⟨A, B, E⟩
  let Y' : DefectObj := ⟨A', B', E'⟩
  let L : SectorObj := ⟨A, B, _, _, C.op.whiskerLeft (Defect.identity A) H⟩
  let L' : SectorObj := ⟨A', B', _, _, C.op.whiskerLeft (Defect.identity A') H'⟩
  let cD := C.leftUnitComparison X X'
  let cE := C.leftUnitComparison Y Y'
  obtain ⟨ia, -, hla⟩ := C.whiskerComparison_spec h h' a ha
  have ic : ∀ P Q, IsIso (C.leftUnitComparison P Q) := C.isIso_leftUnitComparison
  obtain ⟨U, hU, hgap⟩ := C.exists_identityVacuumSplit A A'
  obtain ⟨Va, hVa⟩ := C.exists_whiskerIdentityTensor h h'
  let Um := Va.trans (SectorObj.space L L')
  have hUma : ∀ y, Um (a.toCLM y) = SectorObj.space L L' y := fun y => by
    have := C.op.isIso_splitWhiskerLeft C.middleSplitting (Y := identityFunctor.obj A)
      (Y' := identityFunctor.obj A') (H := h) (H' := h') rfl rfl
    obtain ⟨y, rfl⟩ := SectorObj.surjective_toCLM (C.op.splitWhiskerLeft C.middleSplitting
      (Y := identityFunctor.obj A) (Y' := identityFunctor.obj A') (H := h) (H' := h') rfl rfl) y
    exact (congrArg (fun f : SectorHom _ _ => Um (f.toCLM y)) ha).trans
      (congrArg (SectorObj.space L L') (hVa y))
  have hm := C.whiskerIdentity_interchange H H' hU
    (m := Va.toLinearIsometry.toContinuousLinearMap) hVa
  have ila : IsIso (lowerFunctor.map a) := @Functor.map_isIso _ _ _ _ _ _ lowerFunctor a ia
  obtain ⟨Wc, W₂, hW₂, hWc, hp⟩ := C.exists_presentation_split hC E E' hU
    (comp_eqToHom_of_id (tgt_identityComparison A A') rfl)
    (@inv _ _ _ _ (lowerFunctor.map a) ila) ((@IsIso.comp_inv_eq _ _ _ _ _ _ ila _ _).2 hla.symm)
  let w₂ := W₂.trans (C.op.tensorStandardIso ⟨A, B, C.op.comp (Defect.identity A) E⟩
    ⟨A', B', C.op.comp (Defect.identity A') E'⟩)
  have hw₂ : ∀ W, IsCanonicalUnitary (C.op.standard (DefectObj.tensor (lowerFunctor.obj L)
      (lowerFunctor.obj L')).defect) (C.op.standard (C.op.comp (Defect.identity (A.tensor A'))
        T.lower)) ((lowerFunctor.map a).iso.hom standard) W →
      ∀ v, w₂ (W v) = C.op.tensorStandardIso (lowerFunctor.obj L) (lowerFunctor.obj L') v :=
    fun W hW v => by
      have h₀ := (hW.trans hW₂).eq_refl (NormalStarAlgHom.ext fun y =>
        (congrArg (fun q : DefectHom _ _ => q.iso.hom standard y)
          (@IsIso.hom_inv_id _ _ _ _ (lowerFunctor.map a) ila) :))
      exact congrArg (C.op.tensorStandardIso _ _) (congrArg (fun f => f v) h₀)
  obtain ⟨Ua, hUac, hua⟩ := C.exists_leftUnitTensor hab X X'
  obtain ⟨Ub, hUbc, hub⟩ := C.exists_leftUnitTensor hab Y Y'
  obtain ⟨-, -, v, P, hv, hP, he⟩ := C.leftPassIso_spec H
  obtain ⟨-, -, v', P', hv', hP', he'⟩ := C.leftPassIso_spec H'
  obtain ⟨-, -, v'', P'', hv'', hP'', he''⟩ := C.leftPassIso_spec T.sector
  have hub' := IsExpandedTwist.tensor (C.isGapUnit A).1 (C.isGapUnit A').1
    (C.isGapUnit (A.tensor A')).1 hgap hv hv' hv''
    (V := C.op.vacuumTensorSpace Y Y') (w₁ := C.op.tensorStandardIso Y Y')
    (fun η => Operations.vacuumTensorSpace_apply Y Y' η) (w₂ := w₂) hWc hp (Ub := Ub) hub
  obtain ⟨-, -, -, hD₁⟩ := C.isLeftPassTwist D
  obtain ⟨-, -, -, hD₂⟩ := C.isLeftPassTwist D'
  obtain ⟨-, -, -, hD₃⟩ := C.isLeftPassTwist T.upper
  have hw₁ : ∀ W, IsCanonicalUnitary (C.op.standard (DefectObj.tensor X X').defect)
      (C.op.standard T.upper) ((lowerFunctor.map cD).iso.hom standard) W →
      ∀ v, C.op.tensorStandardIso X X' (W v) = C.op.tensorStandardIso X X' v := fun W hW v => by
    have h₀ := hW.eq_refl (NormalStarAlgHom.ext fun y =>
      (congrArg (fun q : DefectHom _ _ => q.iso.hom standard y)
        (C.leftUnitComparison_boundary X X').2 :))
    exact congrArg (C.op.tensorStandardIso X X') (congrArg (fun f => f v) h₀)
  have hT₁ := splitVert_moved C.op (H := C.op.leftUnit D) (H' := C.op.leftUnit D') (K := H)
    (K' := H') (H'' := C.op.leftUnit T.upper) (K'' := T.sector) cD hUac hw₁ (ic X X')
    (SectorHom.id T)
    (C.leftUnitComparison_boundary X X').2 (U₂ := SectorObj.space h h') (fun _ => rfl)
    hGv hR hG
  have hT₂ := splitVert_moved C.op (H := C.op.whiskerLeft (Defect.identity A) H)
    (H' := C.op.whiskerLeft (Defect.identity A') H') (K := C.op.leftUnit E)
    (K' := C.op.leftUnit E') (H'' := C.op.whiskerLeft (Defect.identity (A.tensor A')) T.sector)
    (K'' := C.op.leftUnit T.lower) a hUma hw₂ ia cE haE hUbc hFv hS hF
  have key := IsLeftPass.tensor (C.isGapUnit A).1 (C.isGapUnit A').1
    (C.isGapUnit (A.tensor A')).1 hgap hP hP' hP'' hD₁ hD₂ hD₃ hm
    (w₁ := C.op.tensorStandardIso X X') (Ua := Ua) hua (w₂ := w₂) (Ub := Ub) hub'
    (Um := Um) (fun _ => rfl)
    (exists_boundedVector_moved C.op (H := C.op.whiskerLeft (Defect.identity A) H)
      (H' := C.op.whiskerLeft (Defect.identity A') H')
      (H'' := C.op.whiskerLeft (Defect.identity (A.tensor A')) T.sector) a hUma hw₂)
    hT₁ hT₂ z
  refine (congrArg T₁ (he'' z)).trans ((SectorObj.space _ _).injective (key.trans ?_))
  exact (space_tensorMap (C.leftPassIso H).hom (C.leftPassIso H').hom he he' _).symm

end Choices

end FieldTheoryResults.ConformalNets

end
