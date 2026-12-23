/-
The collapses of the identity sectors of tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Split
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalIdentity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentitySectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingBraided

/-!
# Collapses and tensor products

The composite of the identity of a tensor product of nets with a tensor product of defects is
compared with the tensor product of the two composites by splitting and the comparison of identity
defects. Through this comparison the collapse of a tensor product is the tensor product of the
collapses, on both sides: collapses are given on generators by maps of the defects, and these
split over the factors. So both families of identity sectors are compatible with tensor products,
and both identity 2-cells and their inverses are braided monoidal functors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.leftTwisting_collapse_tensor`,
  `FieldTheoryResults.ConformalNets.Operations.rightTwisting_collapse_tensor`: collapses of tensor products.
* `FieldTheoryResults.ConformalNets.Operations.leftTwisting_isTensorCompatible`,
  `FieldTheoryResults.ConformalNets.Operations.rightTwisting_isTensorCompatible`: compatibility.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory instHomCoe ConformalNet.instElementsCoe
  ConformalNet.instElementsRepCoe

open DefectObj (tensor tensorProduct)

/-- Two identities commute with the identity of equal objects. -/
theorem comp_eqToHom_of_id {a : FiniteNet} {φ ψ : a ⟶ a} (hφ : φ = 𝟙 a) (hψ : ψ = 𝟙 a) :
    φ ≫ eqToHom rfl = eqToHom rfl ≫ ψ := by
  rw [hφ, hψ]
  simp

namespace Operations

variable (O : Operations) {c : ℝ → ℝ} {hc : IsGapCollapse c}

/-- `μ` is the comparison of composites with identities on the left and tensor products: after
splitting it is the comparison of identity defects beside the identity. -/
def IsLeftPairComparison {X Y : DefectObj}
    (μ : tensor (O.leftPairFunctor.obj X) (O.leftPairFunctor.obj Y) ⟶
      O.leftPairFunctor.obj (tensor X Y)) : Prop :=
  O.splitTensor (X := identityFunctor.obj X.src) (X' := identityFunctor.obj Y.src) (Y := X)
      (Y' := Y) rfl rfl ≫ μ =
    O.compMap (X := tensor (identityFunctor.obj X.src) (identityFunctor.obj Y.src))
      (X' := identityFunctor.obj (X.src.tensor Y.src)) (Y := tensor X Y) (Y' := tensor X Y)
      rfl rfl (identityComparison X.src Y.src) (𝟙 (tensor X Y))
      (comp_eqToHom_of_id (tgt_identityComparison X.src Y.src) rfl)

/-- `μ` is the comparison of composites with identities on the right and tensor products. -/
def IsRightPairComparison {X Y : DefectObj}
    (μ : tensor (O.rightPairFunctor.obj X) (O.rightPairFunctor.obj Y) ⟶
      O.rightPairFunctor.obj (tensor X Y)) : Prop :=
  O.splitTensor (X := X) (X' := Y) (Y := identityFunctor.obj X.tgt)
      (Y' := identityFunctor.obj Y.tgt) rfl rfl ≫ μ =
    O.compMap (X := tensor X Y) (X' := tensor X Y)
      (Y := tensor (identityFunctor.obj X.tgt) (identityFunctor.obj Y.tgt))
      (Y' := identityFunctor.obj (X.tgt.tensor Y.tgt))
      rfl rfl (𝟙 (tensor X Y)) (identityComparison X.tgt Y.tgt)
      (comp_eqToHom_of_id rfl (src_identityComparison X.tgt Y.tgt))

variable {u : ∀ {A B : FiniteNet} (D : Defect A B),
    (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {v : ∀ {A B : FiniteNet} (D : Defect A B),
    (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}

/-- **The collapse of a tensor product is the tensor product of the collapses**, for left
identities. -/
theorem leftTwisting_collapse_tensor (hu : O.IsLeftTwist hc u) {X Y : DefectObj}
    {μ : tensor (O.leftPairFunctor.obj X) (O.leftPairFunctor.obj Y) ⟶
      O.leftPairFunctor.obj (tensor X Y)} (hμ : O.IsLeftPairComparison μ) :
    IsTensorMap ((tensorProduct (O.leftPairFunctor.obj X) (O.leftPairFunctor.obj Y)).iso BiInterval.standard)
      ((tensorProduct X Y).iso BiInterval.standard) ((O.leftTwisting hu).collapse X.defect)
      ((O.leftTwisting hu).collapse Y.defect)
      (((O.leftTwisting hu).collapse (tensor X Y).defect).comp (μ.iso.hom BiInterval.standard)) := by
  let a := identityFunctor.obj X.src
  let b := identityFunctor.obj Y.src
  let φ := O.compFusion (tensor a b) (tensor X Y) rfl
  let s := O.splitTensor (X := a) (X' := b) (Y := X) (Y' := Y) rfl rfl
  let α := (O.leftTwisting hu).collapse (tensor X Y).defect
  have h₁ : IsCollapseHom (O.fusion (Defect.identity X.src) X.defect) hc
      ((O.leftTwisting hu).collapse X.defect) := (hu X.defect).choose_spec.1
  have h₂ : IsCollapseHom (O.fusion (Defect.identity Y.src) Y.defect) hc
      ((O.leftTwisting hu).collapse Y.defect) := (hu Y.defect).choose_spec.1
  have h₃ : IsCollapseHom (O.fusion (Defect.identity (X.src.tensor Y.src)) (tensor X Y).defect)
      hc α := (hu (tensor X Y).defect).choose_spec.1
  have hs := O.isTensorMap_splitTensor (X := a) (X' := b) (Y := X) (Y' := Y) rfl rfl BiInterval.standard
  have hm : ∀ z, μ.iso.hom BiInterval.standard (s.iso.hom BiInterval.standard z) =
      (O.compMap (X := tensor a b) (X' := identityFunctor.obj (X.src.tensor Y.src))
        (Y := tensor X Y) (Y' := tensor X Y) rfl rfl (identityComparison X.src Y.src)
        (𝟙 (tensor X Y)) (comp_eqToHom_of_id (tgt_identityComparison X.src Y.src) rfl)).iso.hom BiInterval.standard z := fun z =>
    (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard z) hμ :)
  have hf := O.isFusedIso_compMap (X := tensor a b)
    (X' := identityFunctor.obj (X.src.tensor Y.src)) (Y := tensor X Y) (Y' := tensor X Y) rfl rfl
    (identityComparison X.src Y.src) (𝟙 (tensor X Y)) (comp_eqToHom_of_id (tgt_identityComparison X.src Y.src) rfl)
    BiInterval.standard
  obtain ⟨Ψ, hΨ⟩ := exists_isTensorMap_hom
    ((tensorProduct (O.leftPairFunctor.obj X) (O.leftPairFunctor.obj Y)).bijective
      BiInterval.standard) ((tensorProduct X Y).bijective BiInterval.standard)
    ((O.leftTwisting hu).collapse X.defect) ((O.leftTwisting hu).collapse Y.defect)
  have key : (α.comp (μ.iso.hom BiInterval.standard)).comp (s.iso.hom BiInterval.standard) =
      Ψ.comp (s.iso.hom BiInterval.standard) := by
    refine φ.hom_ext (fun z => ?_) (fun z => ?_)
    · refine congr_elements z (IsTensorMap.hom_eq
        ((tensorProduct a b).bijective BiInterval.standard.leftPart)
        ((tensorProduct X Y).bijective BiInterval.standard)
        (Φ := ((α.comp (μ.iso.hom BiInterval.standard)).comp (s.iso.hom BiInterval.standard)).comp (φ.left BiInterval.standard))
        ⟨fun w x hw => ?_, fun w y hw => ?_,
          (tensorProduct a b).bijective BiInterval.standard.leftPart,
          (tensorProduct X Y).bijective BiInterval.standard⟩ (hs.1.comp hΨ))
      · refine (congrArg ((tensorProduct X Y).iso BiInterval.standard) ((congrArg α ((hm _).trans
          (hf.1 w))).trans (h₃.2.1 _))).trans ?_
        exact ((tensorProduct X Y).white_left _ _ x
          ((isTensorMap_identityComparison X.src Y.src BiInterval.standard.leftPart).1 w x hw)).trans
          (congrArg (leftFactor _) (h₁.2.1 x).symm)
      · refine (congrArg ((tensorProduct X Y).iso BiInterval.standard) ((congrArg α ((hm _).trans
          (hf.1 w))).trans (h₃.2.1 _))).trans ?_
        exact ((tensorProduct X Y).white_right _ _ y
          ((isTensorMap_identityComparison X.src Y.src BiInterval.standard.leftPart).2 w y hw)).trans
          (congrArg (rightFactor _) (h₂.2.1 y).symm)
    · refine congr_elements z (IsTensorMap.hom_eq
        ((tensorProduct X Y).bijective BiInterval.standard.rightPart)
        ((tensorProduct X Y).bijective BiInterval.standard)
        (Φ := ((α.comp (μ.iso.hom BiInterval.standard)).comp (s.iso.hom BiInterval.standard)).comp (φ.right BiInterval.standard))
        ⟨fun w x hw => ?_, fun w y hw => ?_,
          (tensorProduct X Y).bijective BiInterval.standard.rightPart,
          (tensorProduct X Y).bijective BiInterval.standard⟩ (hs.2.comp hΨ))
      · refine (congrArg ((tensorProduct X Y).iso BiInterval.standard) ((congrArg α ((hm _).trans
          (hf.2 w))).trans (h₃.2.2 _))).trans ?_
        exact ((tensorProduct X Y).map_left _ _ x hw).trans
          (congrArg (leftFactor _) (h₁.2.2 x).symm)
      · refine (congrArg ((tensorProduct X Y).iso BiInterval.standard) ((congrArg α ((hm _).trans
          (hf.2 w))).trans (h₃.2.2 _))).trans ?_
        exact ((tensorProduct X Y).map_right _ _ y hw).trans
          (congrArg (rightFactor _) (h₂.2.2 y).symm)
  have e : α.comp (μ.iso.hom BiInterval.standard) = Ψ := NormalStarAlgHom.ext fun z => by
    obtain ⟨w, rfl⟩ := (s.iso.bijective BiInterval.standard).2 z
    exact (congr_elements w key :)
  rw [e]
  exact hΨ

/-- **The collapse of a tensor product is the tensor product of the collapses**, for right
identities. -/
theorem rightTwisting_collapse_tensor (hv : O.IsRightTwist hc v) {X Y : DefectObj}
    {μ : tensor (O.rightPairFunctor.obj X) (O.rightPairFunctor.obj Y) ⟶
      O.rightPairFunctor.obj (tensor X Y)} (hμ : O.IsRightPairComparison μ) :
    IsTensorMap
      ((tensorProduct (O.rightPairFunctor.obj X) (O.rightPairFunctor.obj Y)).iso BiInterval.standard)
      ((tensorProduct X Y).iso BiInterval.standard) ((O.rightTwisting hv).collapse X.defect)
      ((O.rightTwisting hv).collapse Y.defect)
      (((O.rightTwisting hv).collapse (tensor X Y).defect).comp (μ.iso.hom BiInterval.standard)) := by
  let a := identityFunctor.obj X.tgt
  let b := identityFunctor.obj Y.tgt
  let φ := O.compFusion (tensor X Y) (tensor a b) rfl
  let s := O.splitTensor (X := X) (X' := Y) (Y := a) (Y' := b) rfl rfl
  let α := (O.rightTwisting hv).collapse (tensor X Y).defect
  have h₁ : IsMirroredCollapseHom (O.fusion X.defect (Defect.identity X.tgt)) hc
      ((O.rightTwisting hv).collapse X.defect) := (hv X.defect).choose_spec.1
  have h₂ : IsMirroredCollapseHom (O.fusion Y.defect (Defect.identity Y.tgt)) hc
      ((O.rightTwisting hv).collapse Y.defect) := (hv Y.defect).choose_spec.1
  have h₃ : IsMirroredCollapseHom (O.fusion (tensor X Y).defect
      (Defect.identity (X.tgt.tensor Y.tgt))) hc α := (hv (tensor X Y).defect).choose_spec.1
  have hs := O.isTensorMap_splitTensor (X := X) (X' := Y) (Y := a) (Y' := b) rfl rfl BiInterval.standard
  have hm : ∀ z, μ.iso.hom BiInterval.standard (s.iso.hom BiInterval.standard z) =
      (O.compMap (X := tensor X Y) (X' := tensor X Y) (Y := tensor a b)
        (Y' := identityFunctor.obj (X.tgt.tensor Y.tgt)) rfl rfl (𝟙 (tensor X Y))
        (identityComparison X.tgt Y.tgt)
        (comp_eqToHom_of_id rfl (src_identityComparison X.tgt Y.tgt))).iso.hom BiInterval.standard z := fun z =>
    (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard z) hμ :)
  have hf := O.isFusedIso_compMap (X := tensor X Y) (X' := tensor X Y) (Y := tensor a b)
    (Y' := identityFunctor.obj (X.tgt.tensor Y.tgt)) rfl rfl (𝟙 (tensor X Y))
    (identityComparison X.tgt Y.tgt) (comp_eqToHom_of_id rfl (src_identityComparison X.tgt Y.tgt)) BiInterval.standard
  obtain ⟨Ψ, hΨ⟩ := exists_isTensorMap_hom
    ((tensorProduct (O.rightPairFunctor.obj X) (O.rightPairFunctor.obj Y)).bijective
      BiInterval.standard) ((tensorProduct X Y).bijective BiInterval.standard)
    ((O.rightTwisting hv).collapse X.defect) ((O.rightTwisting hv).collapse Y.defect)
  have key : (α.comp (μ.iso.hom BiInterval.standard)).comp (s.iso.hom BiInterval.standard) =
      Ψ.comp (s.iso.hom BiInterval.standard) := by
    refine φ.hom_ext (fun z => ?_) (fun z => ?_)
    · refine congr_elements z (IsTensorMap.hom_eq
        ((tensorProduct X Y).bijective BiInterval.standard.leftPart)
        ((tensorProduct X Y).bijective BiInterval.standard)
        (Φ := ((α.comp (μ.iso.hom BiInterval.standard)).comp (s.iso.hom BiInterval.standard)).comp (φ.left BiInterval.standard))
        ⟨fun w x hw => ?_, fun w y hw => ?_,
          (tensorProduct X Y).bijective BiInterval.standard.leftPart,
          (tensorProduct X Y).bijective BiInterval.standard⟩ (hs.1.comp hΨ))
      · refine (congrArg ((tensorProduct X Y).iso BiInterval.standard) ((congrArg α ((hm _).trans
          (hf.1 w))).trans (h₃.2.1 _))).trans ?_
        exact ((tensorProduct X Y).map_left _ _ x hw).trans
          (congrArg (leftFactor _) (h₁.2.1 x).symm)
      · refine (congrArg ((tensorProduct X Y).iso BiInterval.standard) ((congrArg α ((hm _).trans
          (hf.1 w))).trans (h₃.2.1 _))).trans ?_
        exact ((tensorProduct X Y).map_right _ _ y hw).trans
          (congrArg (rightFactor _) (h₂.2.1 y).symm)
    · refine congr_elements z (IsTensorMap.hom_eq
        ((tensorProduct a b).bijective BiInterval.standard.rightPart)
        ((tensorProduct X Y).bijective BiInterval.standard)
        (Φ := ((α.comp (μ.iso.hom BiInterval.standard)).comp (s.iso.hom BiInterval.standard)).comp (φ.right BiInterval.standard))
        ⟨fun w x hw => ?_, fun w y hw => ?_,
          (tensorProduct a b).bijective BiInterval.standard.rightPart,
          (tensorProduct X Y).bijective BiInterval.standard⟩ (hs.2.comp hΨ))
      · refine (congrArg ((tensorProduct X Y).iso BiInterval.standard) ((congrArg α ((hm _).trans
          (hf.2 w))).trans (h₃.2.2 _))).trans ?_
        exact ((tensorProduct X Y).black_left _ _ x
          ((isTensorMap_identityComparison X.tgt Y.tgt BiInterval.standard.rightPart).1 w x hw)).trans
          (congrArg (leftFactor _) (h₁.2.2 x).symm)
      · refine (congrArg ((tensorProduct X Y).iso BiInterval.standard) ((congrArg α ((hm _).trans
          (hf.2 w))).trans (h₃.2.2 _))).trans ?_
        exact ((tensorProduct X Y).black_right _ _ y
          ((isTensorMap_identityComparison X.tgt Y.tgt BiInterval.standard.rightPart).2 w y hw)).trans
          (congrArg (rightFactor _) (h₂.2.2 y).symm)
  have e : α.comp (μ.iso.hom BiInterval.standard) = Ψ := NormalStarAlgHom.ext fun z => by
    obtain ⟨w, rfl⟩ := (s.iso.bijective BiInterval.standard).2 z
    exact (congr_elements w key :)
  rw [e]
  exact hΨ

open Functor.LaxMonoidal (μ ε)

/-- **Left identity sectors are compatible with tensor products** when the comparisons of the
composites with identities are those of splitting and of identity defects. -/
theorem leftTwisting_isTensorCompatible (hu : O.IsLeftTwist hc u)
    [(O.leftTwisting hu).pairFunctor.Braided]
    (hμ : ∀ X Y, O.IsLeftPairComparison (μ (O.leftTwisting hu).pairFunctor X Y))
    (hs : DefectHom.src (ε (O.leftTwisting hu).pairFunctor) = NetIso.id _)
    (ht : DefectHom.tgt (ε (O.leftTwisting hu).pairFunctor) = NetIso.id _) :
    (O.leftTwisting hu).IsTensorCompatible where
  src_comparison X Y :=
    ((congrArg (fun t => NetIso.comp t _) (O.splitTensor_src (X := identityFunctor.obj X.src) (X' := identityFunctor.obj Y.src)
      (Y := X) (Y' := Y) rfl rfl)).symm.trans
      (congrArg DefectHom.src (hμ X Y))).trans (src_identityComparison X.src Y.src)
  tgt_comparison X Y :=
    (congrArg (fun t => NetIso.comp t _) (O.splitTensor_tgt (X := identityFunctor.obj X.src) (X' := identityFunctor.obj Y.src)
      (Y := X) (Y' := Y) rfl rfl)).symm.trans
      (congrArg DefectHom.tgt (hμ X Y))
  src_unit := hs
  tgt_unit := ht
  collapse_tensor X Y := O.leftTwisting_collapse_tensor hu (hμ X Y)

/-- **Right identity sectors are compatible with tensor products** when the comparisons of the
composites with identities are those of splitting and of identity defects. -/
theorem rightTwisting_isTensorCompatible (hv : O.IsRightTwist hc v)
    [(O.rightTwisting hv).pairFunctor.Braided]
    (hμ : ∀ X Y, O.IsRightPairComparison (μ (O.rightTwisting hv).pairFunctor X Y))
    (hs : DefectHom.src (ε (O.rightTwisting hv).pairFunctor) = NetIso.id _)
    (ht : DefectHom.tgt (ε (O.rightTwisting hv).pairFunctor) = NetIso.id _) :
    (O.rightTwisting hv).IsTensorCompatible where
  src_comparison X Y :=
    (congrArg (fun t => NetIso.comp t _) (O.splitTensor_src (X := X) (X' := Y) (Y := identityFunctor.obj X.tgt)
      (Y' := identityFunctor.obj Y.tgt) rfl rfl)).symm.trans
      (congrArg DefectHom.src (hμ X Y))
  tgt_comparison X Y :=
    ((congrArg (fun t => NetIso.comp t _) (O.splitTensor_tgt (X := X) (X' := Y) (Y := identityFunctor.obj X.tgt)
      (Y' := identityFunctor.obj Y.tgt) rfl rfl)).symm.trans
      (congrArg DefectHom.tgt (hμ X Y))).trans (tgt_identityComparison X.tgt Y.tgt)
  src_unit := hs
  tgt_unit := ht
  collapse_tensor X Y := O.rightTwisting_collapse_tensor hv (hμ X Y)

end Operations

end FieldTheoryResults.ConformalNets

end
