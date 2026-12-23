/-
The swap as an invertible 2-morphism of symmetric monoidal categories.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityExpansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.TwoIso

/-!
# The swap is monoidal

The element of the swap of a tensor product of two nets is the product of those of the factors
and that of the trivial net is `1`. So the swaps respect the comparisons of the left and right
identities of identity defects with tensor products and units, and the swap is an invertible
2-morphism between the two composites.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.swap_isTwoIso`: the swap is an invertible 2-morphism.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
open Functor.LaxMonoidal (ε μ)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided identityBraided Operations.compBraided leftPairsBraided
  rightPairsBraided instHomCoe ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)
open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations)

/-- At identity defects the comparisons of the two compositions with identities agree after the
comparison of identity defects. -/
theorem pairComparison_identity (a b : FiniteNet) :
    letI := O.leftPairBraided
    letI := O.rightPairBraided
    (μ O.leftPairFunctor (identityFunctor.obj a) (identityFunctor.obj b) ≫
        O.leftPairFunctor.map (identityComparison a b) :) =
      μ O.rightPairFunctor (identityFunctor.obj a) (identityFunctor.obj b) ≫
        O.rightPairFunctor.map (identityComparison a b) := by
  let := O.leftPairBraided
  let := O.rightPairBraided
  let A := identityFunctor.obj a
  let B := identityFunctor.obj b
  let c := identityComparison a b
  have : IsIso (O.splitTensor (X := A) (X' := B) (Y := A) (Y' := B) rfl rfl) :=
    IsGroupoid.all_isIso _
  refine (cancel_epi (O.splitTensor (X := A) (X' := B) (Y := A) (Y' := B) rfl rfl)).1 ?_
  have hl := O.isLeftPairComparison_μ A B
  have hr := O.isRightPairComparison_μ A B
  rw [IsLeftPairComparison] at hl
  rw [IsRightPairComparison] at hr
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ O.leftPairFunctor.map c) hl)).trans
    (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ O.rightPairFunctor.map c) hr)).symm)
  have hs : identityFunctor.map c.src = 𝟙 _ :=
    (congrArg identityFunctor.map (src_identityComparison a b)).trans (identityFunctor.map_id _)
  have ht : identityFunctor.map c.tgt = 𝟙 _ :=
    (congrArg identityFunctor.map (tgt_identityComparison a b)).trans (identityFunctor.map_id _)
  have el : c ≫ identityFunctor.map c.src = 𝟙 _ ≫ c :=
    (congrArg (c ≫ ·) hs).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  have er : 𝟙 _ ≫ c = c ≫ identityFunctor.map c.tgt :=
    (Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg (c ≫ ·) ht.symm))
  have hct : DefectHom.tgt (𝟙 _ ≫ c) = NetIso.id _ :=
    (congrArg DefectHom.tgt (Category.id_comp c)).trans (tgt_identityComparison a b)
  have hcs : DefectHom.src (𝟙 _ ≫ c) = NetIso.id _ :=
    (congrArg DefectHom.src (Category.id_comp c)).trans (src_identityComparison a b)
  refine (O.compMap_comp _ _ _ _ _ _ _ _ _
    (comp_eqToHom_of_id ((congrArg DefectHom.tgt el).trans hct) hcs)).symm.trans
    (Eq.trans (O.compMap_congr el er _
      (comp_eqToHom_of_id hct ((congrArg DefectHom.src er).symm.trans hcs)))
      (O.compMap_comp _ _ _ _ _ _ _ _ _ _))

/-- The comparisons of units of the two compositions with identities agree. -/
theorem pairUnit_identity :
    letI := O.leftPairBraided
    letI := O.rightPairBraided
    (ε O.leftPairFunctor :) = ε O.rightPairFunctor := by
  let := O.leftPairBraided
  let := O.rightPairBraided
  have : IsIso O.compUnit := IsGroupoid.all_isIso _
  refine (cancel_epi O.compUnit).1 ?_
  refine (O.compSplitting.split_comp_ε leftPairs).trans
    (Eq.trans ?_ (O.compSplitting.split_comp_ε rightPairs).symm)
  have := isMonoidal_leftPairs_w
  have := isMonoidal_rightPairs_w
  have h₁ := congrArg (fun c => c.toLaxMonoidal.ε)
    (ConcreteTwoCategory.liftBraided_fst DefectObj.tgtFunctor DefectObj.srcFunctor leftPairs_w)
  have h₂ := congrArg (fun c => c.toLaxMonoidal.ε)
    (ConcreteTwoCategory.liftBraided_snd DefectObj.tgtFunctor DefectObj.srcFunctor leftPairs_w)
  have h₃ := congrArg (fun c => c.toLaxMonoidal.ε)
    (ConcreteTwoCategory.liftBraided_fst DefectObj.tgtFunctor DefectObj.srcFunctor rightPairs_w)
  have h₄ := congrArg (fun c => c.toLaxMonoidal.ε)
    (ConcreteTwoCategory.liftBraided_snd DefectObj.tgtFunctor DefectObj.srcFunctor rightPairs_w)
  have e : ∀ (L : DefectObj ⥤ DefectPairs) [L.Braided],
      (StrictPullback.unitIso.inv ≫ ε L).fst =
          ε (L ⋙ StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor) ∧
        (StrictPullback.unitIso.inv ≫ ε L).snd =
          ε (L ⋙ StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor) := fun L _ =>
    ⟨(congrArg (· ≫ (ε L).fst) StrictPullback.ε_fst.symm :),
      (congrArg (· ≫ (ε L).snd) StrictPullback.ε_snd.symm :)⟩
  refine congrArg O.compFunctor.map (StrictPullback.hom_ext ?_ ?_)
  · refine ((e leftPairs).1.trans h₁).trans (Eq.trans ?_ ((e rightPairs).1.trans h₃).symm)
    exact (Category.id_comp _).trans (by rfl)
  · refine ((e leftPairs).2.trans h₂).trans (Eq.trans ?_ ((e rightPairs).2.trans h₄).symm)
    exact ((Category.id_comp _).trans (by rfl)).symm

end Operations

namespace Choices

variable {C : Choices}

/-- The element of the swap of the trivial net is `1`. -/
theorem IsSwapElement.eq_one {s : (FiniteNet.trivial.net.alg standard.leftPart.oriented).Elements}
    (h : C.IsSwapElement FiniteNet.trivial s) : s = 1 := by
  have hc : ∀ {I : Interval} (x y : (FiniteNet.trivial.net.alg I).Elements), Commute x y :=
    fun {I} x y => by
      obtain ⟨r, rfl⟩ := (ConformalNet.TensorUnit.isScalar_scalarAlgebra :
        IsScalar (FiniteNet.trivial.net.alg I).alg) x
      exact (Commute.one_left y).smul_left r
  have hone : ∀ {I : Interval} {a b : Interval.Emb I I}
      {u : (FiniteNet.trivial.net.alg I).Elements},
      IsCommutatorImplementer FiniteNet.trivial.net a b u → u = 1 := by
    rintro I a b u ⟨x, y, hx, hy, rfl⟩
    rw [(hc x y).eq, mul_assoc y, Unitary.mul_star_self_of_mem hx.1, mul_one,
      Unitary.mul_star_self_of_mem hy.1]
  obtain ⟨eA₂, eA, eU, eS, hA₂, hA, hU, hS⟩ := C.exists_swapEmbs
  obtain ⟨u, hu, he⟩ := h
  refine FiniteNet.trivial.net.map_injective eS ((he eA₂ eA eU eS hA₂ hA hU hS).trans ?_)
  rw [hone hu, hone (C.isLeftImplementer FiniteNet.trivial)]
  simp only [Net.map_one, star_one, mul_one]

/-- The adjoint of the element of the swap of a tensor product of nets is a product of those of
the factors, on the oriented standard interval. -/
theorem IsSwapElement.star_map_tensor
    (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving) {a b : FiniteNet}
    {s : (a.net.alg standard.leftPart.oriented).Elements}
    {s' : (b.net.alg standard.leftPart.oriented).Elements}
    {r : ((a.tensor b).net.alg standard.leftPart.oriented).Elements} (h : C.IsSwapElement a s)
    (h' : C.IsSwapElement b s') (hr : C.IsSwapElement (a.tensor b) r)
    (i : Interval.Emb standard.leftPart.oriented standard.oriented) (hi : ∀ t, (i t : ℝ) = t) :
    star ((a.tensor b).net.map i r) =
      (a.tensorProduct b).first _ (star (a.net.map i s)) *
        (a.tensorProduct b).second _ (star (b.net.map i s')) := by
  let τ := a.tensorProduct b
  have hip : i.IsPreserving := fun p q hpq => show (i p : ℝ) < i q by rw [hi, hi]; exact hpq
  rw [(C.existsUnique_swapElement (a.tensor b)).unique hr (h.tensor τ h' hab),
    (a.tensor b).net.map_mul i hip, τ.map_first, τ.map_second, star_mul]
  refine Eq.trans ?_ (τ.commute_first_second _ _ _).eq.symm
  exact congrArg₂ (· * ·) (StarHomClass.map_star (τ.second _).toStarAlgHom _).symm
    (StarHomClass.map_star (τ.first _).toStarAlgHom _).symm

variable (C)

/-- **The swap respects the comparisons with tensor products.** -/
theorem swapIso_tensor (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving)
    (a b : FiniteNet) :
    letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
    letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
    (Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
          (identityFunctor.obj a) (identityFunctor.obj b) ≫
        (C.op.leftTwisting C.isLeftTwist).functor.map (identityComparison a b)) ≫
      (C.swapIso (a.tensor b)).hom =
    SectorObj.tensorMap (C.swapIso a).hom (C.swapIso b).hom ≫
      Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist)
          (identityFunctor.obj a) (identityFunctor.obj b) ≫
        (C.op.rightTwisting C.isRightTwist).functor.map (identityComparison a b) := by
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  let L := C.op.leftTwisting C.isLeftTwist
  let R := C.op.rightTwisting C.isRightTwist
  let A := identityFunctor.obj a
  let B := identityFunctor.obj b
  let P := identityFunctor.obj (a.tensor b)
  let T := a.tensorProduct b
  let c := identityComparison a b
  have hl := (Operations.Twisting.isTwistHom_comparison
    (C.op.leftUnit_isTensorCompatible C.isLeftTwist) A B).comp (L.isTwistHom_map c)
  have hr := (Operations.Twisting.isTwistHom_comparison
    (C.op.rightUnit_isTensorCompatible C.isRightTwist) A B).comp (R.isTwistHom_map c)
  obtain ⟨hua, hla, hTa⟩ := C.swapIso_spec a
  obtain ⟨hub, hlb, hTb⟩ := C.swapIso_spec b
  obtain ⟨hup, hlp, hTp⟩ := C.swapIso_spec (a.tensor b)
  refine Operations.sectorHom_eq ?_ ?_ fun v => ?_
  · refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hl.1 hup)).trans
      (Eq.trans ?_ ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hua hub).trans
          (DefectObj.tensorMap_id _ _))) hr.1)).symm)
    exact (Category.comp_id _).trans ((C.op.pairComparison_identity a b).trans
      (Category.id_comp _).symm)
  · refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hl.2.1 hlp)).trans
      (Eq.trans ?_ ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hla hlb).trans
          (DefectObj.tensorMap_id _ _))) hr.2.1)).symm)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨t, rfl⟩ := (Operations.tensorTwist (H := L.obj A) (K := L.obj B)
    (L.twist A.defect) (L.twist B.defect)).surjective v
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (C.op.standard (DefectObj.tensor A B).defect)
    (C.op.standard P.defect) ((𝟙 (DefectObj.tensor A B) ≫ c).iso.hom standard)
    ((𝟙 (DefectObj.tensor A B) ≫ c).iso.bijective standard)
  obtain ⟨s, hs, -⟩ := C.existsUnique_swapElement a
  obtain ⟨s', hs', -⟩ := C.existsUnique_swapElement b
  obtain ⟨r, hr', -⟩ := C.existsUnique_swapElement (a.tensor b)
  let i : Interval.Emb standard.leftPart.oriented standard.oriented :=
    Interval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  let x := star (a.net.map i s)
  let y := star (b.net.map i s')
  let φ := DefectObj.tensorProduct A B
  obtain ⟨z₁, hz₁⟩ := (φ.bijective standard).2 (leftFactor _ x)
  obtain ⟨z₂, hz₂⟩ := (φ.bijective standard).2 (rightFactor _ y)
  obtain ⟨hc₁, hc₂⟩ := isTensorMap_identityComparison a b standard
  have e₁ : c.iso.hom standard z₁ = T.first _ x :=
    (T.bijective _).1 ((hc₁ z₁ x hz₁).trans (T.iso_first _ x).symm)
  have e₂ : c.iso.hom standard z₂ = T.second _ y :=
    (T.bijective _).1 ((hc₂ z₂ y hz₂).trans (T.iso_second _ y).symm)
  let S := C.op.standard (DefectObj.tensor A B).defect
  have hm : SectorHom.toCLM (SectorObj.tensorMap (C.swapIso a).hom (C.swapIso b).hom)
      (Operations.tensorTwist (H := L.obj A) (K := L.obj B) (L.twist A.defect) (L.twist B.defect)
        t) = Operations.tensorTwist (H := R.obj A) (K := R.obj B) (R.twist A.defect)
          (R.twist B.defect) (S.rep z₁ (S.rep z₂ t)) := by
    refine DFunLike.congr_fun (SectorObj.operator_ext (C.op.tensorStandardIso A B)
      (S := (SectorObj.tensorMap (C.swapIso a).hom (C.swapIso b).hom).toCLM ∘L
        (Operations.tensorTwist (H := L.obj A) (K := L.obj B) (L.twist A.defect)
          (L.twist B.defect)).toLinearIsometry.toContinuousLinearMap)
      (T := (Operations.tensorTwist (H := R.obj A) (K := R.obj B) (R.twist A.defect)
          (R.twist B.defect)).toLinearIsometry.toContinuousLinearMap ∘L
        S.rep z₁ ∘L S.rep z₂) fun p q => ?_) t
    have hw := C.op.isTensorStandard_tensorStandardIso A B
    have em : S.rep z₁ (S.rep z₂ ((C.op.tensorStandardIso A B).symm (tensorVector p q))) =
        (C.op.tensorStandardIso A B).symm (tensorVector
          ((C.op.standard A.defect).rep x p) ((C.op.standard B.defect).rep y q)) := by
      refine (C.op.tensorStandardIso A B).injective ?_
      refine ((hw.1 _ _ hz₁).1 _).trans ((congrArg _ ((hw.2.1 _ _ hz₂).1 _)).trans ?_)
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        rightAmp_tensorVector, leftAmp_tensorVector]
    refine ((congrArg (SectorObj.tensorMap _ _).toCLM (Operations.tensorTwist_apply _ _ p q)).trans
      (SectorObj.tensorMap_apply _ _ _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg (Operations.tensorTwist (H := R.obj A) (K := R.obj B)
      (R.twist A.defect) (R.twist B.defect)) em).trans (Operations.tensorTwist_apply _ _ _ _)).symm
    exact congrArg _ (congrArg₂ tensorVector (hTa i (fun _ => rfl) s hs p)
      (hTb i (fun _ => rfl) s' hs' q))
  show SectorHom.toCLM (C.swapIso (a.tensor b)).hom (SectorHom.toCLM
      (Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist) A B ≫
        L.functor.map c) _) =
    SectorHom.toCLM (Operations.Twisting.comparison
        (C.op.rightUnit_isTensorCompatible C.isRightTwist) A B ≫ R.functor.map c)
      (SectorHom.toCLM (SectorObj.tensorMap (C.swapIso a).hom (C.swapIso b).hom) _)
  refine ((congrArg _ (hl.2.2 hW t)).trans (hTp i (fun _ => rfl) r hr' (W t))).trans
    (Eq.trans (congrArg _ ?_) ((congrArg _ hm).trans (hr.2.2 hW _)).symm)
  refine Eq.trans ?_ ((hW.1 z₁ _).trans (congrArg _ (hW.1 z₂ t))).symm
  refine (congrArg (fun z => (C.op.standard P.defect).rep z (W t))
    ((hs.star_map_tensor hab hs' hr' i fun _ => rfl).trans
      (congrArg₂ (· * ·) e₁.symm e₂.symm))).trans ?_
  exact DFunLike.congr_fun (map_mul (C.op.standard P.defect).rep _ _) (W t)

/-- **The swap respects the comparisons with units.** -/
theorem swapIso_unit :
    letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
    letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
    Operations.Twisting.unitComparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist) ≫
        (C.swapIso FiniteNet.trivial).hom =
      Operations.Twisting.unitComparison (C.op.rightUnit_isTensorCompatible C.isRightTwist) := by
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  have hl := Operations.Twisting.isTwistHom_unitComparison
    (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
  have hr := Operations.Twisting.isTwistHom_unitComparison
    (C.op.rightUnit_isTensorCompatible C.isRightTwist)
  obtain ⟨hu, hd, hT⟩ := C.swapIso_spec FiniteNet.trivial
  refine Operations.sectorHom_eq ?_ ?_ fun v => ?_
  · exact ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hl.1 hu)).trans
      ((Category.comp_id _).trans (C.op.pairUnit_identity.trans hr.1.symm))
  · exact ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hl.2.1 hd)).trans
      ((Category.comp_id _).trans hr.2.1.symm)
  obtain ⟨t, rfl⟩ := C.op.unitTwist.surjective v
  let D := DefectObj.unit
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (C.op.standard D.defect) (C.op.standard D.defect)
    ((𝟙 D : D ⟶ D).iso.hom standard) ((𝟙 D : D ⟶ D).iso.bijective standard)
  obtain ⟨s, hs, -⟩ := C.existsUnique_swapElement FiniteNet.trivial
  let i : Interval.Emb standard.leftPart.oriented standard.oriented :=
    Interval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  show SectorHom.toCLM (C.swapIso FiniteNet.trivial).hom (SectorHom.toCLM
      (Operations.Twisting.unitComparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist))
      (C.op.unitTwist t)) = _
  refine ((congrArg _ (hl.2.2 hW t)).trans (hT i (fun _ => rfl) s hs (W t))).trans
    ((congrArg _ ?_).trans (hr.2.2 hW t).symm)
  refine (congrArg (fun z => (C.op.standard D.defect).rep z (W t))
    ((congrArg star ((congrArg _ hs.eq_one).trans (Net.map_one _ i))).trans (star_one _))).trans ?_
  exact DFunLike.congr_fun (map_one (C.op.standard D.defect).rep) (W t)

/-- **The swap is an invertible 2-morphism**, from the left identity of identity defects to the
right one. -/
theorem swap_isTwoIso (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving) :
    ConcreteTwoCategory.IsTwoIso (identityHom ≫ C.leftIdHom) (identityHom ≫ C.rightIdHom)
      C.swapIso :=
  letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  ConcreteTwoCategory.isTwoIso_smc (identityHom ≫ C.leftIdHom) (identityHom ≫ C.rightIdHom)
    C.swapIso C.swapIso_natural
    (by
      refine @NatTrans.IsMonoidal.mk _ _ netCells.C₀.str.monoidal _ _ netCells.C₂.str.monoidal
        (identityHom ≫ C.leftIdHom).toFunctor (identityHom ≫ C.rightIdHom).toFunctor _
        (identityHom ≫ C.leftIdHom).str.toLaxMonoidal
        (identityHom ≫ C.rightIdHom).str.toLaxMonoidal
        ?_ fun a b => C.swapIso_tensor hab a b
      refine (congrArg (· ≫ _) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _))).trans (C.swapIso_unit.trans ?_)
      exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _)).symm)

end Choices

end FieldTheoryResults.ConformalNets

end
