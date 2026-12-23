/-
The left identity pass at an upper left identity, through the swap.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.LeftPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipAssociativity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.LeftPassUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.MiddleElement
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.SwapIso

/-!
# The left identity pass and the swap

Read on the fused vacuum sector of an identity defect and a defect, the inverse flip, the inverse
swap whiskered by the defect and the identity expansion multiply to one element of the white
interval: the implementation of the conversion moved through the collapse. This is also what the
twists and the quasi-identity of the left pass make of it, so at an upper left identity the pass is
that composite above the identity.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.swapWhisker_transfer`: the swap, whiskered and read on the fused
  vacuum sector.
* `FieldTheoryResults.ConformalNets.Choices.flip_swap_expansion`: the composite on twisted vectors.
* `FieldTheoryResults.ConformalNets.Choices.leftPass_eq_flip_swap_expansion`: the pass is that composite
  above the identity.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard WhiteEmb)

namespace Choices

variable (C : Choices) {A B : FiniteNet} (D : Defect A B)

/-- The inverse swap, whiskered by a defect and read on the fused vacuum sector, is the element of
the swap acting through the identity defect. -/
theorem swapWhisker_transfer {e : (⟨A, A, _, _, C.op.leftUnit (Defect.identity A)⟩ : SectorObj) ≅
      ⟨A, A, _, _, C.op.rightUnit (Defect.identity A)⟩}
    (he : C.IsSwapMap A (SectorHom.toCLM e.hom))
    {s : (A.net.alg standard.leftPart.oriented).Elements} (hs : C.IsSwapElement A s)
    {S : (C.op.whiskerRight (C.op.rightUnit (Defect.identity A)) D).sector.space →L[ℂ]
      (C.op.whiskerRight (C.op.leftUnit (Defect.identity A)) D).sector.space}
    (hS : IsHorizontalValue (C.op.rightFusion (C.op.rightUnit (Defect.identity A)) D)
      (C.op.rightFusion (C.op.leftUnit (Defect.identity A)) D) e.inv
      (SectorHom.id ⟨A, B, D, D, C.op.vacuum D⟩) S)
    {T₀ T₁} (hT₀ : IsFusionTransfer (C.op.rightFusion (C.op.leftUnit (Defect.identity A)) D)
      (C.presentation (Defect.identity A) D) (C.leftVacuumTwist (Defect.identity A))
      (LinearIsometryEquiv.refl ℂ _) T₀)
    (hT₁ : IsFusionTransfer (C.op.rightFusion (C.op.rightUnit (Defect.identity A)) D)
      (C.presentation (Defect.identity A) D) (C.rightVacuumTwist (Defect.identity A))
      (LinearIsometryEquiv.refl ℂ _) T₁) (X) :
    T₀ (S X) = (C.op.vacuum (C.op.comp (Defect.identity A) D)).sector.upper _ isUpper_standard
      ((C.op.fusion (Defect.identity A) D).left standard s) (T₁ X) := by
  let p := C.presentation (Defect.identity A) D
  let V₁ := (C.op.vacuum (Defect.identity A)).sector
  let L := (C.op.vacuum (C.op.comp (Defect.identity A) D)).sector.upper _ isUpper_standard
    ((C.op.fusion (Defect.identity A) D).left standard s)
  let r₀ := C.op.rightFusion (C.op.leftUnit (Defect.identity A)) D
  let r₁ := C.op.rightFusion (C.op.rightUnit (Defect.identity A)) D
  let i : Interval.Emb standard.leftPart.oriented standard.oriented :=
    Interval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hr := (C.isRightTwist_rightVacuumTwist (Defect.identity A)).comp_right
    fun _ hy => C.gap.right_translation hy
  -- the inverse swap between the twists
  obtain ⟨αL, hαL, -⟩ := C.isLeftTwist (Defect.identity A)
  obtain ⟨αR, hαR, -⟩ := C.isRightTwist (Defect.identity A)
  obtain ⟨hu, -⟩ := hs.collapse hαL hαR i fun _ => rfl
  have key : ∀ v, SectorHom.toCLM e.inv (C.rightVacuumTwist (Defect.identity A) v) =
      C.leftVacuumTwist (Defect.identity A) (V₁.upper _ BiInterval.isUpper_leftPart s v) := by
    intro v
    obtain ⟨w, rfl⟩ := (C.op.vacuumIso (Defect.identity A)).surjective v
    have h₁ : V₁.upper _ BiInterval.isUpper_leftPart s (C.op.vacuumIso (Defect.identity A) w) =
        C.op.vacuumIso (Defect.identity A)
          ((C.op.standard (Defect.identity A)).rep (A.net.map i s) w) := by
      refine Eq.trans ?_ ((C.op.isBimoduleUnitary_vacuumIso (Defect.identity A)).1 _ w).symm
      refine DFunLike.congr_fun ((V₁.upper_incl BiInterval.isUpper_leftPart isUpper_standard le_rfl
        (show (1 / 3 : ℝ) ≤ 1 by norm_num) s).symm.trans
          (congrArg (V₁.upper _ isUpper_standard) ?_)) _
      exact A.net.map_congr (fun t => by
        show standard.sign * (standard.leftPart.sign * (t : ℝ)) = (i t : ℝ)
        rw [show standard.sign = 1 from if_pos rfl,
          show standard.leftPart.sign = 1 from if_pos rfl, one_mul, one_mul]
        rfl) s
    rw [h₁]
    show SectorHom.toCLM e.inv (C.rightTwist _ ((C.op.vacuumIso _).symm (C.op.vacuumIso _ w))) =
      C.leftTwist _ ((C.op.vacuumIso _).symm (C.op.vacuumIso _ _))
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    have h₂ := he i (fun _ => rfl) s hs
      ((C.op.standard (Defect.identity A)).rep (A.net.map i s) w)
    rw [show (C.op.standard (Defect.identity A)).rep (star (A.net.map i s))
        ((C.op.standard (Defect.identity A)).rep (A.net.map i s) w) = w from
      DFunLike.congr_fun ((map_mul (C.op.standard (Defect.identity A)).rep _ _).symm.trans
        ((congrArg _ (Unitary.star_mul_self_of_mem hu)).trans (map_one _))) w] at h₂
    rw [← h₂]
    exact DFunLike.congr_fun (congrArg SectorHom.toCLM e.hom_inv_id) _
  obtain ⟨h₁, -, -, -⟩ := p.isHorizontalFusionUnitary.halves
  obtain ⟨W₀, vS⟩ := hS
  obtain rfl := vS.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  let Q : p.product.toBimodule.space →L[ℂ]
      (C.op.whiskerRight (C.op.rightUnit (Defect.identity A)) D).sector.space :=
    (p.iso.trans T₁.symm).toContinuousLinearEquiv
  have main : ((T₀.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L S) ∘L Q =
      (L ∘L (T₁.toContinuousLinearEquiv : _ →L[ℂ] _)) ∘L Q :=
    p.product.ext_tmul fun η x => by
      obtain ⟨ξ₁, hξ₁⟩ := exists_boundedVector_transfer hr η
      let η' : (C.op.middle A).boundedVectors V₁.firstBimodule :=
        ⟨_, comp_mem_boundedVectors
          (⟨C.op.middle A, p.product⟩ : Sector.Gluing V₁ (C.op.vacuum D).sector)
          (fun n => upper_leftPart_comp_right V₁ BiInterval.isUpper_leftPart s n) η⟩
      obtain ⟨ξ₀, hξ₀⟩ := exists_boundedVector_transfer
        (C.isLeftTwist_leftVacuumTwist (Defect.identity A)).comp_right η'
      show T₀ (S (T₁.symm (p.iso (p.product.tmul η x)))) =
        L (T₁ (T₁.symm (p.iso (p.product.tmul η x))))
      rw [T₁.apply_symm_apply, ← hT₁ η ξ₁ x hξ₁, T₁.symm_apply_apply]
      have e₁ : S (r₁.iso (r₁.product.tmul ξ₁ x)) = r₀.iso (r₀.product.tmul ξ₀ x) :=
        (r₀.iso.apply_symm_apply _).symm.trans (congrArg r₀.iso (vS.map_tmul ξ₁ ξ₀ x fun w =>
          (hξ₀ _).trans ((key (η.1 w)).symm.trans
            (congrArg (SectorHom.toCLM e.inv) (hξ₁ w)).symm)))
      show T₀ (S (r₁.iso (r₁.product.tmul ξ₁ x))) = L (T₁ (r₁.iso (r₁.product.tmul ξ₁ x)))
      rw [e₁]
      refine (hT₀ η' ξ₀ x hξ₀).trans ?_
      rw [show T₁ (r₁.iso (r₁.product.tmul ξ₁ x)) = p.iso (p.product.tmul η x) from
        hT₁ η ξ₁ x hξ₁]
      exact ((congrArg p.iso (h₁ s η η' x rfl)).symm.trans (p.iso.apply_symm_apply _))
  obtain ⟨w, rfl⟩ := (p.iso.trans T₁.symm).surjective X
  exact DFunLike.congr_fun main w

/-- **At an upper left identity the left pass is made of a flip, a swap and an expansion**: the
composite of the three carries the twisted vectors of the pass as the pass does. -/
theorem flip_swap_expansion
    {e : (⟨A, A, _, _, C.op.leftUnit (Defect.identity A)⟩ : SectorObj) ≅
      ⟨A, A, _, _, C.op.rightUnit (Defect.identity A)⟩}
    (he : C.IsSwapMap A (SectorHom.toCLM e.hom))
    {W : (C.op.whiskerRight (C.op.rightUnit (Defect.identity A)) D).sector.space →L[ℂ]
      (C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D)).sector.space}
    (hW : IsFlipMap C.gap (C.presentation (Defect.identity A) D)
      (C.rightVacuumTwist (Defect.identity A)) (C.leftVacuumTwist D) W)
    {S : (C.op.whiskerRight (C.op.rightUnit (Defect.identity A)) D).sector.space →L[ℂ]
      (C.op.whiskerRight (C.op.leftUnit (Defect.identity A)) D).sector.space}
    (hS : IsHorizontalValue (C.op.rightFusion (C.op.rightUnit (Defect.identity A)) D)
      (C.op.rightFusion (C.op.leftUnit (Defect.identity A)) D) e.inv
      (SectorHom.id ⟨A, B, D, D, C.op.vacuum D⟩) S)
    {I : (C.op.whiskerRight (C.op.leftUnit (Defect.identity A)) D).sector.space →L[ℂ]
      (C.op.leftUnit (C.op.comp (Defect.identity A) D)).sector.space}
    (hI : IsLeftIdentityExpansion (C.presentation (Defect.identity A) D)
      (C.leftVacuumTwist (Defect.identity A))
      (C.leftVacuumTwist (C.op.comp (Defect.identity A) D)) I)
    {K : (C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D)).sector.space →L[ℂ]
      (C.op.leftUnit (C.op.comp (Defect.identity A) D)).sector.space}
    (hK : ∀ X, K (W X) = I (S X))
    {v : (C.op.standard (C.op.comp (Defect.identity A) D)).space ≃ₗᵢ[ℂ]
      (C.op.leftUnit D).sector.space}
    (hv : IsExpandedTwist C.op (C.leftGapUnit A) (C.presentation (Defect.identity A) D)
      (C.leftPassTwist D) v)
    {Q : (C.op.leftUnit D).sector.space ≃ₗᵢ[ℂ]
      (C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D)).sector.space}
    (hQ : IsFirstUnit (X := (C.op.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (C.op.leftUnit D).sector.secondBimodule) (C.leftGapUnit A)
      (C.op.leftFusion (Defect.identity A) (C.op.leftUnit D)).product
      (C.op.leftFusion (Defect.identity A) (C.op.leftUnit D)).iso Q) (z) :
    K (Q (v z)) = C.leftPassTwist (C.op.comp (Defect.identity A) D) z := by
  let F := C.op.comp (Defect.identity A) D
  let φ := C.op.fusion (Defect.identity A) D
  let V := (C.op.vacuum F).sector
  let HD := (C.op.vacuum D).sector
  let up := V.upper _ isUpper_standard
  let p := C.presentation (Defect.identity A) D
  have hU₀ := (C.isGapUnit A).1
  have hid := C.leftConversion.collapse_id
  obtain ⟨α, hα, -, -⟩ := C.isLeftPassTwist D
  obtain ⟨s, hs, -⟩ := C.existsUnique_swapElement A
  obtain ⟨Qp, hQp, hvz⟩ := hv
  obtain ⟨Fl, T₁, T₂, hFl, hT₁, hT₂, hWv⟩ := hW
  obtain ⟨T₀, hT₀⟩ := exists_fusionTransfer (C.op.rightFusion (C.op.leftUnit (Defect.identity A)) D)
    p (C.isLeftTwist_leftVacuumTwist (Defect.identity A)).comp_right
    (b := LinearIsometryEquiv.refl ℂ (C.op.vacuum D).sector.space) fun _ _ => rfl
  obtain ⟨η, hη⟩ : ∃ η, C.op.vacuumIso F z = Qp (C.op.vacuumIso D η) :=
    ⟨(C.op.vacuumIso D).symm (Qp.symm (C.op.vacuumIso F z)),
      ((congrArg Qp ((C.op.vacuumIso D).apply_symm_apply _)).trans (Qp.apply_symm_apply _)).symm⟩
  -- the intervals
  obtain ⟨b₁, b₂, b₃, b₄⟩ := C.swapEnd_bounds
  obtain ⟨eA₂, eA, eU, eS, hA₂, hA, hU, hS'⟩ := C.exists_swapEmbs
  let wJ : WhiteEmb C.swapInterval standard :=
    ⟨Interval.Emb.incl (le_refl (-1 : ℝ)) (show C.swapEnd ≤ 1 by linarith),
      fun t => lt_of_le_of_lt t.2.2 b₃⟩
  let j : WhiteEmb C.leftConversion.K standard :=
    ⟨Interval.Emb.incl (show (-1 : ℝ) ≤ C.leftConversion.K.lo from C.leftConversion.neg_one_lt.le)
      (show C.leftConversion.K.hi ≤ 1 by linarith [C.leftConversion.hi_lt_zero]),
      fun t => lt_of_le_of_lt t.2.2 C.leftConversion.hi_lt_zero⟩
  let g₀ : WhiteEmb C.gap.gap standard :=
    ⟨Interval.Emb.shift (J := standard.toInterval) (-(1 / 3))
      (show (-1 : ℝ) ≤ C.gap.gap.lo + -(1 / 3) by
        linarith [C.gap.gap_lo, C.gap.margin_pos])
      (show C.gap.gap.hi + -(1 / 3) ≤ (1 : ℝ) by linarith [C.gap.gap_hi, C.gap.margin_pos]),
      fun t => show (t : ℝ) + -(1 / 3) < 0 by
        linarith [t.2.2, C.gap.gap_hi, C.gap.margin_pos, C.gap.margin_lt]⟩
  have hwp : wJ.IsPreserving := iff_of_true (fun _ _ h => h) rfl
  let w : NormalStarAlgHom (A.net.alg C.swapInterval).alg (D.net.alg standard).alg :=
    (D.net.white_oriented wJ).toNormalStarAlgHom hwp
  obtain ⟨σ, hσ, hσ'⟩ := α.exists_inverse hα.1
  have hσα : ∀ n, σ (α n) = n := fun n => congr_elements n hσ
  have hασ : ∀ n, α (σ n) = n := fun n => congr_elements n hσ'
  -- what the identity defect is after the collapse
  have hleft : ∀ y, α (φ.left standard y) = w (A.net.map eS y) := fun y => by
    refine (hα.2.1 y).trans ?_
    refine Eq.trans ?_ (D.net.white_comp wJ eS y)
    refine congrArg (fun g => D.net.white g y) (WhiteEmb.ext (funext fun t => Subtype.ext ?_))
    show C.leftConversion.collapse (standard.leftPart.sign * (t : ℝ) + -(unitGap : ℝ)) = eS t
    rw [hS', show standard.leftPart.sign = 1 from if_pos rfl, one_mul, coe_unitGap]
    ring_nf
  let a := C.leftImplementer A
  obtain ⟨u, hu, hsu⟩ := hs
  have hsu' := hsu eA₂ eA eU eS hA₂ hA hU hS'
  have hα₂ : α (F.net.white j (star a)) = w (star (A.net.map eA₂ a)) := by
    rw [show F.net.white j (star a) = φ.left standard
      ((Defect.identity A).net.white (FusionAxioms.inLeftPart j) (star a)) from
        FusionAxioms.white_eq φ j _, hleft, ← A.net.map_star]
    refine congrArg w ?_
    show A.net.map eS (A.net.map _ (star a)) = _
    refine A.net.map_map_eq eS _ eA₂ (fun t => ?_) _
    rw [hA₂, hS']
    show C.leftConversion.collapse ((standard.leftPart.sign * (t : ℝ)) - 2 / 3) = _
    rw [show standard.leftPart.sign = 1 from if_pos rfl, one_mul]
  have hαj : D.net.white j (star a) = w (star (A.net.map eA a)) := by
    show _ = D.net.white wJ (star (A.net.map eA a))
    rw [← A.net.map_star, ← D.net.white_comp]
    refine congrArg (fun g => D.net.white g (star a))
      (WhiteEmb.ext (funext fun t => Subtype.ext ?_))
    exact (hA t).symm
  have hαU : D.net.white g₀ u = w (A.net.map eU u) := by
    show _ = D.net.white wJ (A.net.map eU u)
    rw [← D.net.white_comp]
    refine congrArg (fun g => D.net.white g u) (WhiteEmb.ext (funext fun t => Subtype.ext ?_))
    exact (sub_eq_add_neg (t : ℝ) (1 / 3)).symm.trans (hU t).symm
  -- the flip
  let m₂ := σ (D.net.white g₀ u)
  obtain ⟨γ, hγ, hγm⟩ := exists_middleRep_collapse hid hα V
    (IsFlipOperator.gap_bounds C.gap).1 g₀ fun t => (sub_eq_add_neg _ _).symm
  have eFl : Fl = up m₂ := by
    obtain ⟨γ', u', hγ', hu', rfl⟩ := hFl
    obtain ⟨g₁, g₂, g₃, g₄⟩ := IsFlipOperator.gap_bounds C.gap
    rw [middleRep_eq A.isConformal g₁ g₂ g₃ g₄ hγ' hγ, hu'.eq hu]
    exact hγm u m₂ (hασ _)
  have hUu : A.net.map eU u ∈ unitary (A.net.alg C.swapInterval).Elements :=
    map_mem_unitary _ eU (fun x y h => show (eU x : ℝ) < eU y by
      rw [hU, hU]; exact sub_lt_sub_right (Subtype.coe_lt_coe.2 h) _) hu.mem_unitary
  have hAa : A.net.map eA a ∈ unitary (A.net.alg C.swapInterval).Elements :=
    map_mem_unitary _ eA (fun x y h => show (eA x : ℝ) < eA y by
      rw [hA, hA]; exact Subtype.coe_lt_coe.2 h) (C.isLeftImplementer A).mem_unitary
  let m := σ (D.net.white j (star a))
  -- the three elements
  have heq : φ.left standard s * star m₂ * m = F.net.white j (star a) := by
    have h : α (φ.left standard s * star m₂ * m) = α (F.net.white j (star a)) := by
      refine Eq.trans ?_ hα₂.symm
      show α.toStarAlgHom _ = _
      rw [map_mul, map_mul, map_star]
      refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hleft s)
        (congrArg star ((hασ _).trans hαU))) ((hασ _).trans hαj)).trans ?_
      show w.toStarAlgHom _ * star (w.toStarAlgHom _) * w.toStarAlgHom _ = w.toStarAlgHom _
      rw [← map_star, ← map_mul, ← map_mul, hsu']
      simp only [mul_assoc]
      rw [← mul_assoc (A.net.map eU u), Unitary.mul_star_self_of_mem hUu, one_mul,
        Unitary.mul_star_self_of_mem hAa, mul_one]
    exact (hσα _).symm.trans ((congrArg σ h).trans (hσα _))
  -- the twists
  have hvI : ∀ {E : Defect A B} n y, C.op.vacuumIso E ((C.op.standard E).rep n y) =
      (C.op.vacuum E).sector.upper _ isUpper_standard n (C.op.vacuumIso E y) := fun {E} n y =>
    (C.op.isBimoduleUnitary_vacuumIso E).1 n y
  have hpass : ∀ (E : Defect A B) (k : WhiteEmb C.leftConversion.K standard),
      (∀ t, (k.toFun t : ℝ) = t) → ∀ y, C.leftPassTwist E y = C.leftVacuumTwist E
        ((C.op.vacuum E).sector.upper _ isUpper_standard (E.net.white k (star a))
          (C.op.vacuumIso E y)) := fun E k hk y => by
    refine (C.leftPassTwist_eq E k hk y).trans ?_
    show C.leftTwist E _ = C.leftTwist E ((C.op.vacuumIso E).symm _)
    rw [← hvI, LinearIsometryEquiv.symm_apply_apply]
  -- the transfer of the quasi-identity
  have hT₂Q : ∀ y, T₂ (Q (C.leftVacuumTwist D y)) = Qp y := fun y => by
    refine (congrArg T₂ (hQ.apply hU₀ _)).trans (Eq.trans ?_ (hQp.apply hU₀ y).symm)
    exact hT₂ (unitVector (C.leftGapUnit A) hU₀) (unitVector (C.leftGapUnit A) hU₀) y fun _ => rfl
  have hQm : ∀ y, Qp (HD.upper _ isUpper_standard (D.net.white j (star a)) y) = up m (Qp y) :=
    fun y => by
    rw [← hασ (D.net.white j (star a))]
    exact (quasiIdentity_intertwines C.leftConversion.isGapCollapse_collapse
      C.leftConversion.isGapCollapse_collapse hid hid (C.isGapUnit A) (H := HD) (C := p) hQp hα
      hα).1 m y
  obtain ⟨X, hX⟩ : ∃ X, T₁ X = star Fl (T₂ (Q (v z))) :=
    ⟨T₁.symm _, T₁.apply_symm_apply _⟩
  have hWX : W X = Q (v z) := by
    apply T₂.injective
    rw [hWv, hX]
    exact DFunLike.congr_fun (Unitary.mul_star_self_of_mem hFl.mem_unitary) (T₂ (Q (v z)))
  rw [← hWX, hK, IsLeftIdentityExpansion.eq_transfer (C.isLeftTwist_leftVacuumTwist _) hI hT₀,
    C.swapWhisker_transfer D he ⟨u, hu, hsu⟩ hS hT₀ hT₁, hX, eFl, hvz z η hη,
    hpass D j (fun _ => rfl) η, hT₂Q, hQm, ← hη, hpass F j (fun _ => rfl) z]
  refine congrArg (C.leftVacuumTwist F) ?_
  show up (φ.left standard s) (star (up m₂) (up m (C.op.vacuumIso F z))) =
    up (F.net.white j (star a)) (C.op.vacuumIso F z)
  rw [← heq, map_mul, map_mul, map_star]
  rfl

/-- **The left identity pass at an upper left identity is a flip, a swap and an expansion above the
identity.** -/
theorem leftPass_eq_flip_swap_expansion
    {e : (⟨A, A, _, _, C.op.leftUnit (Defect.identity A)⟩ : SectorObj) ≅
      ⟨A, A, _, _, C.op.rightUnit (Defect.identity A)⟩}
    (he : C.IsSwapMap A (SectorHom.toCLM e.hom))
    {W : (C.op.whiskerRight (C.op.rightUnit (Defect.identity A)) D).sector.space →L[ℂ]
      (C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D)).sector.space}
    (hW : IsFlipMap C.gap (C.presentation (Defect.identity A) D)
      (C.rightVacuumTwist (Defect.identity A)) (C.leftVacuumTwist D) W)
    {S : (C.op.whiskerRight (C.op.rightUnit (Defect.identity A)) D).sector.space →L[ℂ]
      (C.op.whiskerRight (C.op.leftUnit (Defect.identity A)) D).sector.space}
    (hS : IsHorizontalValue (C.op.rightFusion (C.op.rightUnit (Defect.identity A)) D)
      (C.op.rightFusion (C.op.leftUnit (Defect.identity A)) D) e.inv
      (SectorHom.id ⟨A, B, D, D, C.op.vacuum D⟩) S)
    {I : (C.op.whiskerRight (C.op.leftUnit (Defect.identity A)) D).sector.space →L[ℂ]
      (C.op.leftUnit (C.op.comp (Defect.identity A) D)).sector.space}
    (hI : IsLeftIdentityExpansion (C.presentation (Defect.identity A) D)
      (C.leftVacuumTwist (Defect.identity A))
      (C.leftVacuumTwist (C.op.comp (Defect.identity A) D)) I)
    (k : SectorHom
      ⟨A, B, _, _, C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D)⟩
      ⟨A, B, _, _, C.op.leftUnit (C.op.comp (Defect.identity A) D)⟩)
    (hkl : ∀ x, k.lower.hom standard x = x) (hk : ∀ X, k.toCLM (W X) = I (S X))
    {T : (C.op.vertical (C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D))
        (C.op.leftUnit D)).sector.space →L[ℂ]
      (C.op.vertical (C.op.leftUnit (C.op.comp (Defect.identity A) D))
        (C.op.leftUnit D)).sector.space}
    (hT : C.op.IsVerticalValue k
      (SectorHom.id ⟨A, B, C.op.comp (Defect.identity A) D, D, C.op.leftUnit D⟩) T)
    {P : (⟨A, B, C.op.comp (Defect.identity A) (C.op.comp (Defect.identity A) D), D,
        C.op.vertical (C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D))
          (C.op.leftUnit D)⟩ : SectorObj) ≅
      ⟨A, B, C.op.comp (Defect.identity A) (C.op.comp (Defect.identity A) D), D,
        C.op.vertical (C.op.leftUnit (C.op.comp (Defect.identity A) D)) (C.op.leftUnit D)⟩}
    (hP : IsLeftPassIso C.op (C.op.leftUnit D) (C.leftGapUnit A)
      (C.presentation (Defect.identity A) D) (C.leftPassTwist (C.op.comp (Defect.identity A) D))
      (C.leftPassTwist D) P) : SectorHom.toCLM P.hom = T := by
  obtain ⟨-, -, v, P', hv, hP', hPz⟩ := hP
  let S' := C.op.standard (C.op.comp (Defect.identity A) D)
  let X' := (C.op.leftUnit (C.op.comp (Defect.identity A) D)).sector.toBimodule
  have hU₀ := (C.isGapUnit A).1
  obtain ⟨α', -, -, hu⟩ := C.isLeftPassTwist (C.op.comp (Defect.identity A) D)
  obtain ⟨α, hα, hl, hr⟩ := C.isLeftPassTwist D
  obtain ⟨v', hv', hvl, -⟩ := exists_isExpandedTwist C.leftConversion.collapse_id
    C.leftConversion.collapse_id (C.isGapUnit A) (C.presentation (Defect.identity A) D) hα hα hr hl
  obtain rfl := hv.unique hv' hU₀
  obtain ⟨Q, Υ₁, Υ₂, hQ, hP''⟩ := hP'
  have hP₀ : IsLeftPass C.op (C.op.leftUnit D) (C.leftGapUnit A)
      (C.leftPassTwist (C.op.comp (Defect.identity A) D)) v P' := ⟨Q, Υ₁, Υ₂, hQ, hP''⟩
  have hflip := C.flip_swap_expansion D he hW hS hI hk hv hQ
  obtain ⟨W₀, vT⟩ := hT
  obtain rfl := vT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  let f := C.op.verticalFusion (C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D))
    (C.op.leftUnit D)
  let g := C.op.verticalFusion (C.op.leftUnit (C.op.comp (Defect.identity A) D)) (C.op.leftUnit D)
  let R : f.product.toBimodule.space →L[ℂ]
      (C.op.vertical (C.op.whiskerLeft (Defect.identity A) (C.op.leftUnit D))
        (C.op.leftUnit D)).sector.space := f.iso.toContinuousLinearEquiv
  have main : SectorHom.toCLM P.hom ∘L R = T ∘L R := f.product.ext_tmul fun ξ y => by
    let n := S'.boundedVectorsComp (X' := X') k.toCLM (fun m => ContinuousLinearMap.ext fun z =>
      (DFunLike.congr_fun (k.comm_right m) z).trans
        (congrArg (fun m' => (X'.right m').unop (k.toCLM z)) (hkl m))) ξ
    show SectorHom.toCLM P.hom (f.iso (f.product.tmul ξ y)) = T (f.iso (f.product.tmul ξ y))
    rw [hPz]
    refine (hP₀.apply_leftUnit hU₀ hu hvl hQ ξ n (fun w => ?_) y).trans ?_
    · show k.toCLM (ξ.1 w) = _
      refine Eq.trans ?_ (hflip _)
      exact congrArg k.toCLM ((Q.apply_symm_apply _).symm.trans
        (congrArg Q (v.apply_symm_apply _)).symm)
    · exact (congrArg g.iso (vT.map_tmul ξ n y fun _ => rfl)).symm.trans (g.iso.apply_symm_apply _)
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := f.iso.surjective z
  exact DFunLike.congr_fun main w

end Choices

end FieldTheoryResults.ConformalNets

end
