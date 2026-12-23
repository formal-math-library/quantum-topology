/-
The right identity pass at an upper right identity, through the swap.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipAssociativity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.MiddleElementRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.RightPassUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.SwapElementRight

/-!
# The right identity pass and the swap

Read on the fused vacuum sector of a defect and an identity defect, the flip, the swap whiskered
by the defect and the identity expansion multiply to one element of the black interval: the
implementation of the right conversion moved through the mirrored collapse. So at an upper right
identity the pass is that composite above the identity.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.swapWhiskerLeft_transfer`: the swap, whiskered and read on the
  fused vacuum sector.
* `FieldTheoryResults.ConformalNets.Choices.flip_swap_expansionRight`: the composite on twisted vectors.
* `FieldTheoryResults.ConformalNets.Choices.rightPass_eq_flip_swap_expansion`: the pass is that composite
  above the identity.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard BlackEmb)

namespace Choices

variable (C : Choices) {A B : FiniteNet} (D : Defect A B)

/-- The swap, whiskered by a defect and read on the fused vacuum sector, is the adjoint of the
element of the swap acting through the identity defect. -/
theorem swapWhiskerLeft_transfer
    {e : (⟨B, B, _, _, C.op.leftUnit (Defect.identity B)⟩ : SectorObj) ≅
      ⟨B, B, _, _, C.op.rightUnit (Defect.identity B)⟩}
    (he : C.IsSwapMap B (SectorHom.toCLM e.hom))
    (heu : SectorObj.upperFunctor.map e.hom =
      𝟙 (⟨B, B, C.op.comp (Defect.identity B) (Defect.identity B)⟩ : DefectObj))
    {s : (B.net.alg standard.leftPart.oriented).Elements} (hs : C.IsSwapElement B s)
    {s' : (B.net.alg standard.rightPart.oriented).Elements}
    (hs' : ∀ (i : Interval.Emb standard.leftPart.oriented standard.oriented)
      (i' : Interval.Emb standard.rightPart.oriented standard.oriented),
      (∀ t, (i t : ℝ) = t) → (∀ t, (i' t : ℝ) = t) → B.net.map i' s' = B.net.map i s)
    {S : (C.op.whiskerLeft D (C.op.leftUnit (Defect.identity B))).sector.space →L[ℂ]
      (C.op.whiskerLeft D (C.op.rightUnit (Defect.identity B))).sector.space}
    (hS : IsHorizontalValue (C.op.leftFusion D (C.op.leftUnit (Defect.identity B)))
      (C.op.leftFusion D (C.op.rightUnit (Defect.identity B)))
      (SectorHom.id ⟨A, B, D, D, C.op.vacuum D⟩) e.hom S)
    {T₂ T₃} (hT₂ : IsFusionTransfer (C.op.leftFusion D (C.op.leftUnit (Defect.identity B)))
      (C.presentation D (Defect.identity B)) (LinearIsometryEquiv.refl ℂ _)
      (C.leftVacuumTwist (Defect.identity B)) T₂)
    (hT₃ : IsFusionTransfer (C.op.leftFusion D (C.op.rightUnit (Defect.identity B)))
      (C.presentation D (Defect.identity B)) (LinearIsometryEquiv.refl ℂ _)
      (C.rightVacuumTwist (Defect.identity B)) T₃) (X) :
    T₃ (S X) = (C.op.vacuum (C.op.comp D (Defect.identity B))).sector.upper _ isUpper_standard
      ((C.op.fusion D (Defect.identity B)).right standard (star s')) (T₂ X) := by
  let p := C.presentation D (Defect.identity B)
  let V₂ := (C.op.vacuum (Defect.identity B)).sector
  let L := (C.op.vacuum (C.op.comp D (Defect.identity B))).sector.upper _ isUpper_standard
    ((C.op.fusion D (Defect.identity B)).right standard (star s'))
  let r₂ := C.op.leftFusion D (C.op.leftUnit (Defect.identity B))
  let r₃ := C.op.leftFusion D (C.op.rightUnit (Defect.identity B))
  let i : Interval.Emb standard.leftPart.oriented standard.oriented :=
    Interval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  let i' : Interval.Emb standard.rightPart.oriented standard.oriented :=
    Interval.Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))
  -- the swap between the twists
  have key : ∀ v, SectorHom.toCLM e.hom (C.leftVacuumTwist (Defect.identity B) v) =
      C.rightVacuumTwist (Defect.identity B)
        (V₂.upper _ BiInterval.isUpper_rightPart (star s') v) := by
    intro v
    obtain ⟨w, rfl⟩ := (C.op.vacuumIso (Defect.identity B)).surjective v
    have h₁ : V₂.upper _ BiInterval.isUpper_rightPart (star s')
        (C.op.vacuumIso (Defect.identity B) w) = C.op.vacuumIso (Defect.identity B)
          ((C.op.standard (Defect.identity B)).rep (star (B.net.map i s)) w) := by
      refine Eq.trans ?_ ((C.op.isBimoduleUnitary_vacuumIso (Defect.identity B)).1 _ w).symm
      refine DFunLike.congr_fun ((V₂.upper_incl BiInterval.isUpper_rightPart
        isUpper_standard (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl (star s')).symm.trans
          (congrArg (V₂.upper _ isUpper_standard) ?_)) _
      rw [← hs' i i' (fun _ => rfl) fun _ => rfl]
      refine Eq.trans ?_ (B.net.map_star i' s')
      exact B.net.map_congr (fun t => by
        show standard.sign * (standard.rightPart.sign * (t : ℝ)) = (i' t : ℝ)
        rw [show standard.sign = 1 from if_pos rfl,
          show standard.rightPart.sign = 1 from if_pos rfl, one_mul, one_mul]
        rfl) (star s')
    rw [h₁]
    show SectorHom.toCLM e.hom (C.leftTwist _ ((C.op.vacuumIso _).symm (C.op.vacuumIso _ w))) =
      C.rightTwist _ ((C.op.vacuumIso _).symm (C.op.vacuumIso _ _))
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    exact he i (fun _ => rfl) s hs w
  obtain ⟨-, h₂, -, -⟩ := p.isHorizontalFusionUnitary.halves
  obtain ⟨W₀, vS⟩ := hS
  have hsrc : SectorHom.src e.hom = NetIso.id B.net := congrArg DefectHom.src heu
  rw [hsrc] at vS
  obtain rfl := vS.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  let Q : p.product.toBimodule.space →L[ℂ]
      (C.op.whiskerLeft D (C.op.leftUnit (Defect.identity B))).sector.space :=
    (p.iso.trans T₂.symm).toContinuousLinearEquiv
  have main : ((T₃.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L S) ∘L Q =
      (L ∘L (T₂.toContinuousLinearEquiv : _ →L[ℂ] _)) ∘L Q :=
    p.product.ext_tmul fun η x => by
      show T₃ (S (T₂.symm (p.iso (p.product.tmul η x)))) =
        L (T₂ (T₂.symm (p.iso (p.product.tmul η x))))
      rw [T₂.apply_symm_apply, ← hT₂ η η x (fun _ => rfl), T₂.symm_apply_apply]
      have e₁ : S (r₂.iso (r₂.product.tmul η (C.leftVacuumTwist (Defect.identity B) x))) =
          r₃.iso (r₃.product.tmul η (C.rightVacuumTwist (Defect.identity B)
            (V₂.upper _ BiInterval.isUpper_rightPart (star s') x))) :=
        ((r₃.iso.apply_symm_apply _).symm.trans (congrArg r₃.iso (vS.map_tmul η η
          (C.leftVacuumTwist (Defect.identity B) x) fun _ => rfl))).trans
            (congrArg (fun q => r₃.iso (r₃.product.tmul η q)) (key x))
      show T₃ (S (r₂.iso (r₂.product.tmul η _))) = L (T₂ (r₂.iso (r₂.product.tmul η _)))
      rw [e₁, show T₂ (r₂.iso (r₂.product.tmul η (C.leftVacuumTwist (Defect.identity B) x))) =
        p.iso (p.product.tmul η x) from hT₂ η η x fun _ => rfl]
      exact (hT₃ η η _ fun _ => rfl).trans
        ((congrArg p.iso (h₂ (star s') η x)).symm.trans (p.iso.apply_symm_apply _))
  obtain ⟨w, rfl⟩ := (p.iso.trans T₂.symm).surjective X
  exact DFunLike.congr_fun main w

/-- **At an upper right identity the right pass is made of a flip, a swap and an expansion**: the
composite of the three carries the twisted vectors of the pass as the pass does. -/
theorem flip_swap_expansionRight
    {e : (⟨B, B, _, _, C.op.leftUnit (Defect.identity B)⟩ : SectorObj) ≅
      ⟨B, B, _, _, C.op.rightUnit (Defect.identity B)⟩}
    (he : C.IsSwapMap B (SectorHom.toCLM e.hom))
    (heu : SectorObj.upperFunctor.map e.hom =
      𝟙 (⟨B, B, C.op.comp (Defect.identity B) (Defect.identity B)⟩ : DefectObj))
    {W : (C.op.whiskerRight (C.op.rightUnit D) (Defect.identity B)).sector.space →L[ℂ]
      (C.op.whiskerLeft D (C.op.leftUnit (Defect.identity B))).sector.space}
    (hW : IsFlipMap C.gap (C.presentation D (Defect.identity B))
      (C.rightVacuumTwist D) (C.leftVacuumTwist (Defect.identity B)) W)
    {S : (C.op.whiskerLeft D (C.op.leftUnit (Defect.identity B))).sector.space →L[ℂ]
      (C.op.whiskerLeft D (C.op.rightUnit (Defect.identity B))).sector.space}
    (hS : IsHorizontalValue (C.op.leftFusion D (C.op.leftUnit (Defect.identity B)))
      (C.op.leftFusion D (C.op.rightUnit (Defect.identity B)))
      (SectorHom.id ⟨A, B, D, D, C.op.vacuum D⟩) e.hom S)
    {I : (C.op.whiskerLeft D (C.op.rightUnit (Defect.identity B))).sector.space →L[ℂ]
      (C.op.rightUnit (C.op.comp D (Defect.identity B))).sector.space}
    (hI : IsRightIdentityExpansion (C.presentation D (Defect.identity B))
      (C.rightVacuumTwist (Defect.identity B))
      (C.rightVacuumTwist (C.op.comp D (Defect.identity B))) I)
    {v : (C.op.standard (C.op.comp D (Defect.identity B))).space ≃ₗᵢ[ℂ]
      (C.op.rightUnit D).sector.space}
    (hv : IsRightExpandedTwist C.op (C.rightGapUnit B) (C.presentation D (Defect.identity B))
      (C.rightPassTwist D) v)
    {Q : (C.op.rightUnit D).sector.space ≃ₗᵢ[ℂ]
      (C.op.whiskerRight (C.op.rightUnit D) (Defect.identity B)).sector.space}
    (hQ : IsSecondUnit (X := (C.op.rightUnit D).sector.firstBimodule)
      (Y := (C.op.vacuum (Defect.identity B)).sector.secondBimodule) (C.rightGapUnit B)
      (C.op.rightFusion (C.op.rightUnit D) (Defect.identity B)).product
      (C.op.rightFusion (C.op.rightUnit D) (Defect.identity B)).iso Q) (z) :
    I (S (W (Q (v z)))) = C.rightPassTwist (C.op.comp D (Defect.identity B)) z := by
  let F := C.op.comp D (Defect.identity B)
  let φ := C.op.fusion D (Defect.identity B)
  let V := (C.op.vacuum F).sector
  let HD := (C.op.vacuum D).sector
  let up := V.upper _ isUpper_standard
  let p := C.presentation D (Defect.identity B)
  have hid := C.rightConversion.collapse_id
  obtain ⟨α, hα, -, -⟩ := C.isRightPassTwist D
  obtain ⟨s, hs, -⟩ := C.existsUnique_swapElement B
  obtain ⟨s', u, hu, hss, hsu⟩ := C.exists_swapElementRight hs
  obtain ⟨Qp, hQp, hvz⟩ := hv
  obtain ⟨Fl, T₁, T₂, hFl, hT₁, hT₂, hWv⟩ := hW
  have hb := C.isRightTwist_rightVacuumTwist (Defect.identity B)
  obtain ⟨T₃, hT₃⟩ := exists_fusionTransfer
    (C.op.leftFusion D (C.op.rightUnit (Defect.identity B))) p
    (a := LinearIsometryEquiv.refl ℂ (C.op.vacuum D).sector.space) (fun _ _ => rfl) hb.comp_left
  obtain ⟨η, hη⟩ : ∃ η, C.op.vacuumIso F z = Qp (C.op.vacuumIso D η) :=
    ⟨(C.op.vacuumIso D).symm (Qp.symm (C.op.vacuumIso F z)),
      ((congrArg Qp ((C.op.vacuumIso D).apply_symm_apply _)).trans (Qp.apply_symm_apply _)).symm⟩
  -- the intervals
  obtain ⟨⟨hcs, hcd, -⟩, ηc, hηc, hctr, -⟩ := C.rightConversion.isGapCollapse_collapse
  have hcm : StrictMono C.rightConversion.collapse := strictMono_of_deriv_pos hcd
  have hδ := C.gap.margin_pos
  have hδ' := C.gap.margin_lt
  have hg₁ := C.gap.gap_lo
  have hg₂ := C.gap.gap_hi
  have hK₁ : 0 < C.rightConversion.mirrorInterval.lo := neg_pos.2 C.rightConversion.hi_lt_zero
  have hK₂ : C.rightConversion.mirrorInterval.hi < 1 := neg_lt.1 C.rightConversion.neg_one_lt
  obtain ⟨b, hb₀, hb₁⟩ := exists_between (lt_min hK₁ hδ)
  obtain ⟨hbK, hbδ⟩ := lt_min_iff.1 hb₁
  let J : Interval := ⟨b, 1, by linarith⟩
  have hmem : ∀ t : ℝ, -(1 / 3) ≤ t → t ≤ 1 →
      -C.rightConversion.collapse (-t - 2 / 3) ∈ J.carrier := fun t h₁ h₂ => by
    have e₁ := hcm.monotone (show -t - 2 / 3 ≤ -(1 / 3) by linarith)
    have e₂ := hcm.monotone (show -(5 / 3) ≤ -t - 2 / 3 by linarith)
    rw [show C.rightConversion.collapse (-(1 / 3)) = -(1 / 3) from hid _ (by norm_num)] at e₁
    rw [hctr _ (by linarith)] at e₂
    exact ⟨show b ≤ _ by linarith, show _ ≤ (1 : ℝ) by linarith⟩
  have hd : ∀ t, deriv (fun t => -C.rightConversion.collapse (-t - 2 / 3)) t ≠ 0 := fun t => by
    have h := ((hcs.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).neg).sub_const (2 / 3))).neg
    rw [show deriv (fun t => -C.rightConversion.collapse (-t - 2 / 3)) t = _ from h.deriv]
    have := hcd (-t - 2 / 3)
    simp only [Pi.neg_apply, id_eq] at *
    nlinarith
  have hc' := (hcs.comp (contDiff_id.neg.sub (contDiff_const (c := (2 / 3 : ℝ))))).neg
  let eA₂ : Interval.Emb C.rightConversion.mirrorInterval J :=
    Interval.Emb.ofFun (fun t => -C.rightConversion.collapse (-t - 2 / 3)) hc' (fun t _ => hd t)
      fun t ht => hmem t (by linarith [ht.1]) (by linarith [ht.2])
  let eS : Interval.Emb standard.rightPart.oriented J :=
    Interval.Emb.ofFun (fun t => -C.rightConversion.collapse (-t - 2 / 3)) hc' (fun t _ => hd t)
      fun t ht => hmem t ht.1 ht.2
  let eA : Interval.Emb C.rightConversion.mirrorInterval J :=
    Interval.Emb.incl (J := J) hbK.le hK₂.le
  let eU : Interval.Emb C.gap.gap J := Interval.Emb.shift (J := J) (1 / 3)
    (show b ≤ _ by linarith) (show _ ≤ (1 : ℝ) by linarith)
  let wJ : BlackEmb J standard :=
    ⟨Interval.Emb.incl (show (-1 : ℝ) ≤ b by linarith) (le_refl (1 : ℝ)),
      fun t => lt_of_lt_of_le hb₀ t.2.1⟩
  let j : BlackEmb C.rightConversion.mirrorInterval standard := wJ.comp eA
  let g₀ : BlackEmb C.gap.gap standard := wJ.comp eU
  have hwp : wJ.IsPreserving := iff_of_true (fun _ _ h => h) rfl
  let w : NormalStarAlgHom (B.net.alg J).alg (D.net.alg standard).alg :=
    (D.net.black_oriented wJ).toNormalStarAlgHom hwp
  obtain ⟨σ, hσ, hσ'⟩ := α.exists_inverse hα.1
  have hσα : ∀ n, σ (α n) = n := fun n => congr_elements n hσ
  have hασ : ∀ n, α (σ n) = n := fun n => congr_elements n hσ'
  -- what the identity defect is after the collapse
  have hright : ∀ y, α (φ.right standard y) = w (B.net.map eS y) := fun y => by
    refine (hα.2.2 y).trans ?_
    refine Eq.trans ?_ (D.net.black_comp wJ eS y)
    refine congrArg (fun g => D.net.black g y) (BlackEmb.ext (funext fun t => Subtype.ext ?_))
    show -C.rightConversion.collapse (-(standard.rightPart.sign * (t : ℝ) + (unitGap : ℝ))) =
      -C.rightConversion.collapse (-(t : ℝ) - 2 / 3)
    rw [show standard.rightPart.sign = 1 from if_pos rfl, one_mul, coe_unitGap]
    ring_nf
  let a := C.rightImplementer B
  have hsu' := hsu (show (-1 : ℝ) ≤ b by linarith) (le_refl (1 : ℝ)) eA₂ eA eU eS (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have hα₂ : α (F.net.black j (star a)) = w (star (B.net.map eA₂ a)) := by
    rw [show F.net.black j (star a) = φ.right standard
      ((Defect.identity B).net.black (FusionAxioms.inRightPart j) (star a)) from
        FusionAxioms.black_eq φ j _, hright, ← B.net.map_star]
    refine congrArg w ?_
    show B.net.map eS (B.net.map _ (star a)) = _
    refine B.net.map_map_eq eS _ eA₂ (fun t => ?_) _
    show -C.rightConversion.collapse (-(standard.rightPart.sign * (t : ℝ)) - 2 / 3) =
      -C.rightConversion.collapse (-(t : ℝ) - 2 / 3)
    rw [show standard.rightPart.sign = 1 from if_pos rfl, one_mul]
  have hαj : D.net.black j (star a) = w (star (B.net.map eA a)) := by
    show _ = D.net.black wJ (star (B.net.map eA a))
    rw [← B.net.map_star, ← D.net.black_comp]
  have hαU : D.net.black g₀ u = w (B.net.map eU u) := D.net.black_comp wJ eU u
  -- the flip
  let m₂ := σ (D.net.black g₀ u)
  obtain ⟨γ, hγ, hγm⟩ := exists_middleRep_mirroredCollapse hid hα V
    (IsFlipOperator.gap_bounds C.gap).2.2.2 g₀ fun _ => rfl
  have eFl : Fl = up m₂ := by
    obtain ⟨γ', u', hγ', hu', rfl⟩ := hFl
    obtain ⟨g₁, g₂, g₃, g₄⟩ := IsFlipOperator.gap_bounds C.gap
    rw [middleRep_eq B.isConformal g₁ g₂ g₃ g₄ hγ' hγ, hu'.eq hu]
    exact hγm u m₂ (hασ _)
  let m := σ (D.net.black j (star a))
  -- the three elements
  have hUu : B.net.map eU u ∈ unitary (B.net.alg J).Elements :=
    map_mem_unitary _ eU (fun x y h => show (x : ℝ) + 1 / 3 < y + 1 / 3 by
      linarith [show (x : ℝ) < y from h]) hu.mem_unitary
  have hAa : B.net.map eA a ∈ unitary (B.net.alg J).Elements :=
    map_mem_unitary _ eA (fun _ _ h => h) (C.isRightImplementer B).mem_unitary
  have heq : φ.right standard (star s') * m₂ * m = F.net.black j (star a) := by
    have h : α (φ.right standard (star s') * m₂ * m) = α (F.net.black j (star a)) := by
      refine Eq.trans ?_ hα₂.symm
      show α.toStarAlgHom _ = _
      rw [map_mul, map_mul]
      refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) ((hright _).trans (congrArg w
        (B.net.map_star eS s'))) ((hασ _).trans hαU)) ((hασ _).trans hαj)).trans ?_
      show w.toStarAlgHom _ * w.toStarAlgHom _ * w.toStarAlgHom _ = w.toStarAlgHom _
      rw [← map_mul, ← map_mul, hsu']
      refine congrArg w ?_
      simp only [star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star (B.net.map eU u)), Unitary.star_mul_self_of_mem hUu, one_mul,
        Unitary.mul_star_self_of_mem hAa, mul_one]
    exact (hσα _).symm.trans ((congrArg σ h).trans (hσα _))
  -- the twists
  have hvI : ∀ {E : Defect A B} n y, C.op.vacuumIso E ((C.op.standard E).rep n y) =
      (C.op.vacuum E).sector.upper _ isUpper_standard n (C.op.vacuumIso E y) := fun {E} n y =>
    (C.op.isBimoduleUnitary_vacuumIso E).1 n y
  have hpass : ∀ (E : Defect A B) (y), C.rightPassTwist E y = C.rightVacuumTwist E
      ((C.op.vacuum E).sector.upper _ isUpper_standard (E.net.black j (star a))
        (C.op.vacuumIso E y)) := fun E y => by
    refine (C.rightPassTwist_eq E j (fun _ => rfl) y).trans ?_
    show C.rightTwist E _ = C.rightTwist E ((C.op.vacuumIso E).symm _)
    rw [← hvI, LinearIsometryEquiv.symm_apply_apply]
  -- the transfer of the quasi-identity
  have hbr : ∀ n y, C.rightVacuumTwist D ((HD.firstBimodule.right n).unop y) =
      ((C.op.rightUnit D).sector.firstBimodule.right n).unop (C.rightVacuumTwist D y) :=
    (C.isRightTwist_rightVacuumTwist D).comp_right fun _ hy => C.gap.right_translation hy
  have hT₁Q : ∀ y, T₁ (Q (C.rightVacuumTwist D y)) = Qp y := fun y =>
    DFunLike.congr_fun (StandardForm.ext_boundedRange (T := C.op.middle B) (X := HD.firstBimodule)
      (A := ((C.rightVacuumTwist D).trans
        (Q.trans T₁)).toContinuousLinearEquiv.toContinuousLinearMap)
      (B := Qp.toContinuousLinearEquiv.toContinuousLinearMap) fun ζ x => by
        obtain ⟨ξ, hξ⟩ := exists_boundedVector_transfer hbr ζ
        show T₁ (Q (C.rightVacuumTwist D (ζ.1 x))) = Qp (ζ.1 x)
        exact ((congrArg (fun q => T₁ (Q q)) (hξ x).symm).trans (congrArg T₁ (hQ ξ x))).trans
          ((hT₁ ζ ξ _ hξ).trans (hQp ζ x).symm)) y
  have hQm : ∀ y, Qp (HD.upper _ isUpper_standard (D.net.black j (star a)) y) = up m (Qp y) :=
    fun y => by
    rw [← hασ (D.net.black j (star a))]
    exact (rightQuasiIdentity_intertwines C.rightConversion.isGapCollapse_collapse
      C.rightConversion.isGapCollapse_collapse hid hid (C.isGapUnitRight B) (H := HD) (C := p) hQp
      hα hα).1 m y
  rw [hvz z η hη, hpass D η, hI.eq_transfer hT₃,
    C.swapWhiskerLeft_transfer D he heu hs hss hS hT₂ hT₃, hWv, eFl, hT₁Q, hQm, ← hη, hpass F z]
  refine congrArg (C.rightVacuumTwist F) ?_
  show up (φ.right standard (star s')) (up m₂ (up m (C.op.vacuumIso F z))) =
    up (F.net.black j (star a)) (C.op.vacuumIso F z)
  rw [← heq, map_mul, map_mul]
  rfl

/-- **The right identity pass at an upper right identity is a flip, a swap and an expansion above
the identity.** -/
theorem rightPass_eq_flip_swap_expansion
    {e : (⟨B, B, _, _, C.op.leftUnit (Defect.identity B)⟩ : SectorObj) ≅
      ⟨B, B, _, _, C.op.rightUnit (Defect.identity B)⟩}
    (he : C.IsSwapMap B (SectorHom.toCLM e.hom))
    (heu : SectorObj.upperFunctor.map e.hom =
      𝟙 (⟨B, B, C.op.comp (Defect.identity B) (Defect.identity B)⟩ : DefectObj))
    {W : (C.op.whiskerRight (C.op.rightUnit D) (Defect.identity B)).sector.space →L[ℂ]
      (C.op.whiskerLeft D (C.op.leftUnit (Defect.identity B))).sector.space}
    (hW : IsFlipMap C.gap (C.presentation D (Defect.identity B))
      (C.rightVacuumTwist D) (C.leftVacuumTwist (Defect.identity B)) W)
    {S : (C.op.whiskerLeft D (C.op.leftUnit (Defect.identity B))).sector.space →L[ℂ]
      (C.op.whiskerLeft D (C.op.rightUnit (Defect.identity B))).sector.space}
    (hS : IsHorizontalValue (C.op.leftFusion D (C.op.leftUnit (Defect.identity B)))
      (C.op.leftFusion D (C.op.rightUnit (Defect.identity B)))
      (SectorHom.id ⟨A, B, D, D, C.op.vacuum D⟩) e.hom S)
    {I : (C.op.whiskerLeft D (C.op.rightUnit (Defect.identity B))).sector.space →L[ℂ]
      (C.op.rightUnit (C.op.comp D (Defect.identity B))).sector.space}
    (hI : IsRightIdentityExpansion (C.presentation D (Defect.identity B))
      (C.rightVacuumTwist (Defect.identity B))
      (C.rightVacuumTwist (C.op.comp D (Defect.identity B))) I)
    (k : SectorHom
      ⟨A, B, _, _, C.op.whiskerRight (C.op.rightUnit D) (Defect.identity B)⟩
      ⟨A, B, _, _, C.op.rightUnit (C.op.comp D (Defect.identity B))⟩)
    (hkl : ∀ x, k.lower.hom standard x = x) (hk : ∀ X, k.toCLM X = I (S (W X)))
    {T : (C.op.vertical (C.op.whiskerRight (C.op.rightUnit D) (Defect.identity B))
        (C.op.rightUnit D)).sector.space →L[ℂ]
      (C.op.vertical (C.op.rightUnit (C.op.comp D (Defect.identity B)))
        (C.op.rightUnit D)).sector.space}
    (hT : C.op.IsVerticalValue k
      (SectorHom.id ⟨A, B, C.op.comp D (Defect.identity B), D, C.op.rightUnit D⟩) T)
    {P : (⟨A, B, C.op.comp (C.op.comp D (Defect.identity B)) (Defect.identity B), D,
        C.op.vertical (C.op.whiskerRight (C.op.rightUnit D) (Defect.identity B))
          (C.op.rightUnit D)⟩ : SectorObj) ≅
      ⟨A, B, C.op.comp (C.op.comp D (Defect.identity B)) (Defect.identity B), D,
        C.op.vertical (C.op.rightUnit (C.op.comp D (Defect.identity B))) (C.op.rightUnit D)⟩}
    (hP : IsRightPassIso C.op (C.op.rightUnit D) (C.rightGapUnit B)
      (C.presentation D (Defect.identity B)) (C.rightPassTwist (C.op.comp D (Defect.identity B)))
      (C.rightPassTwist D) P) : SectorHom.toCLM P.hom = T := by
  obtain ⟨-, -, v, P', hv, hP', hPz⟩ := hP
  let S' := C.op.standard (C.op.comp D (Defect.identity B))
  let X' := (C.op.rightUnit (C.op.comp D (Defect.identity B))).sector.toBimodule
  obtain ⟨α', -, -, hu⟩ := C.isRightPassTwist (C.op.comp D (Defect.identity B))
  obtain ⟨α, hα, hl, hr⟩ := C.isRightPassTwist D
  obtain ⟨v', hv', hvl, -⟩ := exists_isRightExpandedTwist C.rightConversion.collapse_id
    C.rightConversion.collapse_id (C.isGapUnitRight B) (C.presentation D (Defect.identity B)) hα
    hα hr hl
  obtain rfl := hv.unique hv'
  obtain ⟨Q, Υ₁, Υ₂, hQ, hP''⟩ := hP'
  have hP₀ : IsRightPass C.op (C.op.rightUnit D) (C.rightGapUnit B)
      (C.rightPassTwist (C.op.comp D (Defect.identity B))) v P' := ⟨Q, Υ₁, Υ₂, hQ, hP''⟩
  have hflip := C.flip_swap_expansionRight D he heu hW hS hI hv hQ
  obtain ⟨W₀, vT⟩ := hT
  obtain rfl := vT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  let f := C.op.verticalFusion (C.op.whiskerRight (C.op.rightUnit D) (Defect.identity B))
    (C.op.rightUnit D)
  let g := C.op.verticalFusion (C.op.rightUnit (C.op.comp D (Defect.identity B))) (C.op.rightUnit D)
  let R : f.product.toBimodule.space →L[ℂ]
      (C.op.vertical (C.op.whiskerRight (C.op.rightUnit D) (Defect.identity B))
        (C.op.rightUnit D)).sector.space := f.iso.toContinuousLinearEquiv
  have main : SectorHom.toCLM P.hom ∘L R = T ∘L R := f.product.ext_tmul fun ξ y => by
    let n := S'.boundedVectorsComp (X' := X') k.toCLM (fun m => ContinuousLinearMap.ext fun z =>
      (DFunLike.congr_fun (k.comm_right m) z).trans
        (congrArg (fun m' => (X'.right m').unop (k.toCLM z)) (hkl m))) ξ
    show SectorHom.toCLM P.hom (f.iso (f.product.tmul ξ y)) = T (f.iso (f.product.tmul ξ y))
    rw [hPz]
    refine (hP₀.apply_rightUnit hu hvl hQ ξ n (fun w => ?_) y).trans ?_
    · show k.toCLM (ξ.1 w) = _
      refine Eq.trans ?_ (hflip _)
      refine (hk _).trans (congrArg (fun q => I (S (W q))) ?_)
      exact (Q.apply_symm_apply _).symm.trans (congrArg Q (v.apply_symm_apply _)).symm
    · exact (congrArg g.iso (vT.map_tmul ξ n y fun _ => rfl)).symm.trans (g.iso.apply_symm_apply _)
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := f.iso.surjective z
  exact DFunLike.congr_fun main w

end Choices

end FieldTheoryResults.ConformalNets

end
