import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.ConformalNet.Dual.TwistedCalculus
import Canon.Lemmas.ConformalNet.Dual.DefectIsoTransport
import Canon.Lemmas.ConformalNet.Dual.TriangleSector
import Canon.Lemmas.ConformalNet.Dual.UnitFusion
import Canon.Lemmas.ConformalNet.IdentitySectorUnique

/-!
# Identity sectors are invertible

An identity sector of a defect is the standard space of the algebra of the upper half, on which
the algebra of the fusion with the identity defect acts through an isomorphism that collapses the
gap. So its turned sector is an inverse. Likewise a vacuum sector read above through an
isomorphism of defects is invertible and is a unit for the fusion with a sector read below
through it.

## Main results

* `ConformalNet.Sector.IsLeftIdentity.isInvertible`,
  `ConformalNet.Sector.IsRightIdentity.isInvertible`: identity sectors.
* `ConformalNet.Sector.IsLeftIdentity.exists_twisted`,
  `ConformalNet.Sector.IsRightIdentity.exists_twisted`: their form.
* `ConformalNet.Sector.isVerticalFusion_congr_vacuum`,
  `ConformalNet.Sector.isVerticalFusion_vacuum_congrUpper`,
  `ConformalNet.Sector.IsVacuum.isInvertible_congrUpper`: vacuum sectors read through an
  isomorphism.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval
open scoped NNReal

variable {A B : Net}

namespace Sector

variable {D F : BicolouredNet A B}

/-- A sector that is a standard space twisted by isomorphisms above and below is invertible, when
both defects have vacuum sectors. -/
theorem isInvertible_of_isTwistedStandard {D E : BicolouredNet A B} {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K}
    {L : Sector D E} {S : StandardForm N} {α : NormalStarAlgHom (D.alg standard).alg N}
    {β : NormalStarAlgHom (E.alg standard).alg N} (hα : Function.Bijective α.toStarAlgHom)
    (hβ : Function.Bijective β.toStarAlgHom) (hL : L.toBimodule.IsTwistedStandard S α β)
    {V : Sector D D} (hV : V.IsVacuum) {W : Sector E E} (hW : W.IsVacuum) : L.IsInvertible := by
  obtain ⟨j, hj⟩ := exists_conjugation L.space
  have key (a b : L.space →L[ℂ] L.space) (h : b = star a) (v : L.space) :
      VonNeumannAlgebra.transpose j a (j v) = j (b v) := by
    subst h
    exact congrArg (fun w : L.space => j (star a w)) (hj v)
  have hK : (L.turned hj).toBimodule.IsTwistedStandard S β α := by
    rw [turned_toBimodule]
    refine hL.conjugate (by exact j) (fun y v => ?_) (fun x v => ?_)
    · have h := congrArg MulOpposite.unop (map_star L.toBimodule.right y)
      exact key (L.toBimodule.right y).unop _ h v
    · have h := map_star L.toBimodule.left x
      exact key (L.toBimodule.left x) _ h v
  obtain ⟨S₁, R₁, h₁⟩ := hL.exists_fusion hβ hK
  obtain ⟨S₂, R₂, h₂⟩ := hK.exists_fusion hα hL
  obtain ⟨T₁, hT₁⟩ := hV
  obtain ⟨T₂, hT₂⟩ := hW
  exact ⟨L.turned hj, V, W,
    ⟨⟨S₁, R₁, h₁.isUnitarilyEquivalent_standard hα T₁ hT₁⟩, T₁, hT₁⟩,
    ⟨S₂, R₂, h₂.isUnitarilyEquivalent_standard hβ T₂ hT₂⟩, T₂, hT₂⟩

/-- A padded defect has a vacuum sector when the defect has one and a collapse exists. -/
theorem IsVacuum.exists_isVacuum_padded {H : Sector D D} (hH : H.IsVacuum) {a b : ℝ≥0} {c : ℝ → ℝ}
    (hc : IsPadCollapse a b c) : ∃ V : Sector (D.padded a b) (D.padded a b), V.IsVacuum := by
  obtain ⟨V, U, -, -, -, hu, hd, -⟩ := exists_collapsed_both hH hc hc
  obtain ⟨S, U₀, hl, hr⟩ := hH
  let α : NormalStarAlgHom ((D.padded a b).alg standard).alg (D.alg standard).alg :=
    (D.map_oriented hc.standardEmb).toNormalStarAlgHom rfl
  refine ⟨V, (?_ : V.toBimodule.IsTwistedStandard S α α).exists_standard (hc.bijective_map D)⟩
  exact ⟨U₀.trans U, fun x v => (congrArg U (hl (α x) v)).trans (hu x (U₀ v)),
    fun y v => (congrArg U (hr (α y) v)).trans (hd y (U₀ v))⟩

/-- A sector that is a vacuum sector of `D` below, and above, on the generators of a fusion `F`,
one read through a collapse after an isomorphism with the padded defect, is in every standard form
the standard space twisted by an isomorphism above, and `F` has a vacuum sector. -/
theorem exists_twisted_of_collapse {A' : Net} {P : BicolouredNet A A'} {Q : BicolouredNet A' B}
    {φ : BicolouredNet.Fusion P Q F} {L : Sector F D} {H : Sector D D} (hH : H.IsVacuum)
    (U : H.space ≃ₗᵢ[ℂ] L.space) {a b : ℝ≥0} {c : ℝ → ℝ} (hc : IsPadCollapse a b c)
    (κ : DefectIso F (D.padded a b))
    (hleft : ∀ x v, U (H.upper _ isUpper_standard
        (D.map hc.standardEmb (κ.hom _ (φ.left standard x))) v) =
      L.upper _ isUpper_standard (φ.left standard x) (U v))
    (hright : ∀ y v, U (H.upper _ isUpper_standard
        (D.map hc.standardEmb (κ.hom _ (φ.right standard y))) v) =
      L.upper _ isUpper_standard (φ.right standard y) (U v))
    (hlow : ∀ x v, U (H.lower _ isLower_standard_reverse x v) =
      L.lower _ isLower_standard_reverse x (U v)) (S : StandardForm (D.alg standard).alg) :
    (∃ ρ : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg,
      Function.Bijective ρ.toStarAlgHom ∧
        L.toBimodule.IsTwistedStandard S ρ (NormalStarAlgHom.id _)) ∧
      ∃ V : Sector F F, V.IsVacuum := by
  obtain ⟨V, hV⟩ := hH.exists_isVacuum_padded hc
  let α : NormalStarAlgHom ((D.padded a b).alg standard).alg (D.alg standard).alg :=
    (D.map_oriented hc.standardEmb).toNormalStarAlgHom rfl
  let ρ : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg := α.comp (κ.hom standard)
  have hρ : Function.Bijective ρ.toStarAlgHom := (hc.bijective_map D).comp (κ.bijective standard)
  obtain ⟨G, hG, hgen, hmem⟩ := generators_fusion φ standard
  have onG : ∀ z ∈ G, (U.toContinuousLinearEquiv : H.space →L[ℂ] L.space) ∘L
      H.upper _ isUpper_standard (ρ z) =
        L.upper _ isUpper_standard z ∘L (U.toContinuousLinearEquiv : H.space →L[ℂ] L.space) := by
    intro z hz
    ext v
    rcases hmem z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hleft x v
    · exact hright y v
  have hup : ∀ z v, U (H.upper _ isUpper_standard (ρ z) v) = L.upper _ isUpper_standard z (U v) :=
    fun z => DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators (Q := (F.alg standard).alg)
      hgen ((H.upper _ isUpper_standard).comp ρ.toStarAlgHom) (L.upper _ isUpper_standard)
      (isNormalMap_comp (φ := fun x => ρ.toStarAlgHom x) ρ.isNormal (H.upper_normal _ _))
      (L.upper_normal _ _) (U.toContinuousLinearEquiv : H.space →L[ℂ] L.space)
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, rfl, onG z hz, onG _ (hG z hz)⟩) z)
  refine ⟨⟨ρ, hρ, ?_⟩, _, hV.congr κ⟩
  obtain ⟨T, U₀, hl, hr⟩ := hH
  obtain ⟨W, hWl, -, hWr, -⟩ := S.exists_unitary T
  exact ⟨(W.trans U₀).trans U,
    fun z v => ((congrArg (fun w => U (U₀ w)) (hWl (ρ z) v)).trans
      (congrArg U (hl (ρ z) (W v)))).trans (hup z (U₀ (W v))),
    fun y v => ((congrArg (fun w => U (U₀ w)) (hWr y v)).trans
      (congrArg U (hr y (W v)))).trans (hlow (D.map standard.flip y) (U₀ (W v)))⟩

/-- A left identity sector is in every standard form the standard space twisted by an isomorphism
above, and its upper defect has a vacuum sector. -/
theorem IsLeftIdentity.exists_twisted (hA : A.IsConformal) (hD : D.IsDefect)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} {L : Sector F D}
    (h : L.IsLeftIdentity φ) (S : StandardForm (D.alg standard).alg) :
    (∃ ρ : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg,
      Function.Bijective ρ.toStarAlgHom ∧
        L.toBimodule.IsTwistedStandard S ρ (NormalStarAlgHom.id _)) ∧
      ∃ V : Sector F F, V.IsVacuum := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  let hc := isPadCollapse_of_isLeftCollapse hΦ
  obtain ⟨κ, hκ₁, hκ₂⟩ := φ.exists_iso hA (BicolouredNet.leftUnitFusion hA hD ⟨H, hH⟩)
  refine exists_twisted_of_collapse (φ := φ) hH U hc κ (fun x v => ?_) (fun y v => ?_) h₃ S
  · rw [← h₁ x v, hκ₁]
    refine congrArg (fun e => U (H.upper _ isUpper_standard e v))
      ((D.map_white hc.standardEmb standard.leftUnit x).symm.trans
        (congrArg (fun e => D.white e x) (WhiteEmb.ext (funext fun u => Subtype.ext ?_))))
    refine Eq.trans (congrArg Φ ?_) (hl u).symm
    show standard.leftPart.sign * (u : ℝ) + -(unitGap : ℝ) + 1 / 3 = (u : ℝ) - 1 / 3
    rw [show standard.leftPart.sign = (1 : ℝ) from rfl, coe_unitGap]
    ring
  · rw [← h₂ y v, hκ₂]
    exact congrArg (fun e => U (H.upper _ isUpper_standard e v))
      ((D.map_comp hc.standardEmb standard.rightIncl y).symm.trans
        (congrArg (fun e => D.map e y) (Emb.ext (funext fun u => Subtype.ext (hr u).symm))))

/-- A right identity sector is in every standard form the standard space twisted by an
isomorphism above, and its upper defect has a vacuum sector. -/
theorem IsRightIdentity.exists_twisted (hB : B.IsConformal) (hD : D.IsDefect)
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} {L : Sector F D}
    (h : L.IsRightIdentity φ) (S : StandardForm (D.alg standard).alg) :
    (∃ ρ : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg,
      Function.Bijective ρ.toStarAlgHom ∧
        L.toBimodule.IsTwistedStandard S ρ (NormalStarAlgHom.id _)) ∧
      ∃ V : Sector F F, V.IsVacuum := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  let hc := isPadCollapse_of_isRightCollapse hΦ
  obtain ⟨κ, hκ₁, hκ₂⟩ := φ.exists_iso hB (BicolouredNet.rightUnitFusion hB hD ⟨H, hH⟩)
  refine exists_twisted_of_collapse (φ := φ) hH U hc κ (fun x v => ?_) (fun y v => ?_) h₃ S
  · rw [← h₁ x v, hκ₁]
    exact congrArg (fun e => U (H.upper _ isUpper_standard e v))
      ((D.map_comp hc.standardEmb standard.leftIncl x).symm.trans
        (congrArg (fun e => D.map e x) (Emb.ext (funext fun u => Subtype.ext (hl u).symm))))
  · rw [← h₂ y v, hκ₂]
    refine congrArg (fun e => U (H.upper _ isUpper_standard e v))
      ((D.map_black hc.standardEmb standard.rightUnit y).symm.trans
        (congrArg (fun e => D.black e y) (BlackEmb.ext (funext fun u => Subtype.ext ?_))))
    refine Eq.trans (congrArg Φ ?_) (hr u).symm
    show standard.rightPart.sign * (u : ℝ) + (unitGap : ℝ) - 1 / 3 = (u : ℝ) + 1 / 3
    rw [show standard.rightPart.sign = (1 : ℝ) from rfl, coe_unitGap]
    ring

/-- **A left identity sector is invertible.** -/
theorem IsLeftIdentity.isInvertible (hA : A.IsConformal) (hD : D.IsDefect)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} {L : Sector F D}
    (h : L.IsLeftIdentity φ) : L.IsInvertible := by
  obtain ⟨W, hW⟩ : ∃ W : Sector D D, W.IsVacuum := by
    obtain ⟨-, -, H, -, -, -, hH, -⟩ := h
    exact ⟨H, hH⟩
  obtain ⟨⟨ρ, hρ, hL⟩, V, hV⟩ := h.exists_twisted hA hD hW.choose
  exact isInvertible_of_isTwistedStandard hρ Function.bijective_id hL hV hW

/-- **A right identity sector is invertible.** -/
theorem IsRightIdentity.isInvertible (hB : B.IsConformal) (hD : D.IsDefect)
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} {L : Sector F D}
    (h : L.IsRightIdentity φ) : L.IsInvertible := by
  obtain ⟨W, hW⟩ : ∃ W : Sector D D, W.IsVacuum := by
    obtain ⟨-, -, H, -, -, -, hH, -⟩ := h
    exact ⟨H, hH⟩
  obtain ⟨⟨ρ, hρ, hL⟩, V, hV⟩ := h.exists_twisted hB hD hW.choose
  exact isInvertible_of_isTwistedStandard hρ Function.bijective_id hL hV hW

variable {P Q : BicolouredNet A B}

/-- A vacuum sector read above through an isomorphism is a unit below a sector read below
through it. -/
theorem isVerticalFusion_congr_vacuum (α : DefectIso P Q) (U : Sector D Q)
    {V : Sector Q Q} (hV : V.IsVacuum) :
    IsVerticalFusion (U.congrLower α) (V.congrUpper α) U := by
  obtain ⟨T, W, hl, hr⟩ := hV
  let S := T.pullback (α.hom standard) (α.bijective standard)
  have hW : ∀ n v, W (S.rep n v) = (V.congrUpper α).toBimodule.left n (W v) :=
    fun n v => hl (α.hom standard n) v
  have hψ : ∀ q, α.hom standard (S.unitaryHomRight (Y := (V.congrUpper α).toBimodule) W hW q) = q :=
    fun q => T.right_injective <| MulOpposite.unop_injective <| ContinuousLinearMap.ext fun v =>
      W.injective ((S.right_unitaryHomRight (Y := (V.congrUpper α).toBimodule) W hW q v).trans
        (hr q v).symm)
  refine ⟨S, RelativeTensorProduct.ofUnitarySecond (S := S) (U.congrLower α).toBimodule
    (Y := (V.congrUpper α).toBimodule) W hW, LinearIsometryEquiv.refl ℂ U.space,
    fun x ξ => rfl, fun q ξ => congrArg (fun T : U.space →L[ℂ] U.space => T ξ) ?_⟩
  exact congrArg (U.lower _ isLower_standard_reverse)
    ((α.natural standard.flip _).trans (congrArg (Q.map standard.flip) (hψ q)))

/-- A vacuum sector read above through an isomorphism carries a sector above along it. -/
theorem isVerticalFusion_vacuum_congrUpper {E : BicolouredNet A B} (α : DefectIso P Q)
    (U : Sector Q E) {V : Sector Q Q} (hV : V.IsVacuum) :
    IsVerticalFusion (V.congrUpper α) U (U.congrUpper α) := by
  obtain ⟨T, W, hl, hr⟩ := hV
  have hψ : ∀ p, T.unitaryHom (X := (V.congrUpper α).toBimodule) W hr p = α.hom standard p :=
    fun p => T.rep_injective <| ContinuousLinearMap.ext fun v => W.injective
      ((T.rep_unitaryHom (X := (V.congrUpper α).toBimodule) W hr p v).trans
        (hl (α.hom standard p) v).symm)
  exact ⟨T, RelativeTensorProduct.ofUnitaryFirst (S := T) (X := (V.congrUpper α).toBimodule) W hr
      U.toBimodule,
    LinearIsometryEquiv.refl ℂ U.space, fun p ξ => congrArg (fun q => U.toBimodule.left q ξ) (hψ p),
    fun q ξ => rfl⟩

/-- A vacuum sector read above through an isomorphism is invertible. -/
theorem IsVacuum.isInvertible_congrUpper (α : DefectIso P Q) {V : Sector Q Q}
    (hV : V.IsVacuum) : (V.congrUpper α).IsInvertible := by
  refine isInvertible_of_isTwistedStandard (S := hV.choose) (β := NormalStarAlgHom.id _)
    (α.bijective standard) Function.bijective_id ?_ (hV.congr α) hV
  obtain ⟨W, hl, hr⟩ := hV.choose_spec
  exact ⟨W, fun x v => hl (α.hom standard x) v, hr⟩

end Sector

end ConformalNet
