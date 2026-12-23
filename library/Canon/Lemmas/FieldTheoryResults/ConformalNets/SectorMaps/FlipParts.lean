/-
The two sides of a flip, read on the fused vacuum sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.JunctionTwists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# The two sides of a flip

The right identity sector of a defect whiskered on the right, and the left identity sector of the
next defect whiskered on the left, are the fused vacuum sector with the gap collapsed inside the
first or inside the second defect. The transfers along twists of a gap shift show the three parts
of their upper halves there; their lower halves are that of the vacuum sector.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.firstPartRep`,
  `FieldTheoryResults.ConformalNets.Operations.secondPartRep`: the two parts on the fused vacuum sector.

## Main results

* `FieldTheoryResults.ConformalNets.GapShift.exists_junctionEmbs`: the embeddings of the parts.
* `FieldTheoryResults.ConformalNets.exists_rightUnitTransfer`,
  `FieldTheoryResults.ConformalNets.exists_leftUnitTransfer`: the two sides.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse Emb BlackEmb WhiteEmb)

namespace Operations

variable (O : Operations) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C)

/-- The continued upper part of the first defect on the vacuum sector of the composite. -/
def firstPartRep : (D.net.alg BiInterval.standard.leftPart).Elements →⋆ₐ[ℂ]
    ((O.vacuum (O.comp D E)).sector.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space) :=
  ((O.vacuum (O.comp D E)).sector.upper _ isUpper_standard).comp
    ((O.fusion D E).left BiInterval.standard).toStarAlgHom

/-- The continued upper part of the second defect on the vacuum sector of the composite. -/
def secondPartRep : (E.net.alg BiInterval.standard.rightPart).Elements →⋆ₐ[ℂ]
    ((O.vacuum (O.comp D E)).sector.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space) :=
  ((O.vacuum (O.comp D E)).sector.upper _ isUpper_standard).comp
    ((O.fusion D E).right BiInterval.standard).toStarAlgHom

/-- The first part acts normally. -/
theorem isNormalMap_firstPartRep : IsNormalMap fun x => O.firstPartRep D E x :=
  isNormalMap_comp (φ := fun x => ((O.fusion D E).left BiInterval.standard).toStarAlgHom x)
    ((O.fusion D E).left BiInterval.standard).isNormal (Sector.upper_normal _ _ isUpper_standard)

/-- The second part acts normally. -/
theorem isNormalMap_secondPartRep : IsNormalMap fun z => O.secondPartRep D E z :=
  isNormalMap_comp (φ := fun z => ((O.fusion D E).right BiInterval.standard).toStarAlgHom z)
    ((O.fusion D E).right BiInterval.standard).isNormal (Sector.upper_normal _ _ isUpper_standard)

/-- The two parts commute. -/
theorem commute_partRep (x : (D.net.alg BiInterval.standard.leftPart).Elements)
    (z : (E.net.alg BiInterval.standard.rightPart).Elements) :
    Commute (O.firstPartRep D E x) (O.secondPartRep D E z) :=
  Commute.map ((O.fusion D E).commute_left_right_standard x z)
    ((O.vacuum (O.comp D E)).sector.upper _ isUpper_standard)

end Operations

/-- **The embeddings of the parts** of the two collapses of a gap shift. -/
theorem GapShift.exists_junctionEmbs (G : GapShift) :
    ∃ (l : Emb standard.leftPart standard.leftPart)
      (q : BlackEmb standard.rightPart.leftPart.oriented standard.leftPart)
      (q' : WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart)
      (p : Emb standard.rightPart standard.rightPart),
      (∀ u, (l.toFun u : ℝ) = G.right ((u : ℝ) - 1 / 3)) ∧
        (∀ u, (q.toFun u : ℝ) = G.right ((u : ℝ) + 1 / 3)) ∧
        (∀ u, (q'.toFun u : ℝ) = G.left ((u : ℝ) - 1 / 3)) ∧
        ∀ u, (p.toFun u : ℝ) = G.left ((u : ℝ) + 1 / 3) := by
  let hR := G.isGapCollapse_right.1.mirror
  let hL := G.isGapCollapse_left.1
  have hmR : StrictMono G.right := fun x y h => by
    have := (isPadCollapse_of_isRightCollapse G.isRightCollapse).strictMono
      (add_lt_add_left h (1 / 3))
    simpa using this
  have hmL : StrictMono G.left := strictMono_of_deriv_pos G.isLeftCollapse.2.1
  have hr : ∀ s ≤ (2 / 3 : ℝ), G.right s ≤ 1 / 3 := fun s hs =>
    (hmR.monotone hs).trans (by rw [G.right_hi _ (by linarith [G.margin_pos])]; norm_num)
  have hl : ∀ s, -(2 / 3 : ℝ) ≤ s → -(1 / 3 : ℝ) ≤ G.left s := fun s hs =>
    le_trans (by rw [G.left_lo _ (by linarith [G.margin_pos])]; norm_num) (hmL.monotone hs)
  let f₁ : Emb standard.leftPart standard := hR.standardEmb.comp standard.leftIncl
  have e₁ : ∀ u, (f₁.toFun u : ℝ) = G.right ((u : ℝ) - 1 / 3) := fun u => by
    show -(-G.right (-(-(u : ℝ) + 1 / 3))) = _
    rw [neg_neg]
    congr 1
    ring
  let g₁ : BlackEmb standard.rightPart.leftPart.oriented standard :=
    (hR.standardEmb.compBlack standard.rightUnit).comp
      (Emb.incl (I := standard.rightPart.leftPart) (J := standard.rightPart) le_rfl
        (show (1 / 3 : ℝ) ≤ 1 by norm_num)).oriented
  have e₂ : ∀ u, (g₁.toFun u : ℝ) = G.right ((u : ℝ) + 1 / 3) := fun u => by
    show -(-G.right (-(-(1 * (1 * (1 * (u : ℝ))) + (2 / 3 : ℝ)) + 1 / 3))) = _
    rw [neg_neg]
    congr 1
    ring
  let g₂ : WhiteEmb standard.rightPart.leftPart.oriented standard :=
    (hL.standardEmb.compWhite standard.leftUnit).comp
      (Emb.incl (I := standard.rightPart.leftPart) (J := standard.leftPart)
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl).oriented
  have e₃ : ∀ u, (g₂.toFun u : ℝ) = G.left ((u : ℝ) - 1 / 3) := fun u => by
    show G.left (1 * (1 * (1 * (u : ℝ))) + -(2 / 3 : ℝ) + 1 / 3) = _
    congr 1
    ring
  let f₂ : Emb standard.rightPart standard := hL.standardEmb.comp standard.rightIncl
  have e₄ : ∀ u, (f₂.toFun u : ℝ) = G.left ((u : ℝ) + 1 / 3) := fun u => rfl
  refine ⟨⟨f₁.toEmb.corestrict standard.leftPart.toInterval ?_, f₁.eq_self_near⟩,
    ⟨g₁.toEmb.corestrict standard.leftPart.toInterval ?_, fun u => g₁.pos u⟩,
    ⟨g₂.toEmb.corestrict standard.rightPart.toInterval ?_, fun u => g₂.neg u⟩,
    ⟨f₂.toEmb.corestrict standard.rightPart.toInterval ?_, f₂.eq_self_near⟩, e₁, e₂, e₃, e₄⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨(f₁.toFun u).2.1, (e₁ u).trans_le (hr _ ?_)⟩
    linarith [show (u : ℝ) ≤ 1 / 3 from u.2.2]
  · rintro _ ⟨u, rfl⟩
    refine ⟨(g₁.toFun u).2.1, (e₂ u).trans_le (hr _ ?_)⟩
    linarith [show (u : ℝ) ≤ 1 / 3 from u.2.2]
  · rintro _ ⟨u, rfl⟩
    refine ⟨(hl _ ?_).trans_eq (e₃ u).symm, (g₂.toFun u).2.2⟩
    linarith [show -(1 / 3 : ℝ) ≤ (u : ℝ) from u.2.1]
  · rintro _ ⟨u, rfl⟩
    refine ⟨(hl _ ?_).trans_eq (e₄ u).symm, (f₂.toFun u).2.2⟩
    linarith [show -(1 / 3 : ℝ) ≤ (u : ℝ) from u.2.1]

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}

/-- **The first side of a flip.** The transfer of the right identity sector whiskered on the right
to the fused vacuum sector collapses the gap inside the first defect. -/
theorem exists_rightUnitTransfer (G : GapShift) (p : O.VacuumPresentation D E)
    {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hb : IsRightTwist O G.isGapCollapse_right b) :
    ∃ T : (O.whiskerRight (O.rightUnit D) E).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum (O.comp D E)).sector.space,
      IsFusionTransfer (O.rightFusion (O.rightUnit D) E) p b (LinearIsometryEquiv.refl ℂ _) T ∧
      (∀ (l : Emb standard.leftPart standard.leftPart),
        (∀ u, (l.toFun u : ℝ) = G.right ((u : ℝ) - 1 / 3)) → ∀ x,
          (T.toContinuousLinearEquiv :
              (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _) ∘L
            (O.whiskerRight (O.rightUnit D) E).sector.upper _ isUpper_standard
              ((O.fusion (O.comp D (Defect.identity B)) E).left standard
                ((O.fusion D (Defect.identity B)).left standard.leftPart x)) =
          O.firstPartRep D E (D.net.map l x) ∘L (T.toContinuousLinearEquiv :
              (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _)) ∧
      (∀ (q : BlackEmb standard.rightPart.leftPart.oriented standard.leftPart),
        (∀ u, (q.toFun u : ℝ) = G.right ((u : ℝ) + 1 / 3)) → ∀ m,
          (T.toContinuousLinearEquiv :
              (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _) ∘L
            (O.whiskerRight (O.rightUnit D) E).sector.upper _ isUpper_standard
              ((O.fusion (O.comp D (Defect.identity B)) E).left standard
                ((O.fusion D (Defect.identity B)).right standard.leftPart m)) =
          O.firstPartRep D E (D.net.black q m) ∘L (T.toContinuousLinearEquiv :
              (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _)) ∧
      (∀ z, (T.toContinuousLinearEquiv :
              (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _) ∘L
            (O.whiskerRight (O.rightUnit D) E).sector.upper _ isUpper_standard
              ((O.fusion (O.comp D (Defect.identity B)) E).right standard z) =
          O.secondPartRep D E z ∘L (T.toContinuousLinearEquiv :
              (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _)) ∧
      ∀ z, (T.toContinuousLinearEquiv :
              (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _) ∘L
            (O.whiskerRight (O.rightUnit D) E).sector.lower _ isLower_standard_reverse z =
          (O.vacuum (O.comp D E)).sector.lower _ isLower_standard_reverse z ∘L
            (T.toContinuousLinearEquiv :
              (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _) := by
  have ha := hb.comp_right fun _ hy => G.right_translation hy
  obtain ⟨α, hα, hu, hl⟩ := hb
  let r := O.rightFusion (O.rightUnit D) E
  let φ := O.fusion D (Defect.identity B)
  let ψ := O.fusion D E
  let H := (O.vacuum D).sector
  let K := (O.rightUnit D).sector
  obtain ⟨T, hT⟩ := exists_fusionTransfer r p ha
    (b := LinearIsometryEquiv.refl ℂ (O.vacuum E).sector.space) fun _ _ => rfl
  obtain ⟨h₁, h₂, h₃, h₄⟩ := r.isHorizontalFusionUnitary.halves
  obtain ⟨g₁, g₂, g₃, g₄⟩ := p.isHorizontalFusionUnitary.halves
  -- the twist on a left part
  let f₀ : Emb standard.leftPart standard :=
    Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have part : ∀ y w, α ((O.comp D (Defect.identity B)).net.map f₀ w) = D.net.map f₀ y →
      ∀ v, b (H.upper _ BiInterval.isUpper_leftPart y v) =
        K.upper _ BiInterval.isUpper_leftPart w (b v) := fun y w e v => by
    rw [← H.upper_incl BiInterval.isUpper_leftPart isUpper_standard le_rfl
        (show (1 / 3 : ℝ) ≤ 1 by norm_num),
      ← K.upper_incl BiInterval.isUpper_leftPart isUpper_standard le_rfl
        (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
    exact (congrArg (fun z => b (H.upper _ isUpper_standard z v)) e).symm.trans (hu _ v)
  have first : ∀ y w, α ((O.comp D (Defect.identity B)).net.map f₀ w) = D.net.map f₀ y →
      (T.toContinuousLinearEquiv :
          (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _) ∘L
        (O.whiskerRight (O.rightUnit D) E).sector.upper _ isUpper_standard
          ((O.fusion (O.comp D (Defect.identity B)) E).left standard w) =
      O.firstPartRep D E y ∘L (T.toContinuousLinearEquiv :
          (O.whiskerRight (O.rightUnit D) E).sector.space →L[ℂ] _) := fun y w e =>
    hT.comp_first ha (upper_leftPart_comp_right H isUpper_standard y) (part y w e)
      (h₁ w) (g₁ y)
  refine ⟨T, hT, fun l hl' x => first _ _ ?_, fun q hq m => first _ _ ?_, fun z => ?_, ?_⟩
  · let f₁ : Emb standard.leftPart.leftPart standard.leftPart := Emb.incl le_rfl le_rfl
    refine (congrArg α (φ.left_natural f₀ f₁
        (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) x).symm).trans
      ((hα.2.1 _).trans ((D.net.map_comp _ _ x).symm.trans (Eq.trans ?_
        (D.net.map_comp f₀ l x))))
    refine congrArg (fun k => D.net.map k x) (Emb.ext (funext fun t => Subtype.ext ?_))
    show -(-G.right (-(-(t : ℝ) + 1 / 3))) = (l.toFun t : ℝ)
    refine (neg_neg _).trans (Eq.trans ?_ (hl' t).symm)
    congr 1
    ring
  · let f₁ : Emb standard.leftPart.rightPart standard.rightPart :=
      Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    refine (congrArg α (φ.right_natural f₀ f₁
        (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) m).symm).trans
      ((hα.2.2 _).trans ((D.net.black_comp _ f₁.oriented m).symm.trans (Eq.trans ?_
        (D.net.map_black f₀ q m))))
    refine congrArg (fun k => D.net.black k m) (BlackEmb.ext (funext fun t => Subtype.ext ?_))
    show -(-G.right (-(-(1 * (1 * (1 * (t : ℝ))) + (2 / 3 : ℝ)) + 1 / 3))) = (q.toFun t : ℝ)
    refine (neg_neg _).trans (Eq.trans ?_ (hq t).symm)
    congr 1
    ring
  · exact hT.comp_second ha (fun _ => rfl) (h₂ z) (g₂ z)
  · exact Sector.comp_eq_of_generated
      (f₁ := ψ.left standard.reverse)
      (f₂ := ψ.right standard.reverse)
      (Sector.lower_normal _ _ _) (Sector.lower_normal _ _ _)
      (fun x => map_star (ψ.left standard.reverse).toStarAlgHom x)
      (fun x => map_star (ψ.right standard.reverse).toStarAlgHom x)
      (ψ.generate standard.reverse) _
      (fun y => hT.comp_first ha (lower_leftPart_comp_right H y)
        (fun v => by
          rw [← H.lower_incl BiInterval.isLower_leftPart isLower_standard_reverse le_rfl
              (show (1 / 3 : ℝ) ≤ 1 by norm_num),
            ← K.lower_incl BiInterval.isLower_leftPart isLower_standard_reverse le_rfl
              (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
          exact hl _ v)
        (h₃ y) (g₃ y))
      fun y => hT.comp_second ha (fun _ => rfl) (h₄ y) (g₄ y)

/-- **The second side of a flip.** The transfer of the left identity sector whiskered on the left
to the fused vacuum sector collapses the gap inside the second defect. -/
theorem exists_leftUnitTransfer (G : GapShift) (p : O.VacuumPresentation D E)
    {a : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    (ha : IsLeftTwist O G.isGapCollapse_left a) :
    ∃ T : (O.whiskerLeft D (O.leftUnit E)).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum (O.comp D E)).sector.space,
      IsFusionTransfer (O.leftFusion D (O.leftUnit E)) p (LinearIsometryEquiv.refl ℂ _) a T ∧
      (∀ x, (T.toContinuousLinearEquiv :
              (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _) ∘L
            (O.whiskerLeft D (O.leftUnit E)).sector.upper _ isUpper_standard
              ((O.fusion D (O.comp (Defect.identity B) E)).left standard x) =
          O.firstPartRep D E x ∘L (T.toContinuousLinearEquiv :
              (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _)) ∧
      (∀ (q' : WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart),
        (∀ u, (q'.toFun u : ℝ) = G.left ((u : ℝ) - 1 / 3)) → ∀ m,
          (T.toContinuousLinearEquiv :
              (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _) ∘L
            (O.whiskerLeft D (O.leftUnit E)).sector.upper _ isUpper_standard
              ((O.fusion D (O.comp (Defect.identity B) E)).right standard
                ((O.fusion (Defect.identity B) E).left standard.rightPart m)) =
          O.secondPartRep D E (E.net.white q' m) ∘L (T.toContinuousLinearEquiv :
              (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _)) ∧
      (∀ (p' : Emb standard.rightPart standard.rightPart),
        (∀ u, (p'.toFun u : ℝ) = G.left ((u : ℝ) + 1 / 3)) → ∀ z,
          (T.toContinuousLinearEquiv :
              (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _) ∘L
            (O.whiskerLeft D (O.leftUnit E)).sector.upper _ isUpper_standard
              ((O.fusion D (O.comp (Defect.identity B) E)).right standard
                ((O.fusion (Defect.identity B) E).right standard.rightPart z)) =
          O.secondPartRep D E (E.net.map p' z) ∘L (T.toContinuousLinearEquiv :
              (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _)) ∧
      ∀ z, (T.toContinuousLinearEquiv :
              (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _) ∘L
            (O.whiskerLeft D (O.leftUnit E)).sector.lower _ isLower_standard_reverse z =
          (O.vacuum (O.comp D E)).sector.lower _ isLower_standard_reverse z ∘L
            (T.toContinuousLinearEquiv :
              (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _) := by
  have hb := ha.comp_left fun _ hy => G.left_translation hy
  obtain ⟨α, hα, hu, hl⟩ := ha
  let l := O.leftFusion D (O.leftUnit E)
  let χ := O.fusion (Defect.identity B) E
  let ψ := O.fusion D E
  let H := (O.vacuum E).sector
  let K := (O.leftUnit E).sector
  have hid : ∀ n v, LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space
      (((O.vacuum D).sector.firstBimodule.right n).unop v) =
      ((O.vacuum D).sector.firstBimodule.right n).unop
        (LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space v) := fun _ _ => rfl
  obtain ⟨T, hT⟩ := exists_fusionTransfer l p hid hb
  obtain ⟨h₁, h₂, h₃, h₄⟩ := l.isHorizontalFusionUnitary.halves
  obtain ⟨g₁, g₂, g₃, g₄⟩ := p.isHorizontalFusionUnitary.halves
  -- the twist on a right part
  let f₀ : Emb standard.rightPart standard :=
    Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
  have part : ∀ y w, α ((O.comp (Defect.identity B) E).net.map f₀ w) = E.net.map f₀ y →
      ∀ v, a (H.upper _ BiInterval.isUpper_rightPart y v) =
        K.upper _ BiInterval.isUpper_rightPart w (a v) := fun y w e v => by
    rw [← H.upper_incl BiInterval.isUpper_rightPart isUpper_standard
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl,
      ← K.upper_incl BiInterval.isUpper_rightPart isUpper_standard
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl]
    exact (congrArg (fun z => a (H.upper _ isUpper_standard z v)) e).symm.trans (hu _ v)
  have second : ∀ y w, α ((O.comp (Defect.identity B) E).net.map f₀ w) = E.net.map f₀ y →
      (T.toContinuousLinearEquiv :
          (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _) ∘L
        (O.whiskerLeft D (O.leftUnit E)).sector.upper _ isUpper_standard
          ((O.fusion D (O.comp (Defect.identity B) E)).right standard w) =
      O.secondPartRep D E y ∘L (T.toContinuousLinearEquiv :
          (O.whiskerLeft D (O.leftUnit E)).sector.space →L[ℂ] _) := fun y w e =>
    hT.comp_second hid (part y w e) (h₂ w) (g₂ y)
  refine ⟨T, hT, fun x => ?_, fun q' hq' m => second _ _ ?_, fun p' hp' z => second _ _ ?_, ?_⟩
  · exact hT.comp_first hid (upper_leftPart_comp_right (O.vacuum D).sector isUpper_standard x)
      (fun _ => rfl) (h₁ x) (g₁ x)
  · let f₁ : Emb standard.rightPart.leftPart standard.leftPart :=
      Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
    refine (congrArg α (χ.left_natural f₀ f₁
        (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) m).symm).trans
      ((hα.2.1 _).trans ((E.net.white_comp _ f₁.oriented m).symm.trans (Eq.trans ?_
        (E.net.map_white f₀ q' m))))
    refine congrArg (fun k => E.net.white k m) (WhiteEmb.ext (funext fun t => Subtype.ext ?_))
    show G.left (1 * (1 * (1 * (t : ℝ))) + -(2 / 3 : ℝ) + 1 / 3) = (q'.toFun t : ℝ)
    refine Eq.trans ?_ (hq' t).symm
    congr 1
    ring
  · let f₁ : Emb standard.rightPart.rightPart standard.rightPart := Emb.incl le_rfl le_rfl
    refine (congrArg α (χ.right_natural f₀ f₁
        (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) z).symm).trans
      ((hα.2.2 _).trans ((E.net.map_comp _ _ z).symm.trans (Eq.trans ?_
        (E.net.map_comp f₀ p' z))))
    exact congrArg (fun k => E.net.map k z)
      (Emb.ext (funext fun t => Subtype.ext (hp' t).symm))
  · exact Sector.comp_eq_of_generated
      (f₁ := ψ.left standard.reverse)
      (f₂ := ψ.right standard.reverse)
      (Sector.lower_normal _ _ _) (Sector.lower_normal _ _ _)
      (fun x => map_star (ψ.left standard.reverse).toStarAlgHom x)
      (fun x => map_star (ψ.right standard.reverse).toStarAlgHom x)
      (ψ.generate standard.reverse) _
      (fun y => hT.comp_first hid (lower_leftPart_comp_right (O.vacuum D).sector y)
        (fun _ => rfl) (h₃ y) (g₃ y))
      fun y => hT.comp_second hid
        (fun v => by
          rw [← H.lower_incl BiInterval.isLower_rightPart isLower_standard_reverse
              (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl,
            ← K.lower_incl BiInterval.isLower_rightPart isLower_standard_reverse
              (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl]
          exact hl _ v)
        (h₄ y) (g₄ y)

end FieldTheoryResults.ConformalNets

end
