/-
Fused maps of maps that respect a longer lower half.
-/
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.InterchangeSlices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.FlipElement
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Pass

/-!
# Maps that respect a longer lower half

A map that commutes with the lower half and with the black intervals at a distance from the upper
defect point does not see which defect is above, as far as elements over those intervals go. So
its fused map with an identity commutes with the lower half and carries flips to flips, and it
intertwines moved quasi-identities.

## Main results

* `FieldTheoryResults.ConformalNets.comp_upper_black`: elements of the upper halves over such intervals.
* `FieldTheoryResults.ConformalNets.IsPairMap.comp_lower`,
  `FieldTheoryResults.ConformalNets.IsPairMap.comp_gluingBlack`:
  fused maps, the lower half and the gluing interval.
* `FieldTheoryResults.ConformalNets.IsPairMap.comp_flip`: the flips.
* `FieldTheoryResults.ConformalNets.IsTranslatedQuasi.natural`: the moved quasi-identities.
-/

open Set VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

section

variable {A B : Net} {D D' E E' : BicolouredNet A B} {H : Sector D E} {H' : Sector D' E'}
  {a : H.space →L[ℂ] H'.space} {δ : ℝ}

/-- **A map that commutes with black intervals carries the elements over them in the upper half of
one defect to those of the other.** -/
theorem comp_upper_black
    (ha : ∀ (J : Interval) (hJ : J.IsBlack), δ ≤ J.lo → ∀ x,
      a ∘L H.black J hJ x = H'.black J hJ x ∘L a)
    (hδ : 0 < δ) {I : BiInterval} (hI : I.IsUpper) (hδI : δ < I.hi) {J : Interval}
    (g : BlackEmb J I) (hg : ∀ t, δ ≤ (g.toFun t : ℝ)) (x : (B.alg J).Elements) :
    a ∘L H.upper I hI (D.black g x) = H'.upper I hI (D'.black g x) ∘L a := by
  let P : Interval := ⟨δ, I.hi, hδI⟩
  have hP : P.IsBlack := ⟨hδ, hI.2.2⟩
  let g₀ : Interval.Emb J P := g.toEmb.corestrict P
    (by rintro _ ⟨t, rfl⟩; exact ⟨hg t, (g.toFun t).2.2⟩)
  have e : ∀ (F : BicolouredNet A B) y,
      F.black g y = F.black (BlackEmb.incl hP.1 le_rfl) (B.map g₀ y) := fun F y => by
    rw [← F.black_comp]
    exact congrArg (fun k => F.black k y) (BlackEmb.ext (funext fun t => Subtype.ext rfl))
  rw [e D, e D', H.upper_black hP hI le_rfl, H'.upper_black hP hI le_rfl]
  exact ha P hP le_rfl _

end

section

variable {A B C : Net} {D₁ D₁' E₁ : BicolouredNet A B} {D₂ D₂' E₂ : BicolouredNet B C}
  {F₁ F₁' F₂ : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {φ' : BicolouredNet.Fusion D₁' D₂' F₁'}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}
  {H' : Sector D₁' E₁} {K' : Sector D₂' E₂} {L' : Sector F₁' F₂}
  {c : HorizontalFusion S φ ψ H K L} {c' : HorizontalFusion S φ' ψ H' K' L'}
  {a : H'.space →L[ℂ] H.space} {b : K'.space →L[ℂ] K.space} {M : L'.space →L[ℂ] L.space}

/-- **A fused map of maps that commute with the lower halves commutes with the lower half.** -/
theorem IsPairMap.comp_lower (ha : CommutesFirst H' H a) (h : IsPairMap c' c a b M)
    (hal : ∀ x, a ∘L H'.lower _ isLower_leftPart x = H.lower _ isLower_leftPart x ∘L a)
    (hbl : ∀ y, b ∘L K'.lower _ isLower_rightPart y = K.lower _ isLower_rightPart y ∘L b)
    (z : (F₂.alg standard.reverse).Elements) :
    M ∘L L'.lower _ isLower_standard_reverse z = L.lower _ isLower_standard_reverse z ∘L M := by
  refine Sector.comp_eq_of_generated (M := F₂.alg standard.reverse)
    (f₁ := ψ.left standard.reverse)
    (f₂ := ψ.right standard.reverse)
    (L'.lower_normal _ isLower_standard_reverse) (L.lower_normal _ isLower_standard_reverse)
    (fun x => map_star (ψ.left standard.reverse).toStarAlgHom x)
    (fun y => map_star (ψ.right standard.reverse).toStarAlgHom y)
    (ψ.generate standard.reverse) M (fun x => ?_) (fun y => ?_) z
  · exact h.read ha (lower_leftPart_comp_right H' x) (lower_leftPart_comp_right H x)
      (isFusedPair_of_actsOnFirst (c'.isHorizontalFusionUnitary.halves.2.2.1 x))
      (isFusedPair_of_actsOnFirst (c.isHorizontalFusionUnitary.halves.2.2.1 x)) (hal x)
      ((comp_one_eq b).trans (one_comp_eq b).symm)
  · exact h.read ha (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (isFusedPair_of_actsOnSecond (c'.isHorizontalFusionUnitary.halves.2.2.2 y))
      (isFusedPair_of_actsOnSecond (c.isHorizontalFusionUnitary.halves.2.2.2 y))
      ((comp_one_eq a).trans (one_comp_eq a).symm) (hbl y)

/-- **A fused map respects the black gluing interval** when the second map does, whatever defects
are above. -/
theorem IsPairMap.comp_gluingBlack (hC : C.IsConformal) (ha : CommutesFirst H' H a)
    (h : IsPairMap c' c a b M)
    (hbb : ∀ z, b ∘L K'.black _ isBlack_gluingBlack z = K.black _ isBlack_gluingBlack z ∘L b) :
    CommutesFirst L' L M := fun w =>
  have hr : IsRealisedBy φ ψ ⟨S, c.product⟩ L c.iso := c.isHorizontalFusionUnitary.halves
  have hr' : IsRealisedBy φ' ψ ⟨S, c'.product⟩ L' c'.iso := c'.isHorizontalFusionUnitary.halves
  h.read ha (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
    (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
    (isFusedPair_of_actsOnSecond
      (hr'.black hC gluingBlack isBlack_gluingBlack (C.map toGluingBlack w)))
    (isFusedPair_of_actsOnSecond
      (hr.black hC gluingBlack isBlack_gluingBlack (C.map toGluingBlack w)))
    ((comp_one_eq a).trans (one_comp_eq a).symm) (hbb _)

/-- **A fused map of a map that commutes with black intervals carries flips to flips.** -/
theorem IsPairMap.comp_flip (hB : B.IsConformal) (ha : CommutesFirst H' H a)
    (h : IsPairMap c' c a b M) {δ : ℝ}
    (hab : ∀ (J : Interval) (hJ : J.IsBlack), δ ≤ J.lo → ∀ x,
      a ∘L H'.black J hJ x = H.black J hJ x ∘L a)
    (hbw : ∀ (J : Interval) (g : WhiteEmb J standard.rightPart) x,
      b ∘L K'.upper _ isUpper_rightPart (D₂'.white g x) =
        K.upper _ isUpper_rightPart (D₂.white g x) ∘L b)
    {G : GapShift} (hδ : 0 < δ) (hδ₃ : δ < 1 / 3) (hδG : δ ≤ G.gap.lo + 1 / 3)
    {T' : L'.space →L[ℂ] L'.space}
    (hT' : IsFlipOperator G ((L'.upper _ isUpper_standard).comp (φ'.left standard).toStarAlgHom)
      ((L'.upper _ isUpper_standard).comp (φ'.right standard).toStarAlgHom) T')
    {T : L.space →L[ℂ] L.space}
    (hT : IsFlipOperator G ((L.upper _ isUpper_standard).comp (φ.left standard).toStarAlgHom)
      ((L.upper _ isUpper_standard).comp (φ.right standard).toStarAlgHom) T) :
    M ∘L T' = T ∘L M := by
  refine hT'.comp_pieces hB hT M (fun J g hg x => ?_) fun J g _ x => ?_
  · exact h.read ha (fun y => H'.firstBimodule.left_right_comm (D₁'.black g x) y)
      (fun y => H.firstBimodule.left_right_comm (D₁.black g x) y)
      (isFusedPair_of_actsOnFirst (c'.isHorizontalFusionUnitary.halves.1 _))
      (isFusedPair_of_actsOnFirst (c.isHorizontalFusionUnitary.halves.1 _))
      (comp_upper_black hab hδ isUpper_leftPart (show δ < (1 / 3 : ℝ) from hδ₃) g
        (fun t => hδG.trans (hg t)) x)
      ((comp_one_eq b).trans (one_comp_eq b).symm)
  · exact h.read ha (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (isFusedPair_of_actsOnSecond (c'.isHorizontalFusionUnitary.halves.2.1 _))
      (isFusedPair_of_actsOnSecond (c.isHorizontalFusionUnitary.halves.2.1 _))
      ((comp_one_eq a).trans (one_comp_eq a).symm) (hbw J g x)

end

variable {O : Operations} {A B : FiniteNet} {D₁ D₁' D₂ D₂' : Defect A B}
  {U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {H : DefectSector D₁ D₁'} {K : DefectSector D₂ D₂'}
  {x : (D₁.net.alg standard).Elements} {x' : (D₁'.net.alg standard).Elements}
  {y : (D₂.net.alg standard).Elements} {y' : (D₂'.net.alg standard).Elements}

/-- **Moved quasi-identities are natural** in maps that intertwine the elements that move them. -/
theorem IsTranslatedQuasi.natural
    {Ψ : (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (h : IsTranslatedQuasi U₀ x x' H Ψ)
    {Φ : (O.whiskerRight K (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] K.sector.space}
    (h' : IsTranslatedQuasi U₀ y y' K Φ) {a : H.sector.space →L[ℂ] K.sector.space}
    (ha : CommutesFirst H.sector K.sector a)
    (hu : a ∘L H.sector.upper _ isUpper_standard x = K.sector.upper _ isUpper_standard y ∘L a)
    (hl : a ∘L (H.sector.toBimodule.right (star x')).unop =
      (K.sector.toBimodule.right (star y')).unop ∘L a)
    {M : (O.whiskerRight H (Defect.identity B)).sector.space →L[ℂ]
      (O.whiskerRight K (Defect.identity B)).sector.space}
    (hM : IsPairMap (O.rightFusion H (Defect.identity B)) (O.rightFusion K (Defect.identity B)) a
      (ContinuousLinearMap.id ℂ _) M) (v) : a (Ψ v) = Φ (M v) := by
  obtain ⟨Q, hQ, hΨ⟩ := h
  obtain ⟨R, hR, hΦ⟩ := h'
  obtain ⟨η, rfl⟩ := Q.surjective v
  have e : M (Q η) = R (a η) := DFunLike.congr_fun
    (StandardForm.ext_boundedRange (T := O.middle B) (X := H.sector.firstBimodule)
      (A := M ∘L Q.toLinearIsometry.toContinuousLinearMap)
      (B := R.toLinearIsometry.toContinuousLinearMap ∘L a) fun ξ w =>
      let ξ' := (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
        (X' := K.sector.firstBimodule) a ha ξ
      (congrArg M (hQ ξ w)).trans ((hM.apply ξ ξ' (U₀ w) rfl).trans (hR ξ' w).symm)) η
  exact (congrArg a (hΨ η)).trans ((DFunLike.congr_fun hu _).trans
    ((congrArg (K.sector.upper _ isUpper_standard y) (DFunLike.congr_fun hl η)).trans
      ((hΦ (a η)).symm.trans (congrArg Φ e.symm))))

end FieldTheoryResults.ConformalNets

end
