/-
Fused maps of maps that respect a lower half longer on the white side.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.LongLower
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.PassLeft
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Resolution

/-!
# A lower half longer on the white side

Turned, a vacuum sector is faithful also on lower intervals that reach beyond the white point into
the upper half. Maps that commute with the lower half and with the white intervals at a distance
from the upper defect point thus resolve a sector, and as second factors they carry flips to flips
and intertwine moved quasi-identities.

## Main results

* `FieldTheoryResults.ConformalNets.exists_resolution_longLowerWhite`: the resolution.
* `FieldTheoryResults.ConformalNets.comp_upper_white`: elements of the upper halves over such intervals.
* `FieldTheoryResults.ConformalNets.IsPairMap.comp_gluingWhite`,
  `FieldTheoryResults.ConformalNets.IsPairMap.comp_flip_second`: the gluing interval and the flips.
* `FieldTheoryResults.ConformalNets.IsTranslatedQuasiLeft.natural`: the moved quasi-identities.
-/

open Set VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

section

variable {A B : Net} {D E : BicolouredNet A B}

/-- **A sector is resolved into the vacuum sector below it by maps that commute with the lower
half and with the white intervals at a distance from the upper point.** -/
theorem exists_resolution_longLowerWhite (K : Sector D E) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    (hA : A.IsConformal) (hE : E.IsDefect) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (ι : Type) (T : ι → (K.space →L[ℂ] H₀.space)), IsResolution T ∧
      (∀ i z, T i ∘L K.lower _ isLower_standard_reverse z =
        H₀.lower _ isLower_standard_reverse z ∘L T i) ∧
      ∀ i (J : Interval) (hJ : J.IsWhite), J.hi ≤ -δ → ∀ x,
        T i ∘L K.white J hJ x = H₀.white J hJ x ∘L T i := by
  let I : BiInterval :=
    ⟨⟨δ - 2, 1, by linarith⟩, show δ - 2 < 0 by linarith, one_pos, true⟩
  have hI : I.IsUpper := ⟨rfl, show -2 < δ - 2 by linarith, show (1 : ℝ) < 2 by norm_num⟩
  have hL : I.reverse.IsLower := hI.isLower_reverse
  obtain ⟨j, hj⟩ := exists_conjugation (H := H₀.space)
  have hinj : Function.Injective (H₀.lower I.reverse hL) := fun y y' h => by
    obtain ⟨x, rfl⟩ := BicolouredNet.map_flip_surjective (D := E) I y
    obtain ⟨x', rfl⟩ := BicolouredNet.map_flip_surjective (D := E) I y'
    exact congrArg (E.map I.flip) (injective_upper_of_hi (hH₀.turned hj) hA hE hI le_rfl
      ((Sector.turned_upper _ hj I hI x).trans
        ((congrArg (transpose j) h).trans (Sector.turned_upper _ hj I hI x').symm)))
  obtain ⟨ι, T, hT, hTl⟩ := exists_resolution (K.lower _ hL) (K.lower_normal _ hL)
    (H₀.lower _ hL) (H₀.lower_normal _ hL) hinj
  refine ⟨ι, T, hT, fun i z => ?_, fun i J hJ hhi x => ?_⟩
  · have hle : I.reverse.lo ≤ standard.reverse.lo := show δ - 2 ≤ (-1 : ℝ) by linarith
    rw [← K.lower_incl isLower_standard_reverse hL hle (le_refl (1 : ℝ)),
      ← H₀.lower_incl isLower_standard_reverse hL hle (le_refl (1 : ℝ))]
    exact hTl i _
  · have hle : I.reverse.lo ≤ -2 - J.hi := show δ - 2 ≤ -2 - J.hi by linarith
    rw [← K.lower_white hJ hL hle, ← H₀.lower_white hJ hL hle]
    exact hTl i _

end

section

variable {A B : Net} {D D' E E' : BicolouredNet A B} {H : Sector D E} {H' : Sector D' E'}
  {a : H.space →L[ℂ] H'.space} {δ : ℝ}

/-- **A map that commutes with white intervals carries the elements over them in the upper half of
one defect to those of the other.** -/
theorem comp_upper_white
    (ha : ∀ (J : Interval) (hJ : J.IsWhite), J.hi ≤ -δ → ∀ x,
      a ∘L H.white J hJ x = H'.white J hJ x ∘L a)
    (hδ : 0 < δ) {I : BiInterval} (hI : I.IsUpper) (hδI : I.lo < -δ) {J : Interval}
    (g : WhiteEmb J I) (hg : ∀ t, (g.toFun t : ℝ) ≤ -δ) (x : (A.alg J).Elements) :
    a ∘L H.upper I hI (D.white g x) = H'.upper I hI (D'.white g x) ∘L a := by
  let P : Interval := ⟨I.lo, -δ, hδI⟩
  have hP : P.IsWhite := ⟨hI.2.1, neg_neg_of_pos hδ⟩
  let g₀ : Interval.Emb J P := g.toEmb.corestrict P
    (by rintro _ ⟨t, rfl⟩; exact ⟨(g.toFun t).2.1, hg t⟩)
  have e : ∀ (F : BicolouredNet A B) y,
      F.white g y = F.white (WhiteEmb.incl (J := P) (I := I) le_rfl hP.2) (A.map g₀ y) :=
    fun F y => by
    rw [← F.white_comp]
    exact congrArg (fun k => F.white k y) (WhiteEmb.ext (funext fun t => Subtype.ext rfl))
  rw [e D, e D', H.upper_white hP hI le_rfl, H'.upper_white hP hI le_rfl]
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

/-- **A fused map respects the white gluing interval** when the first map does, whatever defects
are above. -/
theorem IsPairMap.comp_gluingWhite (hA : A.IsConformal) (ha : CommutesFirst H' H a)
    (h : IsPairMap c' c a b M)
    (haw : ∀ z, a ∘L H'.white _ isWhite_gluingWhite z = H.white _ isWhite_gluingWhite z ∘L a) :
    CommutesSecond L' L M := fun n =>
  have hr : IsRealisedBy φ ψ ⟨S, c.product⟩ L c.iso := c.isHorizontalFusionUnitary.halves
  have hr' : IsRealisedBy φ' ψ ⟨S, c'.product⟩ L' c'.iso := c'.isHorizontalFusionUnitary.halves
  h.read ha (fun _ => H'.white_black_comm isWhite_gluingWhite isBlack_gluingBlack _ _)
    (fun _ => H.white_black_comm isWhite_gluingWhite isBlack_gluingBlack _ _)
    (isFusedPair_of_actsOnFirst
      (hr'.white hA gluingWhite isWhite_gluingWhite (A.map toGluingWhite n)))
    (isFusedPair_of_actsOnFirst
      (hr.white hA gluingWhite isWhite_gluingWhite (A.map toGluingWhite n)))
    (haw _) ((comp_one_eq b).trans (one_comp_eq b).symm)

/-- **A fused map of a second map that commutes with white intervals carries flips to flips.** -/
theorem IsPairMap.comp_flip_second (hB : B.IsConformal) (ha : CommutesFirst H' H a)
    (h : IsPairMap c' c a b M) {δ : ℝ}
    (hbw : ∀ (J : Interval) (hJ : J.IsWhite), J.hi ≤ -δ → ∀ x,
      b ∘L K'.white J hJ x = K.white J hJ x ∘L b)
    (hab : ∀ (J : Interval) (g : BlackEmb J standard.leftPart) x,
      a ∘L H'.upper _ isUpper_leftPart (D₁'.black g x) =
        H.upper _ isUpper_leftPart (D₁.black g x) ∘L a)
    {G : GapShift} (hδ : 0 < δ) (hδ₃ : δ < 1 / 3) (hδG : δ ≤ 1 / 3 - G.gap.hi)
    {T' : L'.space →L[ℂ] L'.space}
    (hT' : IsFlipOperator G ((L'.upper _ isUpper_standard).comp (φ'.left standard).toStarAlgHom)
      ((L'.upper _ isUpper_standard).comp (φ'.right standard).toStarAlgHom) T')
    {T : L.space →L[ℂ] L.space}
    (hT : IsFlipOperator G ((L.upper _ isUpper_standard).comp (φ.left standard).toStarAlgHom)
      ((L.upper _ isUpper_standard).comp (φ.right standard).toStarAlgHom) T) :
    M ∘L T' = T ∘L M := by
  refine hT'.comp_pieces hB hT M (fun J g _ x => ?_) fun J g hg x => ?_
  · exact h.read ha (fun y => H'.firstBimodule.left_right_comm (D₁'.black g x) y)
      (fun y => H.firstBimodule.left_right_comm (D₁.black g x) y)
      (isFusedPair_of_actsOnFirst (c'.isHorizontalFusionUnitary.halves.1 _))
      (isFusedPair_of_actsOnFirst (c.isHorizontalFusionUnitary.halves.1 _)) (hab J g x)
      ((comp_one_eq b).trans (one_comp_eq b).symm)
  · exact h.read ha (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (isFusedPair_of_actsOnSecond (c'.isHorizontalFusionUnitary.halves.2.1 _))
      (isFusedPair_of_actsOnSecond (c.isHorizontalFusionUnitary.halves.2.1 _))
      ((comp_one_eq a).trans (one_comp_eq a).symm)
      (comp_upper_white hbw hδ isUpper_rightPart
        (show -(1 / 3 : ℝ) < -δ by linarith) g (fun t => by linarith [hg t]) x)

end

variable {O : Operations} {A B : FiniteNet} {D₁ D₁' D₂ D₂' : Defect A B}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {H : DefectSector D₁ D₁'} {K : DefectSector D₂ D₂'}
  {x : (D₁.net.alg standard).Elements} {x' : (D₁'.net.alg standard).Elements}
  {y : (D₂.net.alg standard).Elements} {y' : (D₂'.net.alg standard).Elements}

/-- **Moved left quasi-identities are natural** in maps that intertwine the elements that move
them. -/
theorem IsTranslatedQuasiLeft.natural
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    {Ψ : (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (h : IsTranslatedQuasiLeft U₀ x x' H Ψ)
    {Φ : (O.whiskerLeft (Defect.identity A) K).sector.space ≃ₗᵢ[ℂ] K.sector.space}
    (h' : IsTranslatedQuasiLeft U₀ y y' K Φ) {a : H.sector.space →L[ℂ] K.sector.space}
    (hu : a ∘L H.sector.upper _ isUpper_standard x = K.sector.upper _ isUpper_standard y ∘L a)
    (hl : a ∘L (H.sector.toBimodule.right (star x')).unop =
      (K.sector.toBimodule.right (star y')).unop ∘L a)
    {M : (O.whiskerLeft (Defect.identity A) H).sector.space →L[ℂ]
      (O.whiskerLeft (Defect.identity A) K).sector.space}
    (hM : IsPairMap (O.leftFusion (Defect.identity A) H) (O.leftFusion (Defect.identity A) K)
      (ContinuousLinearMap.id ℂ _) a M) (v) : a (Ψ v) = Φ (M v) := by
  obtain ⟨Q, hQ, hΨ⟩ := h
  obtain ⟨R, hR, hΦ⟩ := h'
  obtain ⟨η, rfl⟩ := Q.surjective v
  have e : M (Q η) = R (a η) := (congrArg M (hQ.apply hU₀ η)).trans
    ((hM.apply (unitVector U₀ hU₀) (unitVector U₀ hU₀) η rfl).trans (hR.apply hU₀ (a η)).symm)
  exact (congrArg a (hΨ η)).trans ((DFunLike.congr_fun hu _).trans
    ((congrArg (K.sector.upper _ isUpper_standard y) (DFunLike.congr_fun hl η)).trans
      ((hΦ (a η)).symm.trans (congrArg Φ e.symm))))

end FieldTheoryResults.ConformalNets

end
