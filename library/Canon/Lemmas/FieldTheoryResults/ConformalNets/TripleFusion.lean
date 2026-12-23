/-
Threefold fusions of defects act on a fusion of three vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusedFaithful
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionCoherence
import Canon.Lemmas.ConformalNet.FusionActions

/-!
# Threefold fusions of defects on a fusion of three vacuum sectors

The fusion of a fused defect with a third defect is realised on a vacuum sector of the fused
defect, which is resolved by the fusion of two vacuum sectors and resolves it. So it acts
faithfully on the fusion of three vacuum sectors, and so does the other bracketing.

## Main results

* `FieldTheoryResults.ConformalNets.exists_rep_tripleLeft`, `exists_rep_tripleRight`: the two actions.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C N : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {G : BicolouredNet C N}

/-- A fusion with a defect is realised over any standard form on any gluing of vacuum sectors. -/
theorem exists_realised_on (hB : B.IsConformal) {F : BicolouredNet A C}
    (φ : BicolouredNet.Fusion D E F) (S : StandardForm (B.alg gluingInterval).alg)
    {H : Sector D D} {K : Sector E E} (hH : H.IsVacuum) (hK : K.IsVacuum) (hD : D.IsDefect)
    (hE : E.IsDefect) :
    ∃ π : (F.alg standard).Elements →⋆ₐ[ℂ]
      ((VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K.secondBimodule).toBimodule.space
        →L[ℂ] (VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule
          K.secondBimodule).toBimodule.space),
      IsNormalMap (fun z => π z) ∧ Function.Injective π ∧
        (∀ x, π (φ.left standard x) =
          (VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K.secondBimodule).mapFirst
            (VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K.secondBimodule)
            (H.upper _ (IsUpper.leftPart isUpper_standard) x)
            (upper_leftPart_comp_right H isUpper_standard x)) ∧
        ∀ y, π (φ.right standard y) =
          (VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K.secondBimodule).mapSecond
            (VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K.secondBimodule)
            (K.upper _ (IsUpper.rightPart isUpper_standard) y)
            (upper_rightPart_comp_left K isUpper_standard y) := by
  let G₀ : Sector.Gluing H K :=
    ⟨S, VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K.secondBimodule⟩
  obtain ⟨π, hn, hl, hr⟩ := exists_fused_upper φ G₀ hB hD hE isUpper_standard
  exact ⟨π, hn, injective_fused_standard φ hB hH hK G₀ hn hl hr,
    fun x => eq_mapFirst_of_actsOnFirst G₀ _ (hl x),
    fun y => G₀.actsOnSecond_unique (hr y) fun ξ η => G₀.product.mapSecond_tmul G₀.product _ _ ξ η⟩

section Left

variable {F : BicolouredNet A C} (φ : BicolouredNet.Fusion D E F) {H : Sector D D} {K : Sector E E}
  {S : StandardForm (B.alg gluingInterval).alg}
  {R : RelativeTensorProduct S H.firstBimodule (middleBimodule K)}
  {Ψ : (F.alg (toBlackEnd standard)).Elements →⋆ₐ[ℂ]
    (R.toBimodule.space →L[ℂ] R.toBimodule.space)}
  (hΨ : IsPairAction φ H K R isUpper_toBlackEnd_standard Ψ)

/-- The inclusion of the continued upper half in the interval reaching to `5/3`. -/
def leftPartToBlackEnd : Emb standard.leftPart (toBlackEnd standard) :=
  Emb.incl (le_refl standard.lo) (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num)

theorem isPreserving_leftPartToBlackEnd : leftPartToBlackEnd.IsPreserving := rfl

/-- The fused defect on the continued upper half, on the fusion of two sectors. -/
def pairLeftPart (Ψ : (F.alg (toBlackEnd standard)).Elements →⋆ₐ[ℂ]
    (R.toBimodule.space →L[ℂ] R.toBimodule.space)) :
    (F.alg standard.leftPart).Elements →⋆ₐ[ℂ] (R.toBimodule.space →L[ℂ] R.toBimodule.space) :=
  compHom Ψ (F.map leftPartToBlackEnd) (F.map_oriented _) isPreserving_leftPartToBlackEnd

include hΨ

/-- It is normal. -/
theorem isNormalMap_pairLeftPart : IsNormalMap fun z => pairLeftPart Ψ z :=
  isNormalMap_comp (φ := fun w => F.map leftPartToBlackEnd w) (π := fun w => Ψ w)
    (F.map_oriented _).normal hΨ.1

/-- On the first defect it is its action on the first sector. -/
theorem pairLeftPart_left (x : (D.alg standard.leftPart.leftPart).Elements) :
    pairLeftPart Ψ (φ.left standard.leftPart x) =
      R.mapFirst R (H.upper _ (IsUpper.leftPart (IsUpper.leftPart isUpper_standard)) x)
        (upper_leftPart_comp_right H (IsUpper.leftPart isUpper_standard) x) := by
  obtain ⟨f₁, hf₁⟩ := leftPartToBlackEnd.exists_isLeftContinuation
  show Ψ (F.map leftPartToBlackEnd (φ.left standard.leftPart x)) = _
  rw [← φ.left_natural _ f₁ hf₁, hΨ.2.1]
  refine R.mapFirst_congr R ?_ _ _
  rw [show f₁ = Emb.incl (I := standard.leftPart.leftPart) (J := (toBlackEnd standard).leftPart)
    (le_refl standard.lo) (le_refl (1 / 3 : ℝ)) from
    Emb.ext (funext fun t => Subtype.ext <| by
      rcases le_total 0 (t : ℝ) with ht | ht
      · exact (hf₁ t).1 ht
      · exact (hf₁ t).2 ⟨t, t.2.1, ht.trans (show (0 : ℝ) ≤ 1 / 3 by norm_num)⟩ rfl ht)]
  exact H.upper_incl (IsUpper.leftPart (IsUpper.leftPart isUpper_standard))
    (IsUpper.leftPart isUpper_toBlackEnd_standard) _ _ x

/-- On the second defect it is its action on the second sector. -/
theorem pairLeftPart_right (y : (E.alg standard.leftPart.rightPart).Elements) :
    pairLeftPart Ψ (φ.right standard.leftPart y) =
      R.mapSecond R (Y' := middleBimodule K)
        (K.upper _ (IsUpper.rightPart (IsUpper.leftPart isUpper_standard)) y)
        (upper_rightPart_comp_left K (IsUpper.leftPart isUpper_standard) y) := by
  obtain ⟨f₂, hf₂⟩ := leftPartToBlackEnd.exists_isRightContinuation
  show Ψ (F.map leftPartToBlackEnd (φ.right standard.leftPart y)) = _
  rw [← φ.right_natural _ f₂ hf₂, hΨ.2.2]
  refine R.ext_tmul fun ξ η => ?_
  refine (R.mapSecond_tmul R _ _ ξ η).trans (Eq.trans ?_ (R.mapSecond_tmul R _ _ ξ η).symm)
  rw [show f₂ = Emb.incl (I := standard.leftPart.rightPart) (J := (toBlackEnd standard).rightPart)
    (le_refl (-(1 / 3) : ℝ)) (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num) from
    Emb.ext (funext fun t => Subtype.ext <| by
      rcases le_total (t : ℝ) 0 with ht | ht
      · exact (hf₂ t).1 ht
      · exact (hf₂ t).2 ⟨t, standard.lo_neg.le.trans ht, t.2.2⟩ rfl ht)]
  exact congrArg (fun T : K.space →L[ℂ] K.space => R.tmul ξ (T η))
    (K.upper_incl (IsUpper.rightPart (IsUpper.leftPart isUpper_standard))
      (IsUpper.rightPart isUpper_toBlackEnd_standard) _ _ y)

/-- The gluing interval on the black side acts from the right. -/
theorem pairAction_black (y : (C.alg gluingInterval).Elements) :
    Ψ (F.black (BlackEmb.incl (I := toBlackEnd standard) isBlack_gluingBlack.1
      (le_refl (5 / 3 : ℝ))) (C.map toGluingBlack y)) = (R.toBimodule.right y).unop := by
  rw [← φ.right_black (BlackEmb.incl (I := toBlackEnd standard) isBlack_gluingBlack.1
      (le_refl (5 / 3 : ℝ)))
    (BlackEmb.incl (I := (toBlackEnd standard).rightPart) isBlack_gluingBlack.1
      (le_refl (5 / 3 : ℝ))) (fun _ => rfl), hΨ.2.2]
  refine R.ext_tmul fun ξ η => ?_
  refine (R.mapSecond_tmul R _ _ ξ η).trans (Eq.trans ?_ (R.tmul_right y ξ η).symm)
  exact congrArg (fun T : K.space →L[ℂ] K.space => R.tmul ξ (T η))
    (K.upper_black isBlack_gluingBlack (IsUpper.rightPart isUpper_toBlackEnd_standard) _ _)

/-- The continued upper half commutes with the right action. -/
theorem pairLeftPart_comp_right (w : (F.alg standard.leftPart).Elements)
    (y : (C.alg gluingInterval).Elements) :
    pairLeftPart Ψ w ∘L (R.toBimodule.right y).unop =
      (R.toBimodule.right y).unop ∘L pairLeftPart Ψ w := by
  refine (commute_of_generators ((φ.generate _).2 (subset_generated _)) (pairLeftPart Ψ)
    (isNormalMap_pairLeftPart φ hΨ) _ ?_ w).symm
  have hL : ∀ x, (R.toBimodule.right y).unop ∘L pairLeftPart Ψ (φ.left _ x) =
      pairLeftPart Ψ (φ.left _ x) ∘L (R.toBimodule.right y).unop := fun x => by
    rw [pairLeftPart_left φ hΨ]
    refine R.ext_tmul fun ξ η => ?_
    refine (congrArg (R.toBimodule.right y).unop (R.mapFirst_tmul R _ _ ξ η)).trans ?_
    exact (R.tmul_right y _ η).trans
      ((congrArg _ (R.tmul_right y ξ η)).trans (R.mapFirst_tmul R _ _ ξ _)).symm
  have hR : ∀ x, (R.toBimodule.right y).unop ∘L pairLeftPart Ψ (φ.right _ x) =
      pairLeftPart Ψ (φ.right _ x) ∘L (R.toBimodule.right y).unop := fun x => by
    rw [pairLeftPart_right φ hΨ]
    refine R.ext_tmul fun ξ η => ?_
    refine (congrArg (R.toBimodule.right y).unop (R.mapSecond_tmul R _ _ ξ η)).trans ?_
    refine (R.tmul_right y ξ _).trans (Eq.trans ?_
      ((congrArg _ (R.tmul_right y ξ η)).trans (R.mapSecond_tmul R _ _ ξ _)).symm)
    exact congrArg (R.tmul ξ) (DFunLike.congr_fun (K.black_upper_comm isBlack_gluingBlack
      (IsUpper.rightPart (IsUpper.leftPart isUpper_standard)) (le_refl (1 / 3 : ℝ))
        (C.map toGluingBlack y) x) η)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact ⟨φ.left _ x, rfl, hL x, by rw [← map_star (φ.left _).toStarAlgHom]; exact hL (star x)⟩
  · exact ⟨φ.right _ x, rfl, hR x, by rw [← map_star (φ.right _).toStarAlgHom]; exact hR (star x)⟩

/-- **The bracketing from the left acts faithfully on the fusion of three vacuum sectors.** -/
theorem exists_rep_tripleLeft {P : BicolouredNet A N} (a : BicolouredNet.Fusion F G P)
    (hC : C.IsConformal) (hF : F.IsDefect) (hG : G.IsDefect) (hΨi : Function.Injective Ψ)
    {L : Sector G G} (hL : L.IsVacuum) {U : StandardForm (C.alg gluingInterval).alg}
    (Z : RelativeTensorProduct U R.toBimodule L.secondBimodule) :
    ∃ Φ : (P.alg standard).Elements →⋆ₐ[ℂ] (Z.toBimodule.space →L[ℂ] Z.toBimodule.space),
      IsNormalMap (fun z => Φ z) ∧ Function.Injective Φ ∧
      (∀ w, Φ (a.left standard w) =
        Z.mapFirst Z (pairLeftPart Ψ w) (pairLeftPart_comp_right φ hΨ w)) ∧
      ∀ z, Φ (a.right standard z) = Z.mapSecond Z (L.upper _ (IsUpper.rightPart isUpper_standard) z)
        (upper_rightPart_comp_left L isUpper_standard z) := by
  obtain ⟨M, -, hM, -⟩ := a.realised
  obtain ⟨π, hπn, hπi, hπl, hπr⟩ := exists_realised_on hC a U hM hL hF hG
  have hIb := isUpper_toBlackEnd_standard
  have hMi := injective_upper_of_lo hM hC hF hIb le_rfl
  obtain ⟨κ, T, hT, hTi⟩ := exists_resolution Ψ hΨ.1 (M.upper _ hIb) (M.upper_normal _ _) hMi
  obtain ⟨κ', T', hT', hTi'⟩ := exists_resolution (M.upper _ hIb) (M.upper_normal _ _) Ψ hΨ.1 hΨi
  have hMb : ∀ y, M.upper _ hIb (F.black (BlackEmb.incl (I := toBlackEnd standard)
      isBlack_gluingBlack.1 (le_refl (5 / 3 : ℝ))) (C.map toGluingBlack y)) =
        (M.firstBimodule.right y).unop := fun y => M.upper_black isBlack_gluingBlack hIb _ _
  have hMl : ∀ w, M.upper _ hIb (F.map leftPartToBlackEnd w) =
      M.upper _ (IsUpper.leftPart isUpper_standard) w :=
    fun w => M.upper_incl (IsUpper.leftPart isUpper_standard) hIb _ _ w
  obtain ⟨Φ, hn, hi, hl, hr⟩ := exists_rep_moveFirst (X := R.toBimodule) (X₀ := M.firstBimodule)
    (Y := L.secondBimodule) (a.left standard) (a.right standard)
    ((a.generate standard).2 (subset_generated _)) Z
    (VonNeumannAlgebra.ConnesFusion.fusion U M.firstBimodule L.secondBimodule) (pairLeftPart Ψ)
    (pairLeftPart_comp_right φ hΨ) (M.upper _ (IsUpper.leftPart isUpper_standard))
    (upper_leftPart_comp_right M isUpper_standard) (L.upper _ (IsUpper.rightPart isUpper_standard))
    (upper_rightPart_comp_left L isUpper_standard) hT hT'
    (fun i y => by rw [← pairAction_black φ hΨ y, ← hMb y]; exact hTi i _)
    (fun i y => by rw [← pairAction_black φ hΨ y, ← hMb y]; exact hTi' i _)
    (fun i w => (hTi i (F.map leftPartToBlackEnd w)).trans (congrArg (· ∘L T i) (hMl w)))
    (fun i w => (congrArg (T' i ∘L ·) (hMl w)).symm.trans (hTi' i (F.map leftPartToBlackEnd w)))
    π hπn hπi hπl hπr
  exact ⟨Φ, hn, hi, hl, hr⟩

end Left

section Right

variable {F' : BicolouredNet B N} (ψ : BicolouredNet.Fusion E G F') {K : Sector E E}
  {L : Sector G G} {U : StandardForm (C.alg gluingInterval).alg}
  {R : RelativeTensorProduct U (middleBimodule K) L.secondBimodule}
  {Ψ : (F'.alg (toWhiteEnd standard)).Elements →⋆ₐ[ℂ]
    (R.toBimodule.space →L[ℂ] R.toBimodule.space)}
  (hΨ : IsPairAction' ψ K L R isUpper_toWhiteEnd_standard Ψ)

/-- The inclusion of the continued upper half in the interval reaching to `-5/3`. -/
def rightPartToWhiteEnd : Emb standard.rightPart (toWhiteEnd standard) :=
  Emb.incl (show (-(5 / 3) : ℝ) ≤ -(1 / 3) by norm_num) (le_refl standard.hi)

theorem isPreserving_rightPartToWhiteEnd : rightPartToWhiteEnd.IsPreserving := rfl

/-- The fused defect on the continued upper half, on the fusion of two sectors. -/
def pairRightPart (Ψ : (F'.alg (toWhiteEnd standard)).Elements →⋆ₐ[ℂ]
    (R.toBimodule.space →L[ℂ] R.toBimodule.space)) :
    (F'.alg standard.rightPart).Elements →⋆ₐ[ℂ] (R.toBimodule.space →L[ℂ] R.toBimodule.space) :=
  compHom Ψ (F'.map rightPartToWhiteEnd) (F'.map_oriented _) isPreserving_rightPartToWhiteEnd

include hΨ

/-- It is normal. -/
theorem isNormalMap_pairRightPart : IsNormalMap fun z => pairRightPart Ψ z :=
  isNormalMap_comp (φ := fun w => F'.map rightPartToWhiteEnd w) (π := fun w => Ψ w)
    (F'.map_oriented _).normal hΨ.1

/-- On the first defect it is its action on the first sector. -/
theorem pairRightPart_left (x : (E.alg standard.rightPart.leftPart).Elements) :
    pairRightPart Ψ (ψ.left standard.rightPart x) =
      R.mapFirst R (X' := middleBimodule K)
        (K.upper _ (IsUpper.leftPart (IsUpper.rightPart isUpper_standard)) x)
        (upper_leftPart_comp_right K (IsUpper.rightPart isUpper_standard) x) := by
  obtain ⟨f₁, hf₁⟩ := rightPartToWhiteEnd.exists_isLeftContinuation
  show Ψ (F'.map rightPartToWhiteEnd (ψ.left standard.rightPart x)) = _
  rw [← ψ.left_natural _ f₁ hf₁, hΨ.2.1]
  refine R.mapFirst_congr R ?_ _ _
  rw [show f₁ = Emb.incl (I := standard.rightPart.leftPart) (J := (toWhiteEnd standard).leftPart)
    (show (-(5 / 3) : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 / 3 : ℝ)) from
    Emb.ext (funext fun t => Subtype.ext <| by
      rcases le_total 0 (t : ℝ) with ht | ht
      · exact (hf₁ t).1 ht
      · exact (hf₁ t).2 ⟨t, t.2.1, ht.trans standard.hi_pos.le⟩ rfl ht)]
  exact K.upper_incl (IsUpper.leftPart (IsUpper.rightPart isUpper_standard))
    (IsUpper.leftPart isUpper_toWhiteEnd_standard) _ _ x

/-- On the second defect it is its action on the second sector. -/
theorem pairRightPart_right (y : (G.alg standard.rightPart.rightPart).Elements) :
    pairRightPart Ψ (ψ.right standard.rightPart y) =
      R.mapSecond R (L.upper _ (IsUpper.rightPart (IsUpper.rightPart isUpper_standard)) y)
        (upper_rightPart_comp_left L (IsUpper.rightPart isUpper_standard) y) := by
  obtain ⟨f₂, hf₂⟩ := rightPartToWhiteEnd.exists_isRightContinuation
  show Ψ (F'.map rightPartToWhiteEnd (ψ.right standard.rightPart y)) = _
  rw [← ψ.right_natural _ f₂ hf₂, hΨ.2.2]
  refine R.ext_tmul fun ξ η => ?_
  refine (R.mapSecond_tmul R _ _ ξ η).trans (Eq.trans ?_ (R.mapSecond_tmul R _ _ ξ η).symm)
  rw [show f₂ = Emb.incl (I := standard.rightPart.rightPart) (J := (toWhiteEnd standard).rightPart)
    (le_refl (-(1 / 3) : ℝ)) (le_refl standard.hi) from
    Emb.ext (funext fun t => Subtype.ext <| by
      rcases le_total (t : ℝ) 0 with ht | ht
      · exact (hf₂ t).1 ht
      · exact (hf₂ t).2 ⟨t, (show (-(1 / 3) : ℝ) ≤ 0 by norm_num).trans ht, t.2.2⟩ rfl ht)]
  exact congrArg (fun T : L.space →L[ℂ] L.space => R.tmul ξ (T η))
    (L.upper_incl (IsUpper.rightPart (IsUpper.rightPart isUpper_standard))
      (IsUpper.rightPart isUpper_toWhiteEnd_standard) _ _ y)

/-- The gluing interval on the white side acts from the left. -/
theorem pairAction_white (n : (B.alg gluingInterval).Elements) :
    Ψ (F'.white (WhiteEmb.incl (I := toWhiteEnd standard) (J := gluingWhite)
      (show (-(5 / 3) : ℝ) ≤ -5 / 3 by norm_num) isWhite_gluingWhite.2) (B.map toGluingWhite n)) =
        R.toBimodule.left n := by
  rw [← ψ.left_white (WhiteEmb.incl (I := toWhiteEnd standard) (J := gluingWhite)
      (show (-(5 / 3) : ℝ) ≤ -5 / 3 by norm_num) isWhite_gluingWhite.2)
    (WhiteEmb.incl (I := (toWhiteEnd standard).leftPart) (J := gluingWhite)
      (show (-(5 / 3) : ℝ) ≤ -5 / 3 by norm_num) isWhite_gluingWhite.2) (fun _ => rfl), hΨ.2.1]
  refine R.ext_tmul fun ξ η => ?_
  refine (R.mapFirst_tmul R _ _ ξ η).trans (Eq.trans ?_ (R.left_tmul_comp n ξ η).symm)
  refine congrArg (fun ζ => R.tmul ζ η) (Subtype.ext ?_)
  exact congrArg (fun T : K.space →L[ℂ] K.space => T ∘L (ξ.1 : U.space →L[ℂ] K.space))
    (K.upper_white isWhite_gluingWhite (IsUpper.leftPart isUpper_toWhiteEnd_standard) _ _)

/-- The continued upper half commutes with the left action. -/
theorem pairRightPart_comp_left (w : (F'.alg standard.rightPart).Elements)
    (n : (B.alg gluingInterval).Elements) :
    pairRightPart Ψ w ∘L R.toBimodule.left n = R.toBimodule.left n ∘L pairRightPart Ψ w := by
  refine (commute_of_generators ((ψ.generate _).2 (subset_generated _)) (pairRightPart Ψ)
    (isNormalMap_pairRightPart ψ hΨ) _ ?_ w).symm
  have hR : ∀ x, R.toBimodule.left n ∘L pairRightPart Ψ (ψ.right _ x) =
      pairRightPart Ψ (ψ.right _ x) ∘L R.toBimodule.left n := fun x => by
    rw [pairRightPart_right ψ hΨ]
    refine R.ext_tmul fun ξ η => ?_
    refine (congrArg (R.toBimodule.left n) (R.mapSecond_tmul R _ _ ξ η)).trans ?_
    exact (R.left_tmul_comp n ξ _).trans
      ((congrArg _ (R.left_tmul_comp n ξ η)).trans (R.mapSecond_tmul R _ _ _ η)).symm
  have hL : ∀ x, R.toBimodule.left n ∘L pairRightPart Ψ (ψ.left _ x) =
      pairRightPart Ψ (ψ.left _ x) ∘L R.toBimodule.left n := fun x => by
    rw [pairRightPart_left ψ hΨ]
    refine R.ext_tmul fun ξ η => ?_
    refine (congrArg (R.toBimodule.left n) (R.mapFirst_tmul R _ _ ξ η)).trans ?_
    refine (R.left_tmul_comp n _ η).trans (Eq.trans ?_
      ((congrArg _ (R.left_tmul_comp n ξ η)).trans (R.mapFirst_tmul R _ _ _ η)).symm)
    refine congrArg (fun ζ => R.tmul ζ η) (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
    exact DFunLike.congr_fun (K.white_upper_comm isWhite_gluingWhite
      (IsUpper.leftPart (IsUpper.rightPart isUpper_standard))
      (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) (B.map toGluingWhite n) x) (ξ.1 v)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact ⟨ψ.left _ x, rfl, hL x, by rw [← map_star (ψ.left _).toStarAlgHom]; exact hL (star x)⟩
  · exact ⟨ψ.right _ x, rfl, hR x, by rw [← map_star (ψ.right _).toStarAlgHom]; exact hR (star x)⟩

/-- **The bracketing from the right acts faithfully on the fusion of three vacuum sectors.** -/
theorem exists_rep_tripleRight {Q : BicolouredNet A N} (b : BicolouredNet.Fusion D F' Q)
    (hB : B.IsConformal) (hD : D.IsDefect) (hF' : F'.IsDefect) (hΨi : Function.Injective Ψ)
    {H : Sector D D} (hH : H.IsVacuum) {S : StandardForm (B.alg gluingInterval).alg}
    (Z : RelativeTensorProduct S H.firstBimodule R.toBimodule) :
    ∃ Φ : (Q.alg standard).Elements →⋆ₐ[ℂ] (Z.toBimodule.space →L[ℂ] Z.toBimodule.space),
      IsNormalMap (fun z => Φ z) ∧ Function.Injective Φ ∧
      (∀ x, Φ (b.left standard x) = Z.mapFirst Z (H.upper _ (IsUpper.leftPart isUpper_standard) x)
        (upper_leftPart_comp_right H isUpper_standard x)) ∧
      ∀ w, Φ (b.right standard w) =
        Z.mapSecond Z (pairRightPart Ψ w) (pairRightPart_comp_left ψ hΨ w) := by
  obtain ⟨-, M, -, hM, -⟩ := b.realised
  obtain ⟨π, hπn, hπi, hπl, hπr⟩ := exists_realised_on hB b S hH hM hD hF'
  have hIw := isUpper_toWhiteEnd_standard
  have hMi := injective_upper_of_hi hM hB hF' hIw le_rfl
  obtain ⟨κ, T, hT, hTi⟩ := exists_resolution Ψ hΨ.1 (M.upper _ hIw) (M.upper_normal _ _) hMi
  obtain ⟨κ', T', hT', hTi'⟩ := exists_resolution (M.upper _ hIw) (M.upper_normal _ _) Ψ hΨ.1 hΨi
  have hMw : ∀ n, M.upper _ hIw (F'.white (WhiteEmb.incl (I := toWhiteEnd standard)
      (J := gluingWhite) (show (-(5 / 3) : ℝ) ≤ -5 / 3 by norm_num) isWhite_gluingWhite.2)
      (B.map toGluingWhite n)) =
        M.secondBimodule.left n := fun n => M.upper_white isWhite_gluingWhite hIw _ _
  have hMr : ∀ w, M.upper _ hIw (F'.map rightPartToWhiteEnd w) =
      M.upper _ (IsUpper.rightPart isUpper_standard) w :=
    fun w => M.upper_incl (IsUpper.rightPart isUpper_standard) hIw _ _ w
  obtain ⟨Φ, hn, hi, hl, hr⟩ := exists_rep_moveSecond (X := H.firstBimodule) (Y := R.toBimodule)
    (Y₀ := M.secondBimodule) (b.left standard) (b.right standard)
    ((b.generate standard).2 (subset_generated _)) Z
    (VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule M.secondBimodule)
    (H.upper _ (IsUpper.leftPart isUpper_standard))
    (upper_leftPart_comp_right H isUpper_standard) (pairRightPart Ψ)
    (pairRightPart_comp_left ψ hΨ) (M.upper _ (IsUpper.rightPart isUpper_standard))
    (upper_rightPart_comp_left M isUpper_standard) hT hT'
    (fun i n => by rw [← pairAction_white ψ hΨ n, ← hMw n]; exact hTi i _)
    (fun i n => by rw [← pairAction_white ψ hΨ n, ← hMw n]; exact hTi' i _)
    (fun i w => (hTi i (F'.map rightPartToWhiteEnd w)).trans (congrArg (· ∘L T i) (hMr w)))
    (fun i w => (congrArg (T' i ∘L ·) (hMr w)).symm.trans (hTi' i (F'.map rightPartToWhiteEnd w)))
    π hπn hπi hπl hπr
  exact ⟨Φ, hn, hi, hl, hr⟩

end Right

end FieldTheoryResults.ConformalNets
