/-
Identity sectors with the colours exchanged.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.Dual.DefectIsoTransport
import Canon.Lemmas.ConformalNet.Dual.FusionExchanged

/-!
# Mirrored identity sectors

A half turn followed by turning upside down is the reflection that exchanges the colours. It
carries a right identity sector to a left one, and a left one to a right one.

## Main results

* `ConformalNet.Sector.IsRightIdentity.mirrored`, `ConformalNet.Sector.IsLeftIdentity.mirrored`.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B : Net}

/-- The inverse of the identification of an identity defect with its exchanged one. -/
theorem BicolouredNet.identityExchanged_symm_apply (A : Net) (I : BiInterval)
    (x : (A.alg I.oriented).Elements) (g : Interval.Emb I.oriented I.exchanged.oriented)
    (hg : ∀ t, (g t : ℝ) = t) : (BicolouredNet.identityExchanged A).symm.hom I x = A.map g x :=
  ((BicolouredNet.identityExchanged A).bijective I).1 <|
    ((BicolouredNet.identityExchanged A).hom_symm_apply I x).trans
      (((A.map_map_eq (BicolouredNet.orientedExchanged I) g (Interval.Emb.id _) hg x).trans
        (A.map_id _ x)).symm)

namespace Sector

variable {D E : BicolouredNet A B}

/-- The upper half of a mirrored sector is the upper half, transposed. -/
theorem mirrored_upper (L : Sector D E) {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v)
    (x : (D.exchanged.alg standard).Elements) :
    (L.rotated.turned hj).upper standard isUpper_standard x =
      transpose j (L.upper standard isUpper_standard (D.map standardExchanged x)) :=
  congrArg (transpose j) (L.rotated_toBimodule_right x)

/-- The lower half of a mirrored sector is the lower half, transposed. -/
theorem mirrored_lower (L : Sector D E) {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v)
    (x : (E.exchanged.alg standard.reverse).Elements) :
    (L.rotated.turned hj).lower standard.reverse isLower_standard_reverse x =
      transpose j (L.lower standard.reverse isLower_standard_reverse
        (E.map standard.flip (E.map standardExchanged (E.exchanged.map standard.reverse.flip x)))) :=
  congrArg (transpose j) (L.rotated_toBimodule_left (E.exchanged.map standard.reverse.flip x))

/-- A unitary that carries one representation to another carries their transposes. -/
theorem intertwine_transpose {M : VonNeumannAlgCat.{0}} {H L : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {π : M.Elements →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : M.Elements →⋆ₐ[ℂ] (L →L[ℂ] L)}
    (U : H ≃ₗᵢ[ℂ] L) (hU : ∀ x v, U (π x v) = ρ x (U v)) {h : H ≃ₗᵢ⋆[ℂ] H}
    (hh : ∀ v, h (h v) = v) {j : L ≃ₗᵢ⋆[ℂ] L} (hj : ∀ v, j (j v) = v) (x : M.Elements) (v : H) :
    ((h.trans U).trans j) (transpose h (π x) v) =
      transpose j (ρ x) (((h.trans U).trans j) v) := by
  show j (U (h (h (star (π x) (h v))))) = j (star (ρ x) (j (j (U (h v)))))
  rw [hh, hj, ← map_star, ← map_star, hU]

variable {F : BicolouredNet A B}

/-- **A mirrored right identity sector is a left one.** -/
theorem IsRightIdentity.mirrored {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F}
    {L : Sector F D}
    (h : L.IsRightIdentity φ) {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v) :
    (L.rotated.turned hj).IsLeftIdentity
      (φ.exchanged.congr (BicolouredNet.identityExchanged B).symm (DefectIso.refl _)
        (DefectIso.refl _)) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  obtain ⟨i, hi⟩ := exists_conjugation H.space
  let c : Interval.Emb standard.leftPart.oriented standard.rightPart.oriented :=
    Interval.Emb.reflect 0
      (by norm_num [BiInterval.oriented, standard, leftPart, rightPart])
      (by norm_num [BiInterval.oriented, standard, leftPart, rightPart])
  let e : Emb standard.rightPart standard.leftPart.exchanged :=
    Emb.incl (show -(1 / 3 : ℝ) ≤ -(1 / 3) from le_rfl) (show (1 : ℝ) ≤ - -1 by norm_num)
  refine ⟨fun s => -Φ (-s), hΦ, H.rotated.turned hi, (i.trans U).trans j,
    standardExchanged.compWhite (r.exchanged.comp c), standardExchanged.comp (l.exchanged.comp e),
    hH.rotated.turned hi, fun u => ?_, fun u => ?_, fun x v => ?_, fun y v => ?_, fun x v => ?_⟩
  · show -(r.toFun (c u) : ℝ) = -Φ (-((u : ℝ) - 1 / 3))
    rw [hr]
    congr 2
    show 0 - (u : ℝ) + 1 / 3 = _
    ring
  · show -(l.toFun ⟨-(u : ℝ), _⟩ : ℝ) = -Φ (-((u : ℝ) + 1 / 3))
    rw [hl]
    congr 2
    ring
  · rw [mirrored_upper, mirrored_upper]
    have hy : F.map standardExchanged ((φ.exchanged.congr (BicolouredNet.identityExchanged B).symm
        (DefectIso.refl _) (DefectIso.refl _)).left standard x) =
        φ.right standard (B.map c x) := by
      show F.map standardExchanged (φ.right standard.exchanged
        ((BicolouredNet.identityExchanged B).symm.hom standard.leftPart x)) = _
      refine (φ.right_natural standardExchanged standardRightExchanged
        isRightContinuation_standardRightExchanged _).symm.trans (congrArg (φ.right standard) ?_)
      rw [BicolouredNet.identityExchanged_symm_apply B standard.leftPart x
        (Interval.Emb.incl
          (by norm_num [BiInterval.oriented, BiInterval.exchanged, standard, leftPart])
          (by norm_num [BiInterval.oriented, BiInterval.exchanged, standard, leftPart]))
        fun _ => rfl]
      refine B.map_map_eq _ _ c (fun t => ?_) x
      show standard.rightPart.sign * (standard.exchanged.rightPart.sign * (t : ℝ)) = 0 - (t : ℝ)
      norm_num [BiInterval.sign, standard, rightPart, BiInterval.exchanged]
    have hx : D.map standardExchanged (D.exchanged.white
        (standardExchanged.compWhite (r.exchanged.comp c)) x) = D.black r (B.map c x) := by
      refine ((D.map_black _ _ x).symm.trans ?_).trans (D.black_comp r c x)
      exact congrArg (fun g => D.black g x) (BiInterval.BlackEmb.ext (funext fun u =>
        Subtype.ext (neg_neg _)))
    erw [hy, hx]
    refine intertwine_transpose (π := (H.upper _ isUpper_standard).comp
      ((D.black_oriented r).toNormalStarAlgHom ⟨fun _ => rfl, fun _ a b hab => ?_⟩).toStarAlgHom)
      (ρ := (L.upper _ isUpper_standard).comp (φ.right standard).toStarAlgHom) U h₂ hi hj
      (B.map c x) v
    show (r.toFun a : ℝ) < r.toFun b
    have hm : StrictMono fun s => -Φ (-s) := strictMono_of_deriv_pos hΦ.2.1
    have hab' : (a : ℝ) < b := hab
    have h' := hm (show -((b : ℝ) + 1 / 3) < -((a : ℝ) + 1 / 3) by linarith)
    simp only [neg_neg] at h'
    rw [hr, hr]
    linarith
  · rw [mirrored_upper, mirrored_upper]
    have hy : F.map standardExchanged ((φ.exchanged.congr (BicolouredNet.identityExchanged B).symm
        (DefectIso.refl _) (DefectIso.refl _)).right standard y) =
        φ.left standard (D.map standardLeftExchanged (D.map standard.rightPartExchanged y)) :=
      (φ.left_natural standardExchanged standardLeftExchanged
        isLeftContinuation_standardLeftExchanged _).symm
    have hx : D.map standardExchanged (D.exchanged.map
        (standardExchanged.comp (l.exchanged.comp e)) y) =
        D.map l (D.map standardLeftExchanged (D.map standard.rightPartExchanged y)) := by
      refine (D.map_comp _ _ y).symm.trans (Eq.trans ?_ ((D.map_comp l _ y).trans
        (congrArg (D.map l) (D.map_comp standardLeftExchanged standard.rightPartExchanged y))))
      refine congrArg (fun g => D.map g y) (BiInterval.Emb.ext (funext fun u => Subtype.ext ?_))
      show - -(l.toFun ⟨- -(u : ℝ), _⟩ : ℝ) = l.toFun ⟨(u : ℝ), _⟩
      simp only [neg_neg]
    erw [hy, hx]
    exact intertwine_transpose (π := (H.upper _ isUpper_standard).comp
      ((D.map_oriented l).toNormalStarAlgHom rfl).toStarAlgHom)
      (ρ := (L.upper _ isUpper_standard).comp (φ.left standard).toStarAlgHom) U h₁ hi hj _ v
  · rw [mirrored_lower, mirrored_lower]
    exact intertwine_transpose U h₃ hi hj _ v

/-- **A mirrored left identity sector is a right one.** -/
theorem IsLeftIdentity.mirrored {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {L : Sector F D}
    (h : L.IsLeftIdentity φ) {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v) :
    (L.rotated.turned hj).IsRightIdentity
      (φ.exchanged.congr (DefectIso.refl _) (BicolouredNet.identityExchanged A).symm
        (DefectIso.refl _)) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  obtain ⟨i, hi⟩ := exists_conjugation H.space
  let c : Interval.Emb standard.rightPart.oriented standard.leftPart.oriented :=
    Interval.Emb.reflect 0
      (by norm_num [BiInterval.oriented, standard, leftPart, rightPart])
      (by norm_num [BiInterval.oriented, standard, leftPart, rightPart])
  let e : Emb standard.leftPart standard.rightPart.exchanged :=
    Emb.incl (show -(1 : ℝ) ≤ -1 from le_rfl) (show (1 / 3 : ℝ) ≤ - -(1 / 3) by norm_num)
  refine ⟨fun s => -Φ (-s), ?_, H.rotated.turned hi, (i.trans U).trans j,
    standardExchanged.comp (r.exchanged.comp e), standardExchanged.compBlack (l.exchanged.comp c),
    hH.rotated.turned hi, fun u => ?_, fun u => ?_, fun y v => ?_, fun x v => ?_, fun x v => ?_⟩
  · show IsLeftCollapse fun s => - -Φ (- -s)
    simpa only [neg_neg] using hΦ
  · show -(r.toFun ⟨-(u : ℝ), _⟩ : ℝ) = -Φ (-((u : ℝ) - 1 / 3))
    rw [hr]
    congr 2
    ring
  · show -(l.toFun (c u) : ℝ) = -Φ (-((u : ℝ) + 1 / 3))
    rw [hl]
    congr 2
    show 0 - (u : ℝ) - 1 / 3 = _
    ring
  · rw [mirrored_upper, mirrored_upper]
    have hy : F.map standardExchanged ((φ.exchanged.congr (DefectIso.refl _)
        (BicolouredNet.identityExchanged A).symm (DefectIso.refl _)).left standard y) =
        φ.right standard (D.map standardRightExchanged y) :=
      (φ.right_natural standardExchanged standardRightExchanged
        isRightContinuation_standardRightExchanged _).symm
    have hx : D.map standardExchanged (D.exchanged.map
        (standardExchanged.comp (r.exchanged.comp e)) y) =
        D.map r (D.map standardRightExchanged y) := by
      refine (D.map_comp _ _ y).symm.trans (Eq.trans ?_ (D.map_comp r _ y))
      refine congrArg (fun g => D.map g y) (BiInterval.Emb.ext (funext fun u => Subtype.ext ?_))
      show - -(r.toFun ⟨- -(u : ℝ), _⟩ : ℝ) = r.toFun ⟨(u : ℝ), _⟩
      simp only [neg_neg]
    erw [hy, hx]
    exact intertwine_transpose (π := (H.upper _ isUpper_standard).comp
      ((D.map_oriented r).toNormalStarAlgHom rfl).toStarAlgHom)
      (ρ := (L.upper _ isUpper_standard).comp (φ.right standard).toStarAlgHom) U h₂ hi hj _ v
  · rw [mirrored_upper, mirrored_upper]
    have hy : F.map standardExchanged ((φ.exchanged.congr (DefectIso.refl _)
        (BicolouredNet.identityExchanged A).symm (DefectIso.refl _)).right standard x) =
        φ.left standard (A.map c x) := by
      show F.map standardExchanged (φ.left standard.exchanged
        ((BicolouredNet.identity A).map standard.rightPartExchanged
          ((BicolouredNet.identityExchanged A).symm.hom standard.rightPart x))) = _
      refine (φ.left_natural standardExchanged standardLeftExchanged
        isLeftContinuation_standardLeftExchanged _).symm.trans
        (congrArg (φ.left standard) ?_)
      rw [BicolouredNet.identityExchanged_symm_apply A standard.rightPart x
        (Interval.Emb.incl
          (by norm_num [BiInterval.oriented, BiInterval.exchanged, standard, rightPart])
          (by norm_num [BiInterval.oriented, BiInterval.exchanged, standard, rightPart]))
        fun _ => rfl]
      refine ((BicolouredNet.identity A).map_comp standardLeftExchanged standard.rightPartExchanged
        _).symm.trans ?_
      refine A.map_map_eq _ _ c (fun t => ?_) x
      show standard.leftPart.sign * (standard.rightPart.exchanged.sign * (t : ℝ)) = 0 - (t : ℝ)
      norm_num [BiInterval.sign, standard, leftPart, rightPart, BiInterval.exchanged]
    have hx : D.map standardExchanged (D.exchanged.black
        (standardExchanged.compBlack (l.exchanged.comp c)) x) = D.white l (A.map c x) := by
      refine ((D.map_white _ _ x).symm.trans ?_).trans (D.white_comp l c x)
      exact congrArg (fun g => D.white g x) (BiInterval.WhiteEmb.ext (funext fun u =>
        Subtype.ext (neg_neg _)))
    erw [hy, hx]
    refine intertwine_transpose (π := (H.upper _ isUpper_standard).comp
      ((D.white_oriented l).toNormalStarAlgHom ⟨fun _ => rfl, fun _ a b hab => ?_⟩).toStarAlgHom)
      (ρ := (L.upper _ isUpper_standard).comp (φ.left standard).toStarAlgHom) U h₁ hi hj
      (A.map c x) v
    show (l.toFun a : ℝ) < l.toFun b
    have hab' : (a : ℝ) < b := hab
    rw [hl, hl]
    exact strictMono_of_deriv_pos hΦ.2.1 (by linarith)
  · rw [mirrored_lower, mirrored_lower]
    exact intertwine_transpose U h₃ hi hj _ v

end Sector

end ConformalNet
