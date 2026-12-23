/-
The triangle of the associator of fusion and the identity sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangleParts
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangleUnitary
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalAssociator
import Canon.Lemmas.ConformalNet.Dual.DefectIso

/-!
# The triangle of the associator and the identity sectors

Let `D` and `E` be composable defects. The right identity sector of `D` fused horizontally with a
vacuum sector of `E`, and a vacuum sector of `D` fused with the left identity sector of `E`, go
from the two bracketings of `D`, the identity defect and `E` to the fusion of `D` and `E`. Along
the associator the two are unitarily equivalent: on one gluing they differ by the unitary that
moves the collapsed gap across the junction.

## Main results

* `FieldTheoryResults.ConformalNets.associator_triangle`: the triangle, as classes of sectors.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isUpper_leftPart isUpper_rightPart isLower_leftPart
  isLower_rightPart isLower_standard_reverse)

variable {A B C : Net}

/-- The operators of a realised fusion seen on another gluing. -/
theorem exists_realised_onGluing {D₁ E₁ D₁' E₁' : BicolouredNet A B}
    {D₂ E₂ D₂' E₂' : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C} {H : Sector D₁ E₁}
    {K : Sector D₂ E₂} {L : Sector F₁ F₂} {H₀ : Sector D₁' E₁'} {K₀ : Sector D₂' E₂'}
    {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
    (h : Sector.IsHorizontalFusion φ ψ H K L) (G₀ : Sector.Gluing H₀ K₀)
    (U : H₀.space ≃ₗᵢ[ℂ] H.space)
    (hU : ∀ z v, U (H₀.black _ isBlack_gluingBlack z v) =
      H.black _ isBlack_gluingBlack z (U v))
    (V : K₀.space ≃ₗᵢ[ℂ] K.space)
    (hV : ∀ z v, V (K₀.white _ isWhite_gluingWhite z v) =
      K.white _ isWhite_gluingWhite z (V v)) :
    ∃ e : L.space ≃ₗᵢ[ℂ] G₀.space,
      (∀ x a, (∀ v, U (a v) = H.upper _ isUpper_leftPart x (U v)) →
        G₀.ActsOnFirst a (e.conjStarAlgEquiv (L.upper _ isUpper_standard (φ.left _ x)))) ∧
      (∀ y b, (∀ v, V (b v) = K.upper _ isUpper_rightPart y (V v)) →
        G₀.ActsOnSecond b (e.conjStarAlgEquiv (L.upper _ isUpper_standard (φ.right _ y)))) ∧
      (∀ x a, (∀ v, U (a v) = H.lower _ isLower_leftPart x (U v)) →
        G₀.ActsOnFirst a
          (e.conjStarAlgEquiv (L.lower _ isLower_standard_reverse (ψ.left _ x)))) ∧
      ∀ y b, (∀ v, V (b v) = K.lower _ isLower_rightPart y (V v)) →
        G₀.ActsOnSecond b
          (e.conjStarAlgEquiv (L.lower _ isLower_standard_reverse (ψ.right _ y))) := by
  obtain ⟨G, W, h₁, h₂, h₃, h₄⟩ := h.hasFusedHalves
  have hU' : ∀ z v, U.symm (H.black _ isBlack_gluingBlack z v) =
      H₀.black _ isBlack_gluingBlack z (U.symm v) := fun z v => U.injective (by
    rw [U.apply_symm_apply, hU, U.apply_symm_apply])
  have hV' : ∀ z v, V.symm (K.white _ isWhite_gluingWhite z v) =
      K₀.white _ isWhite_gluingWhite z (V.symm v) := fun z v => V.injective (by
    rw [V.apply_symm_apply, hV, V.apply_symm_apply])
  obtain ⟨e, he₁, he₂⟩ := G.exists_transport_both G₀ U.symm hU' V.symm hV'
  have back : ∀ (a : H₀.space →L[ℂ] H₀.space) (a' : H.space →L[ℂ] H.space),
      (∀ v, U (a v) = a' (U v)) → ∀ v, U.symm (a' v) = a (U.symm v) := fun a a' ha v =>
    U.injective (by rw [U.apply_symm_apply, ha, U.apply_symm_apply])
  have back' : ∀ (b : K₀.space →L[ℂ] K₀.space) (b' : K.space →L[ℂ] K.space),
      (∀ v, V (b v) = b' (V v)) → ∀ v, V.symm (b' v) = b (V.symm v) := fun b b' hb v =>
    V.injective (by rw [V.apply_symm_apply, hb, V.apply_symm_apply])
  exact ⟨W.symm.trans e, fun x a ha => he₁ _ a _ (back a _ ha) (h₁ x),
    fun y b hb => he₂ _ b _ (back' b _ hb) (h₂ y),
    fun x a ha => he₁ _ a _ (back a _ ha) (h₃ x), fun y b hb => he₂ _ b _ (back' b _ hb) (h₄ y)⟩

variable {D D₁ : BicolouredNet A B} {E E₁ : BicolouredNet B C} {F P Q : BicolouredNet A C}
  {ρ : BicolouredNet.Fusion D (BicolouredNet.identity B) D₁}
  {ψ : BicolouredNet.Fusion (BicolouredNet.identity B) E E₁}
  {φ : BicolouredNet.Fusion D E F} {a : BicolouredNet.Fusion D₁ E P}
  {b : BicolouredNet.Fusion D E₁ Q} {α : DefectIso P Q}
  {R : Sector D₁ D} {L : Sector E₁ E} {HD : Sector D D} {HE : Sector E E} {X : Sector P F}
  {Y : Sector Q F}

/-- Conjugation by a unitary keeps a representation normal. -/
theorem isNormalMap_conj {M : VonNeumannAlgCat.{0}} {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] {π : M.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)} (hπ : IsNormalMap fun z => π z)
    (e : V ≃ₗᵢ[ℂ] W) : IsNormalMap fun z => e.conjStarAlgEquiv.toStarAlgHom.comp π z := by
  have h := hπ.compress (e.symm.toContinuousLinearEquiv : W →L[ℂ] V)
    e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  rwa [e.symm.adjoint_eq_symm] at h

/-- **The two bracketings over a fusion.** Let the two bracketings act on a space, both through
the same continued parts of `D` and `E`, the one with the gap collapsed inside `D`, the other
with it collapsed inside `E`. A unitary that commutes with whatever commutes with both parts
carries the one action to the other read through the associator. -/
theorem exists_bracketUnitary (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (hα : BicolouredNet.IsAssociator ρ a ψ b α) {Φ Ψ : ℝ → ℝ} (hΦ : Sector.IsRightCollapse Φ)
    (hΨ : Sector.IsLeftCollapse Ψ) {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [CompleteSpace S] {ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
    {r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
    {πX : (P.alg standard).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
    {πY : (Q.alg standard).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)} (hℓ : IsNormalMap fun x => ℓ x)
    (hr : IsNormalMap fun z => r z) (hcomm : ∀ x z, Commute (ℓ x) (r z))
    (hπX : IsNormalMap fun z => πX z) (hπY : IsNormalMap fun z => πY z)
    (l : BiInterval.Emb standard.leftPart standard.leftPart)
    (hl : ∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3))
    (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart)
    (hq : ∀ u, (q.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3))
    (q' : BiInterval.WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart)
    (hq' : ∀ u, (q'.toFun u : ℝ) = Ψ ((u : ℝ) - 1 / 3))
    (p : BiInterval.Emb standard.rightPart standard.rightPart)
    (hp : ∀ u, (p.toFun u : ℝ) = Ψ ((u : ℝ) + 1 / 3))
    (X₁ : ∀ x, πX (a.left standard (ρ.left standard.leftPart x)) = ℓ (D.map l x))
    (X₂ : ∀ m, πX (a.left standard (ρ.right standard.leftPart m)) = ℓ (D.black q m))
    (X₃ : ∀ z, πX (a.right standard z) = r z) (Y₁ : ∀ x, πY (b.left standard x) = ℓ x)
    (Y₂ : ∀ m, πY (b.right standard (ψ.left standard.rightPart m)) = r (E.white q' m))
    (Y₃ : ∀ z, πY (b.right standard (ψ.right standard.rightPart z)) = r (E.map p z)) :
    ∃ T ∈ unitary (S →L[ℂ] S),
      (∀ Z, (∀ x, Commute Z (ℓ x)) → (∀ z, Commute Z (r z)) → Commute Z T) ∧
        ∀ z, T ∘L πX z = πY (α.hom standard z) ∘L T := by
  -- the left identity part crosses the junction on the first bracketing
  let τ : (E₁.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S) :=
    πX.comp ((α.symm.hom standard).comp (b.right standard)).toStarAlgHom
  have hτ : IsNormalMap fun w => τ w :=
    isNormalMap_comp (φ := fun w => ((α.symm.hom standard).comp (b.right standard)).toStarAlgHom w)
      ((α.symm.hom standard).comp (b.right standard)).isNormal hπX
  have hτl : ∀ (q₁ : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart),
      (∀ u, (q₁.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3)) →
        ∀ m, τ (ψ.left standard.rightPart m) = ℓ (D.black q₁ m) := fun q₁ hq₁ m => by
    rw [show q₁ = q from BiInterval.BlackEmb.ext (funext fun u => Subtype.ext
      ((hq₁ u).trans (hq u).symm)), ← X₂ m]
    refine congrArg πX ?_
    show α.symm.hom standard (b.right standard (ψ.left standard.rightPart m)) = _
    rw [← (hα standard).2.1 m]
    exact α.symm_hom_apply standard _
  have hτr : ∀ z, τ (ψ.right standard.rightPart z) = r z := fun z => by
    refine Eq.trans (congrArg πX ?_) (X₃ z)
    show α.symm.hom standard (b.right standard (ψ.right standard.rightPart z)) = _
    rw [← (hα standard).2.2 z]
    exact α.symm_hom_apply standard _
  obtain ⟨T, hT, hTc, hT₁, hT₂, hT₃⟩ := exists_gapUnitary hB hD hE (ψ := ψ) hΦ hΨ hℓ hr hcomm hτ
    hτl hτr l hl q hq q' hq' p hp
  refine ⟨T, hT, hTc, fun z => comp_eq_of_iterated ρ a standard
    (π' := πY.comp (α.hom standard).toStarAlgHom) hπX
    (isNormalMap_comp (φ := fun z => (α.hom standard).toStarAlgHom z)
      (α.hom standard).isNormal hπY) T (fun x => ?_) (fun m => ?_) (fun w => ?_) z⟩
  · show T * πX _ = πY (α.hom standard _) * T
    rw [X₁, (hα standard).1 x]
    exact (hT₁ x).trans (congrArg (· * T) (Y₁ x).symm)
  · show T * πX _ = πY (α.hom standard _) * T
    rw [X₂, (hα standard).2.1 m]
    exact (hT₂ m).trans (congrArg (· * T) (Y₂ m).symm)
  · show T * πX _ = πY (α.hom standard _) * T
    rw [X₃, (hα standard).2.2 w]
    exact (hT₃ w).trans (congrArg (· * T) (Y₃ w).symm)

/-- **The triangle.** The right identity sector of `D` fused with a vacuum sector of `E` is
unitarily equivalent to a vacuum sector of `D` fused with the left identity sector of `E`, read
above through the associator. -/
theorem associator_triangle (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (hα : BicolouredNet.IsAssociator ρ a ψ b α) (hR : R.IsRightIdentity ρ)
    (hL : L.IsLeftIdentity ψ) (hHD : HD.IsVacuum) (hHE : HE.IsVacuum)
    (hX : Sector.IsHorizontalFusion a φ R HE X) (hY : Sector.IsHorizontalFusion b φ HD L Y) :
    X.toBimodule.IsUnitarilyEquivalent (Y.congrUpper α).toBimodule := by
  obtain ⟨Φ, H, U, l, q, hΦ, hH, hl, hq, hUg, hUl, hUq, hUlow⟩ :=
    exists_rightIdentity_parts hB hR
  obtain ⟨Ψ, K, V, q', p, hΨ, hK, hq', hp, hVg, hVq, hVp, hVlow⟩ :=
    exists_leftIdentity_parts hB hL
  obtain ⟨UD, hUDu, hUDl⟩ := hH.exists_unitary_halves hHD
  obtain ⟨UE, hUEu, hUEl⟩ := hK.exists_unitary_halves hHE
  obtain ⟨G', -⟩ := id hX
  obtain ⟨RT⟩ := G'.std.nonempty_relativeTensorProduct H.firstBimodule K.secondBimodule
  let G : Sector.Gluing H K := ⟨G'.std, RT⟩
  obtain ⟨eX, hX₁, hX₂, hX₃, hX₄⟩ := exists_realised_onGluing (φ := a) (ψ := φ)
    (L := X) (H := R) (K := HE) hX G U hUg UE
    (Sector.map_white_gluing UE hUEu hUEl hB)
  obtain ⟨eY, hY₁, hY₂, hY₃, hY₄⟩ := exists_realised_onGluing hY G UD
    (Sector.map_black_gluing UD hUDu hUDl hB) V hVg
  let ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) := leftOp G
  let r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) := rightOp G
  let πX : (P.alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    eX.conjStarAlgEquiv.toStarAlgHom.comp (X.upper _ isUpper_standard)
  let πY : (Q.alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    eY.conjStarAlgEquiv.toStarAlgHom.comp (Y.upper _ isUpper_standard)
  have hπX : IsNormalMap fun z => πX z := isNormalMap_conj (X.upper_normal _ isUpper_standard) eX
  have hπY : IsNormalMap fun z => πY z := isNormalMap_conj (Y.upper_normal _ isUpper_standard) eY
  have hfst : ∀ {T : G.space →L[ℂ] G.space} (x : (D.alg standard.leftPart).Elements),
      G.ActsOnFirst (H.upper _ isUpper_leftPart x) T → T = ℓ x := fun x hT =>
    G.actsOnFirst_unique (Sector.upper_comp_mem_boundedVectors G x) hT (actsOnFirst_leftOp G x)
  have hsnd : ∀ {T : G.space →L[ℂ] G.space} (y : (E.alg standard.rightPart).Elements),
      G.ActsOnSecond (K.upper _ isUpper_rightPart y) T → T = r y := fun y hT =>
    G.actsOnSecond_unique hT (actsOnSecond_rightOp G y)
  have hUE' : ∀ z v, UE (K.upper _ isUpper_rightPart z v) =
      HE.upper _ isUpper_rightPart z (UE v) := fun z v => by
    rw [← K.upper_incl isUpper_rightPart isUpper_standard
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)),
      ← HE.upper_incl isUpper_rightPart isUpper_standard
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))]
    exact hUEu _ v
  have hUD' : ∀ x v, UD (H.upper _ isUpper_leftPart x v) =
      HD.upper _ isUpper_leftPart x (UD v) := fun x v => by
    rw [← H.upper_incl isUpper_leftPart isUpper_standard (le_refl (-1 : ℝ))
        (show (1 / 3 : ℝ) ≤ 1 by norm_num),
      ← HD.upper_incl isUpper_leftPart isUpper_standard (le_refl (-1 : ℝ))
        (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
    exact hUDu _ v
  have X₁ : ∀ x, πX (a.left standard (ρ.left standard.leftPart x)) = ℓ (D.map l x) := fun x =>
    hfst _ (hX₁ _ _ (hUl x))
  have X₂ : ∀ m, πX (a.left standard (ρ.right standard.leftPart m)) = ℓ (D.black q m) := fun m =>
    hfst _ (hX₁ _ _ (hUq m))
  have X₃ : ∀ z, πX (a.right standard z) = r z := fun z => hsnd _ (hX₂ _ _ (hUE' z))
  have Y₁ : ∀ x, πY (b.left standard x) = ℓ x := fun x => hfst _ (hY₁ _ _ (hUD' x))
  have Y₂ : ∀ m, πY (b.right standard (ψ.left standard.rightPart m)) = r (E.white q' m) := fun m =>
    hsnd _ (hY₂ _ _ (hVq m))
  have Y₃ : ∀ z, πY (b.right standard (ψ.right standard.rightPart z)) = r (E.map p z) := fun z =>
    hsnd _ (hY₂ _ _ (hVp z))
  have hcomm : ∀ x z, Commute (ℓ x) (r z) := fun x z =>
    G.commute_actsOn (Sector.upper_comp_mem_boundedVectors G x) (actsOnFirst_leftOp G x)
      (actsOnSecond_rightOp G z)
  obtain ⟨T, hT, hTc, hup⟩ := exists_bracketUnitary hB hD hE hα hΦ hΨ (isNormalMap_leftOp G)
    (isNormalMap_rightOp G) hcomm hπX hπY l hl q hq q' hq' p hp X₁ X₂ X₃ Y₁ Y₂ Y₃
  -- lower halves
  let σX : (F.alg standard.reverse).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    eX.conjStarAlgEquiv.toStarAlgHom.comp (X.lower _ isLower_standard_reverse)
  let σY : (F.alg standard.reverse).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    eY.conjStarAlgEquiv.toStarAlgHom.comp (Y.lower _ isLower_standard_reverse)
  have hσX : IsNormalMap fun z => σX z :=
    isNormalMap_conj (X.lower_normal _ isLower_standard_reverse) eX
  have hσY : IsNormalMap fun z => σY z :=
    isNormalMap_conj (Y.lower_normal _ isLower_standard_reverse) eY
  have hUD'' : ∀ x v, UD (H.lower _ isLower_leftPart x v) =
      HD.lower _ isLower_leftPart x (UD v) := fun x v => by
    rw [← H.lower_incl isLower_leftPart isLower_standard_reverse (le_refl (-1 : ℝ))
        (show (1 / 3 : ℝ) ≤ 1 by norm_num),
      ← HD.lower_incl isLower_leftPart isLower_standard_reverse (le_refl (-1 : ℝ))
        (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
    exact hUDl _ v
  have hUE'' : ∀ y v, UE (K.lower _ isLower_rightPart y v) =
      HE.lower _ isLower_rightPart y (UE v) := fun y v => by
    rw [← K.lower_incl isLower_rightPart isLower_standard_reverse
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)),
      ← HE.lower_incl isLower_rightPart isLower_standard_reverse
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))]
    exact hUEl _ v
  have hlow : ∀ z, T ∘L σX z = σY z ∘L T := by
    refine Sector.comp_eq_of_generated
      (f₁ := φ.left standard.reverse)
      (f₂ := φ.right standard.reverse) hσX hσY
      (fun x => map_star (φ.left standard.reverse).toStarAlgHom x)
      (fun x => map_star (φ.right standard.reverse).toStarAlgHom x) (φ.generate standard.reverse) T
      (fun x => ?_) (fun y => ?_)
    · have e : σX (φ.left standard.reverse x) = σY (φ.left standard.reverse x) :=
        G.actsOnFirst_unique (comp_mem_boundedVectors G (lower_leftPart_comp_right H x))
          (hX₃ x _ (hUlow x)) (hY₃ x _ (hUD'' x))
      show T * σX (φ.left standard.reverse x) = σY (φ.left standard.reverse x) * T
      refine Eq.trans ?_ (congrArg (· * T) e)
      refine (hTc _ (fun d => ?_) fun z => ?_).eq.symm
      · rw [e, ← Y₁ d]
        exact Commute.map (Y.upper_lower_comm isUpper_standard isLower_standard_reverse
          (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
          _ _).symm eY.conjStarAlgEquiv.toStarAlgHom
      · rw [← X₃ z]
        exact Commute.map (X.upper_lower_comm isUpper_standard isLower_standard_reverse
          (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
          _ _).symm eX.conjStarAlgEquiv.toStarAlgHom
    · have e : σX (φ.right standard.reverse y) = σY (φ.right standard.reverse y) :=
        G.actsOnSecond_unique (hX₄ y _ (hUE'' y)) (hY₄ y _ (hVlow y))
      show T * σX (φ.right standard.reverse y) = σY (φ.right standard.reverse y) * T
      refine Eq.trans ?_ (congrArg (· * T) e)
      refine (hTc _ (fun d => ?_) fun z => ?_).eq.symm
      · rw [e, ← Y₁ d]
        exact Commute.map (Y.upper_lower_comm isUpper_standard isLower_standard_reverse
          (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
          _ _).symm eY.conjStarAlgEquiv.toStarAlgHom
      · rw [← X₃ z]
        exact Commute.map (X.upper_lower_comm isUpper_standard isLower_standard_reverse
          (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
          _ _).symm eX.conjStarAlgEquiv.toStarAlgHom
  let W : X.space ≃ₗᵢ[ℂ] Y.space :=
    (eX.trans (Unitary.linearIsometryEquiv ⟨T, hT⟩)).trans eY.symm
  have key : ∀ (A₁ : X.space →L[ℂ] X.space) (A₂ : Y.space →L[ℂ] Y.space),
      T ∘L eX.conjStarAlgEquiv A₁ = eY.conjStarAlgEquiv A₂ ∘L T →
        ∀ v, W (A₁ v) = A₂ (W v) := fun A₁ A₂ h v => eY.injective (by
    show eY (eY.symm (T (eX (A₁ v)))) = eY (A₂ (eY.symm (T (eX v))))
    rw [eY.apply_symm_apply]
    refine Eq.trans ?_ (DFunLike.congr_fun h (eX v))
    show T (eX (A₁ v)) = T (eX (A₁ (eX.symm (eX v))))
    rw [eX.symm_apply_apply])
  exact ⟨W, fun x v => key _ _ (hup x) v, fun y v => key _ _ (hlow (F.map standard.flip y)) v⟩

end FieldTheoryResults.ConformalNets
