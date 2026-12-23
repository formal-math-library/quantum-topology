/-
Interchange of horizontal and vertical fusion of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFunctoriality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeDuality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeFused

/-!
# Interchange of horizontal and vertical fusion

Take sectors `H`, `H'` that compose vertically and `K`, `K'` next to them. Seen from the upper
half continued over the gluing interval, `H'` and `K'` are resolved into vacuum sectors of the
middle defects. This resolves both the vertical fusion of the horizontal ones and the horizontal
fusion of the vertical ones into the horizontal fusion of `H` and `K`, and by Haag duality the
entries on both sides are the same lower actions. So the two are unitarily equivalent. The one
input beyond this is that a horizontal fusion of vacuum sectors of the middle defects is a vacuum
sector of their fusion, here a hypothesis.

## Main results

* `FieldTheoryResults.ConformalNets.isUnitarilyEquivalent_interchange`: interchange.
* `FieldTheoryResults.ConformalNets.exists_interchange_hom`: the same by intertwiners of sectors.
* `FieldTheoryResults.ConformalNets.exists_interchange_defectSector`: the same between finite nets.
-/

open VonNeumannAlgebra ConformalNet Set

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

/-- An entry of an operator commutes with what both maps carry over. -/
theorem commute_entry {X Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z] {M : VonNeumannAlgCat.{0}}
    {π : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} {π' : M.Elements →⋆ₐ[ℂ] (Z →L[ℂ] Z)} {T T' : X →L[ℂ] Z}
    (hT : ∀ z, T ∘L π z = π' z ∘L T) (hT' : ∀ z, T' ∘L π z = π' z ∘L T') {c : X →L[ℂ] X}
    (hc : ∀ z, c ∘L π z = π z ∘L c) (z : M.Elements) :
    Commute (T ∘L c ∘L T'.adjoint) (π' z) := by
  have h := congrArg ContinuousLinearMap.adjoint (hT' (star z))
  simp only [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    star_star] at h
  refine ContinuousLinearMap.ext fun v => ?_
  show T (c (T'.adjoint (π' z v))) = π' z (T (c (T'.adjoint v)))
  exact ((congrArg (fun w => T (c w)) (DFunLike.congr_fun h v).symm).trans
    (congrArg T (DFunLike.congr_fun (hc z) _))).trans (DFunLike.congr_fun (hT z) _)

section Ends

variable {A B : Net} {D E F : BicolouredNet A B}

/-- A sector is resolved into a vacuum sector, seen from `[-1, 5/3]` around the upper point. -/
theorem exists_resolution_blackEnd (K : Sector E F) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    (hB : B.IsConformal) (hE : E.IsDefect) (hI : (toBlackEnd standard).IsUpper) :
    ∃ (ι : Type) (T : ι → (K.space →L[ℂ] H₀.space)), IsResolution T ∧
      ∀ i z, T i ∘L K.upper _ hI z = H₀.upper _ hI z ∘L T i :=
  exists_resolution (K.upper _ hI) (K.upper_normal _ hI) (H₀.upper _ hI) (H₀.upper_normal _ hI)
    (injective_upper_of_lo hH₀ hB hE hI le_rfl)

/-- A sector is resolved into a vacuum sector, seen from `[-5/3, 1]` around the upper point. -/
theorem exists_resolution_whiteEnd (K : Sector E F) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    (hA : A.IsConformal) (hE : E.IsDefect) (hI : (toWhiteEnd standard).IsUpper) :
    ∃ (ι : Type) (T : ι → (K.space →L[ℂ] H₀.space)), IsResolution T ∧
      ∀ i z, T i ∘L K.upper _ hI z = H₀.upper _ hI z ∘L T i :=
  exists_resolution (K.upper _ hI) (K.upper_normal _ hI) (H₀.upper _ hI) (H₀.upper_normal _ hI)
    (injective_upper_of_hi hH₀ hA hE hI le_rfl)

/-- A map that commutes with `[-1, 5/3]` commutes with every interval inside it. -/
theorem comp_upper_incl {K : Sector E F} {K' : Sector E D} {I : BiInterval} (hI : I.IsUpper)
    {T : K.space →L[ℂ] K'.space} (hT : ∀ z, T ∘L K.upper _ hI z = K'.upper _ hI z ∘L T)
    {J : BiInterval} (hJ : J.IsUpper) (h₁ : I.lo ≤ J.lo) (h₂ : J.hi ≤ I.hi)
    (x : (E.alg J).Elements) : T ∘L K.upper J hJ x = K'.upper J hJ x ∘L T := by
  rw [← K.upper_incl hJ hI h₁ h₂, ← K'.upper_incl hJ hI h₁ h₂]
  exact hT _

/-- A map that commutes with `[-1, 5/3]` commutes with the black intervals inside it. -/
theorem comp_black_of_upper {K : Sector E F} {K' : Sector E D} {I : BiInterval} (hI : I.IsUpper)
    {T : K.space →L[ℂ] K'.space} (hT : ∀ z, T ∘L K.upper _ hI z = K'.upper _ hI z ∘L T)
    {J : Interval} (hJ : J.IsBlack) (h : J.hi ≤ I.hi) (x : (B.alg J).Elements) :
    T ∘L K.black J hJ x = K'.black J hJ x ∘L T := by
  rw [← K.upper_black hJ hI h, ← K'.upper_black hJ hI h]
  exact hT _

/-- A map that commutes with `[-5/3, 1]` commutes with the white intervals inside it. -/
theorem comp_white_of_upper {K : Sector E F} {K' : Sector E D} {I : BiInterval} (hI : I.IsUpper)
    {T : K.space →L[ℂ] K'.space} (hT : ∀ z, T ∘L K.upper _ hI z = K'.upper _ hI z ∘L T)
    {J : Interval} (hJ : J.IsWhite) (h : I.lo ≤ J.lo) (x : (A.alg J).Elements) :
    T ∘L K.white J hJ x = K'.white J hJ x ∘L T := by
  rw [← K.upper_white hJ hI h, ← K'.upper_white hJ hI h]
  exact hT _

/-- The commutation of a resolution of a vertical fusion with the gluing interval in the black
half: the pieces above and below `1` act through the two halves. -/
theorem comp_black_gluing (hB : B.IsConformal) {H : Sector D E} {V : Sector D F}
    {W : V.space →L[ℂ] H.space}
    (hu : ∀ x, W ∘L V.upper _ isUpper_standard x = H.upper _ isUpper_standard x ∘L W)
    (hl : ∀ (J : Interval) (hJ : J.IsBlack), 1 ≤ J.lo → J.hi ≤ 5 / 3 → ∀ x,
      W ∘L V.black J hJ x = H.black J hJ x ∘L W) (z : (B.alg gluingBlack).Elements) :
    W ∘L V.black _ isBlack_gluingBlack z = H.black _ isBlack_gluingBlack z ∘L W := by
  let P : Interval := ⟨1 / 3, 1, by norm_num⟩
  let Q : Interval := ⟨1, 5 / 3, by norm_num⟩
  have hP : P.IsBlack := ⟨by norm_num [P], by norm_num [P]⟩
  have hQ : Q.IsBlack := ⟨by norm_num [Q], by norm_num [Q]⟩
  have hP₁ : gluingBlack.lo ≤ P.lo := le_refl _
  have hP₂ : P.hi ≤ gluingBlack.hi := by norm_num [P, gluingBlack]
  have hQ₁ : gluingBlack.lo ≤ Q.lo := by norm_num [Q, gluingBlack]
  have hQ₂ : Q.hi ≤ gluingBlack.hi := le_refl _
  refine Sector.comp_eq_of_generated (M := B.alg gluingBlack) (V.black_normal _ _)
    (H.black_normal _ _) (B.map_star _) (B.map_star _)
    (hB.strongAdditivity (Interval.Emb.incl (I := P) (J := gluingBlack) hP₁ hP₂)
      (Interval.Emb.incl (I := Q) (J := gluingBlack) hQ₁ hQ₂) ?_) W (fun x => ?_) (fun x => ?_) z
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Icc_union_Icc_eq_Icc P.lt.le Q.lt.le
  · rw [V.black_incl hP isBlack_gluingBlack hP₁ hP₂, H.black_incl hP isBlack_gluingBlack hP₁ hP₂]
    exact comp_black_of_upper isUpper_standard hu hP le_rfl x
  · rw [V.black_incl hQ isBlack_gluingBlack hQ₁ hQ₂, H.black_incl hQ isBlack_gluingBlack hQ₁ hQ₂]
    exact hl Q hQ le_rfl le_rfl x

/-- The commutation with the gluing interval in the white half. -/
theorem comp_white_gluing (hA : A.IsConformal) {H : Sector D E} {V : Sector D F}
    {W : V.space →L[ℂ] H.space}
    (hu : ∀ x, W ∘L V.upper _ isUpper_standard x = H.upper _ isUpper_standard x ∘L W)
    (hl : ∀ (J : Interval) (hJ : J.IsWhite), -(5 / 3) ≤ J.lo → J.hi ≤ -1 → ∀ x,
      W ∘L V.white J hJ x = H.white J hJ x ∘L W) (z : (A.alg gluingWhite).Elements) :
    W ∘L V.white _ isWhite_gluingWhite z = H.white _ isWhite_gluingWhite z ∘L W := by
  let P : Interval := ⟨-5 / 3, -1, by norm_num⟩
  let Q : Interval := ⟨-1, -1 / 3, by norm_num⟩
  have hP : P.IsWhite := ⟨by norm_num [P], by norm_num [P]⟩
  have hQ : Q.IsWhite := ⟨by norm_num [Q], by norm_num [Q]⟩
  have hP₁ : gluingWhite.lo ≤ P.lo := le_refl _
  have hP₂ : P.hi ≤ gluingWhite.hi := by norm_num [P, gluingWhite]
  have hQ₁ : gluingWhite.lo ≤ Q.lo := by norm_num [Q, gluingWhite]
  have hQ₂ : Q.hi ≤ gluingWhite.hi := le_refl _
  refine Sector.comp_eq_of_generated (M := A.alg gluingWhite) (V.white_normal _ _)
    (H.white_normal _ _) (A.map_star _) (A.map_star _)
    (hA.strongAdditivity (Interval.Emb.incl (I := P) (J := gluingWhite) hP₁ hP₂)
      (Interval.Emb.incl (I := Q) (J := gluingWhite) hQ₁ hQ₂) ?_) W (fun x => ?_) (fun x => ?_) z
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Icc_union_Icc_eq_Icc P.lt.le Q.lt.le
  · rw [V.white_incl hP isWhite_gluingWhite hP₁ hP₂, H.white_incl hP isWhite_gluingWhite hP₁ hP₂]
    exact hl P hP (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) le_rfl x
  · rw [V.white_incl hQ isWhite_gluingWhite hQ₁ hQ₂, H.white_incl hQ isWhite_gluingWhite hQ₁ hQ₂]
    exact comp_white_of_upper isUpper_standard hu hQ le_rfl x

variable {H : Sector D E} {H' : Sector E F} {V : Sector D F}

/-- **A vertical fusion resolved by a resolution seen from `[-1, 5/3]`.** It commutes with the
gluing interval and has the same entries of the lower left part. -/
theorem exists_resolution_vertical_blackEnd (hB : B.IsConformal)
    (hV : H.IsVerticalFusion H' V) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    (hI : (toBlackEnd standard).IsUpper) {ι : Type} {T : ι → (H'.space →L[ℂ] H₀.space)}
    (hT : IsResolution T) (hTu : ∀ i z, T i ∘L H'.upper _ hI z = H₀.upper _ hI z ∘L T i) :
    ∃ W : ι → (V.space →L[ℂ] H.space), IsResolution W ∧ (∀ i, CommutesFirst V H (W i)) ∧
      (∀ i x, W i ∘L V.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x ∘L W i) ∧
      ∀ i j x, (T i ∘L (T j).adjoint = H₀.lower _ isLower_leftPart x →
          W i ∘L (W j).adjoint = H.lower _ isLower_leftPart x) ∧
        ∀ a, T i ∘L H'.lower _ isLower_leftPart a ∘L (T j).adjoint =
            H₀.lower _ isLower_leftPart x →
          W i ∘L V.lower _ isLower_leftPart a ∘L (W j).adjoint =
            H.lower _ isLower_leftPart x := by
  have h₁ : (toBlackEnd standard).lo ≤ standard.lo := le_refl _
  have h₂ : standard.hi ≤ (toBlackEnd standard).hi := by norm_num [standard, toBlackEnd]
  obtain ⟨W, hW, hWu, hWl, hWg⟩ := exists_resolution_vertical hV hH₀ hT
    fun i x => comp_upper_incl hI (hTu i) isUpper_standard h₁ h₂ x
  have hL₁ : standard.reverse.lo ≤ standard.reverse.leftPart.lo := le_refl _
  have hL₂ : standard.reverse.leftPart.hi ≤ standard.reverse.hi := by
    norm_num [standard, reverse, BiInterval.leftPart]
  have hlo : standard.lo ≤ standard.leftPart.lo := le_refl _
  have hhi : standard.leftPart.hi ≤ standard.hi := by norm_num [standard, BiInterval.leftPart]
  refine ⟨W, hW, fun i y => comp_black_gluing hB (hWu i) (fun J hJ h h' x => ?_)
      (B.map toGluingBlack y),
    fun i x => comp_upper_incl isUpper_standard (hWu i) isUpper_leftPart hlo hhi x,
    fun i j x => ⟨fun h => ?_, fun a h => ?_⟩⟩
  · have hh : 2 - J.lo ≤ standard.reverse.hi := by
      show 2 - J.lo ≤ (1 : ℝ)
      linarith
    rw [← V.lower_black hJ isLower_standard_reverse hh,
      ← H.lower_black hJ isLower_standard_reverse hh]
    refine hWl i _ _ ?_
    rw [H'.lower_black hJ isLower_standard_reverse hh,
      H₀.lower_black hJ isLower_standard_reverse hh]
    exact comp_black_of_upper hI (hTu i) hJ h' x
  · have e := hWg i j 1 (E.map (Emb.incl hL₁ hL₂) x) <| by
      rw [map_one, H₀.lower_incl isLower_leftPart isLower_standard_reverse hL₁ hL₂, one_comp_eq]
      exact h
    rwa [map_one, H.lower_incl isLower_leftPart isLower_standard_reverse hL₁ hL₂,
      one_comp_eq] at e
  · have e := hWg i j (F.map (Emb.incl hL₁ hL₂) a) (E.map (Emb.incl hL₁ hL₂) x) <| by
      rw [H₀.lower_incl isLower_leftPart isLower_standard_reverse hL₁ hL₂,
        H'.lower_incl isLower_leftPart isLower_standard_reverse hL₁ hL₂]
      exact h
    rwa [H.lower_incl isLower_leftPart isLower_standard_reverse hL₁ hL₂,
      V.lower_incl isLower_leftPart isLower_standard_reverse hL₁ hL₂] at e

/-- **A vertical fusion resolved by a resolution seen from `[-5/3, 1]`.** It commutes with the
gluing interval and has the same entries of the lower right part. -/
theorem exists_resolution_vertical_whiteEnd (hA : A.IsConformal)
    (hV : H.IsVerticalFusion H' V) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    (hI : (toWhiteEnd standard).IsUpper) {ι : Type} {T : ι → (H'.space →L[ℂ] H₀.space)}
    (hT : IsResolution T) (hTu : ∀ i z, T i ∘L H'.upper _ hI z = H₀.upper _ hI z ∘L T i) :
    ∃ W : ι → (V.space →L[ℂ] H.space), IsResolution W ∧ (∀ i, CommutesSecond V H (W i)) ∧
      (∀ i x, W i ∘L V.upper _ isUpper_rightPart x = H.upper _ isUpper_rightPart x ∘L W i) ∧
      ∀ i j x, (T i ∘L (T j).adjoint = H₀.lower _ isLower_rightPart x →
          W i ∘L (W j).adjoint = H.lower _ isLower_rightPart x) ∧
        ∀ a, T i ∘L H'.lower _ isLower_rightPart a ∘L (T j).adjoint =
            H₀.lower _ isLower_rightPart x →
          W i ∘L V.lower _ isLower_rightPart a ∘L (W j).adjoint =
            H.lower _ isLower_rightPart x := by
  have h₁ : (toWhiteEnd standard).lo ≤ standard.lo := by norm_num [standard, toWhiteEnd]
  have h₂ : standard.hi ≤ (toWhiteEnd standard).hi := le_refl _
  obtain ⟨W, hW, hWu, hWl, hWg⟩ := exists_resolution_vertical hV hH₀ hT
    fun i x => comp_upper_incl hI (hTu i) isUpper_standard h₁ h₂ x
  have hL₁ : standard.reverse.lo ≤ standard.reverse.rightPart.lo := by
    norm_num [standard, reverse, BiInterval.rightPart]
  have hL₂ : standard.reverse.rightPart.hi ≤ standard.reverse.hi := le_refl _
  have hlo : standard.lo ≤ standard.rightPart.lo := by norm_num [standard, BiInterval.rightPart]
  have hhi : standard.rightPart.hi ≤ standard.hi := le_refl _
  refine ⟨W, hW, fun i n => comp_white_gluing hA (hWu i) (fun J hJ h h' x => ?_)
      (A.map toGluingWhite n),
    fun i x => comp_upper_incl isUpper_standard (hWu i) isUpper_rightPart hlo hhi x,
    fun i j x => ⟨fun h => ?_, fun a h => ?_⟩⟩
  · have hh : standard.reverse.lo ≤ -2 - J.hi := by
      show (-1 : ℝ) ≤ -2 - J.hi
      linarith
    rw [← V.lower_white hJ isLower_standard_reverse hh,
      ← H.lower_white hJ isLower_standard_reverse hh]
    refine hWl i _ _ ?_
    rw [H'.lower_white hJ isLower_standard_reverse hh,
      H₀.lower_white hJ isLower_standard_reverse hh]
    exact comp_white_of_upper hI (hTu i) hJ h x
  · have e := hWg i j 1 (E.map (Emb.incl hL₁ hL₂) x) <| by
      rw [map_one, H₀.lower_incl isLower_rightPart isLower_standard_reverse hL₁ hL₂, one_comp_eq]
      exact h
    rwa [map_one, H.lower_incl isLower_rightPart isLower_standard_reverse hL₁ hL₂,
      one_comp_eq] at e
  · have e := hWg i j (F.map (Emb.incl hL₁ hL₂) a) (E.map (Emb.incl hL₁ hL₂) x) <| by
      rw [H₀.lower_incl isLower_rightPart isLower_standard_reverse hL₁ hL₂,
        H'.lower_incl isLower_rightPart isLower_standard_reverse hL₁ hL₂]
      exact h
    rwa [H.lower_incl isLower_rightPart isLower_standard_reverse hL₁ hL₂,
      V.lower_incl isLower_rightPart isLower_standard_reverse hL₁ hL₂] at e

end Ends

variable {A B C : Net} {D₁ E₁ G₁ : BicolouredNet A B} {D₂ E₂ G₂ : BicolouredNet B C}
  {F₁ F F₂ : BicolouredNet A C} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F} {χ : BicolouredNet.Fusion G₁ G₂ F₂}
  {H : Sector D₁ E₁} {H' : Sector E₁ G₁} {K : Sector D₂ E₂} {K' : Sector E₂ G₂}
  {L : Sector F₁ F} {L' : Sector F F₂} {X : Sector F₁ F₂} {V : Sector D₁ G₁}
  {W : Sector D₂ G₂} {Y : Sector F₁ F₂}

/-- **Interchange of horizontal and vertical fusion.** The horizontal fusion of two vertical
fusions is the vertical fusion of the two horizontal ones, when a horizontal fusion of vacuum
sectors of the middle defects is a vacuum sector of their fusion. -/
theorem isUnitarilyEquivalent_interchange (hA : A.IsConformal) (hB : B.IsConformal)
    (hC : C.IsConformal) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) (hF : F.IsDefect)
    (hsep₁ : TopologicalSpace.SeparableSpace (E₁.alg standard).space)
    (hsep₂ : TopologicalSpace.SeparableSpace (E₂.alg standard).space)
    (hvac : ∀ (H₀ : Sector E₁ E₁) (K₀ : Sector E₂ E₂) (L₀ : Sector F F), H₀.IsVacuum →
      K₀.IsVacuum → Sector.IsHorizontalFusion ψ ψ H₀ K₀ L₀ → L₀.IsVacuum)
    (hL : Sector.IsHorizontalFusion φ ψ H K L) (hL' : Sector.IsHorizontalFusion ψ χ H' K' L')
    (hX : L.IsVerticalFusion L' X) (hV : H.IsVerticalFusion H' V)
    (hW : K.IsVerticalFusion K' W) (hY : Sector.IsHorizontalFusion φ χ V W Y) :
    Y.toBimodule.IsUnitarilyEquivalent X.toBimodule := by
  have hIb : (toBlackEnd standard).IsUpper :=
    ⟨rfl, show (-2 : ℝ) < -1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  have hIw : (toWhiteEnd standard).IsUpper :=
    ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (1 : ℝ) < 2 by norm_num⟩
  -- the vacuum sectors
  obtain ⟨S₁⟩ := nonempty_standardForm (E₁.alg standard).alg
  obtain ⟨S₂⟩ := nonempty_standardForm (E₂.alg standard).alg
  obtain ⟨H₀, u₁, hu₁⟩ := exists_vacuumSector hA hB hE₁ S₁
  obtain ⟨K₀, u₂, hu₂⟩ := exists_vacuumSector hB hC hE₂ S₂
  obtain ⟨U₁, hU₁⟩ := exists_unitary_of_iso u₁ hu₁
  obtain ⟨U₂, hU₂⟩ := exists_unitary_of_iso u₂ hu₂
  have hH₀ : H₀.IsVacuum := ⟨S₁, U₁,
    fun x v => by rw [hU₁, hU₁]; exact DFunLike.congr_fun (u₁.hom.comp_left x) v,
    fun y v => by rw [hU₁, hU₁]; exact DFunLike.congr_fun (u₁.hom.comp_right y) v⟩
  have hK₀ : K₀.IsVacuum := ⟨S₂, U₂,
    fun x v => by rw [hU₂, hU₂]; exact DFunLike.congr_fun (u₂.hom.comp_left x) v,
    fun y v => by rw [hU₂, hU₂]; exact DFunLike.congr_fun (u₂.hom.comp_right y) v⟩
  obtain ⟨L₀, hL₀⟩ :=
    exists_horizontalFusion hA hB hC ψ ψ hE₁ hE₂ hE₁ hE₂ hF hF H₀ K₀
  have hL₀v := hvac H₀ K₀ L₀ hH₀ hK₀ hL₀
  have := hB.separable gluingInterval
  obtain ⟨S⟩ := nonempty_standardForm (B.alg gluingInterval).alg
  -- the resolutions of the second sectors
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_blackEnd H' hH₀ hB hE₁ hIb
  obtain ⟨ι', T', hT', hTu'⟩ := exists_resolution_whiteEnd K' hK₀ hB hE₂ hIw
  have ha : ∀ i, CommutesFirst H' H₀ (T i) := fun i y =>
    comp_black_of_upper hIb (hTu i) isBlack_gluingBlack le_rfl (B.map toGluingBlack y)
  have hb : ∀ j, CommutesSecond K' K₀ (T' j) := fun j n =>
    comp_white_of_upper hIw (hTu' j) isWhite_gluingWhite
      (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) (B.map toGluingWhite n)
  obtain ⟨M, hM, hMu, hMg⟩ := exists_resolution_horizontal S hL₀ hL' hT hT' ha hb
    (fun i x => comp_upper_incl hIb (hTu i) isUpper_leftPart (le_refl _)
      (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num) x)
    (fun j y => comp_upper_incl hIw (hTu' j) isUpper_rightPart
      (show (-(5 / 3) : ℝ) ≤ -(1 / 3) by norm_num) (le_refl _) y)
  -- both fusions resolved into `L`
  obtain ⟨WX, hWX, hWXu, -, hWXg⟩ := exists_resolution_vertical hX hL₀v hM hMu
  obtain ⟨Wh, hWh, hWhc, hWhu, hWhg⟩ := exists_resolution_vertical_blackEnd hB hV hH₀ hIb hT hTu
  obtain ⟨Wk, hWk, hWkc, hWku, hWkg⟩ :=
    exists_resolution_vertical_whiteEnd hB hW hK₀ hIw hT' hTu'
  obtain ⟨WY, hWY, hWYu, hWYg⟩ :=
    exists_resolution_horizontal S hL hY hWh hWk hWhc hWkc hWhu hWku
  -- Haag duality gives the entries
  have entry₁ : ∀ i j, ∃ x, T i ∘L (T j).adjoint = H₀.lower _ isLower_leftPart x := fun i j => by
    obtain ⟨x, hx⟩ := exists_lower_of_commute_blackEnd hH₀ hB hE₁ hIb _
      (commute_entry (hTu i) (hTu j) (c := 1) fun z => (one_comp_eq _).trans (comp_one_eq _).symm)
    exact ⟨x, (congrArg (T i ∘L ·) (one_comp_eq _)).symm.trans hx⟩
  have entry₁' : ∀ i j a, ∃ x, T i ∘L H'.lower _ isLower_leftPart a ∘L (T j).adjoint =
      H₀.lower _ isLower_leftPart x := fun i j a =>
    exists_lower_of_commute_blackEnd hH₀ hB hE₁ hIb _ (commute_entry (hTu i) (hTu j) fun z =>
      (H'.upper_lower_comm hIb isLower_leftPart (show (5 / 3 + 1 / 3 : ℝ) ≤ 2 by norm_num)
        (show (-2 : ℝ) ≤ -1 + -1 by norm_num) z a).symm)
  have entry₂ : ∀ i j, ∃ y, T' i ∘L (T' j).adjoint = K₀.lower _ isLower_rightPart y :=
    fun i j => by
    obtain ⟨x, hx⟩ := exists_lower_of_commute_whiteEnd hK₀ hB hE₂ hIw _
      (commute_entry (hTu' i) (hTu' j) (c := 1) fun z =>
        (one_comp_eq _).trans (comp_one_eq _).symm)
    exact ⟨x, (congrArg (T' i ∘L ·) (one_comp_eq _)).symm.trans hx⟩
  have entry₂' : ∀ i j b, ∃ y, T' i ∘L K'.lower _ isLower_rightPart b ∘L (T' j).adjoint =
      K₀.lower _ isLower_rightPart y := fun i j b =>
    exists_lower_of_commute_whiteEnd hK₀ hB hE₂ hIw _ (commute_entry (hTu' i) (hTu' j) fun z =>
      (K'.upper_lower_comm hIw isLower_rightPart (show (1 + 1 : ℝ) ≤ 2 by norm_num)
        (show (-2 : ℝ) ≤ -(5 / 3) + -(1 / 3) by norm_num) z b).symm)
  -- the Gram operators agree
  have hgram : ∀ p q, WX p ∘L (WX q).adjoint = WY p ∘L (WY q).adjoint := fun p q => by
    obtain ⟨x, hx⟩ := entry₁ p.1 q.1
    obtain ⟨y, hy⟩ := entry₂ p.2 q.2
    have e := hWXg p q 1 _ <| by
      rw [map_one, one_comp_eq]
      exact (hMg p q x y).1 hx hy
    rw [map_one, one_comp_eq] at e
    exact e.trans ((hWYg p q x y).1 ((hWhg _ _ x).1 hx) ((hWkg _ _ y).1 hy)).symm
  obtain ⟨U, hU⟩ := exists_unitary_of_gram hWX hWY hgram
  let U' : Y.toBimodule.space ≃ₗᵢ[ℂ] X.toBimodule.space := U
  refine ⟨U', fun x v => ?_, fun y v => ?_⟩
  · refine hWX.ext fun p => ?_
    show WX p (U (Y.upper _ isUpper_standard x v)) = WX p (X.upper _ isUpper_standard x (U v))
    rw [hU]
    refine (DFunLike.congr_fun (hWYu p x) v).trans ?_
    refine (congrArg (L.upper _ isUpper_standard x) (hU p v).symm).trans ?_
    exact (DFunLike.congr_fun (hWXu p x) (U v)).symm
  · -- the generators of the lower half
    let u : Y.space →L[ℂ] X.space := (U.toContinuousLinearEquiv : Y.space →L[ℂ] X.space)
    have hleft : ∀ a, u ∘L Y.lower _ isLower_standard_reverse (χ.left _ a) =
        X.lower _ isLower_standard_reverse (χ.left _ a) ∘L u := fun a =>
      ContinuousLinearMap.ext <| hWX.intertwine hWY U hU hgram fun p q => by
        obtain ⟨x, hx⟩ := entry₁' p.1 q.1 a
        obtain ⟨y, hy⟩ := entry₂ p.2 q.2
        exact (hWXg p q _ _ ((hMg p q x y).2.1 a hx hy)).trans
          ((hWYg p q x y).2.1 a ((hWhg _ _ x).2 a hx) ((hWkg _ _ y).1 hy)).symm
    have hright : ∀ b, u ∘L Y.lower _ isLower_standard_reverse (χ.right _ b) =
        X.lower _ isLower_standard_reverse (χ.right _ b) ∘L u := fun b =>
      ContinuousLinearMap.ext <| hWX.intertwine hWY U hU hgram fun p q => by
        obtain ⟨x, hx⟩ := entry₁ p.1 q.1
        obtain ⟨y, hy⟩ := entry₂' p.2 q.2 b
        exact (hWXg p q _ _ ((hMg p q x y).2.2 b hx hy)).trans
          ((hWYg p q x y).2.2 b ((hWhg _ _ x).1 hx) ((hWkg _ _ y).2 b hy)).symm
    exact DFunLike.congr_fun (Sector.comp_eq_of_generated (M := F₂.alg standard.reverse)
      (f₁ := χ.left standard.reverse)
      (f₂ := χ.right standard.reverse)
      (Y.lower_normal _ isLower_standard_reverse) (X.lower_normal _ isLower_standard_reverse)
      (fun z => map_star (χ.left standard.reverse).toStarAlgHom z)
      (fun z => map_star (χ.right standard.reverse).toStarAlgHom z)
      (χ.generate standard.reverse) u hleft hright (F₂.map standard.flip y)) v

/-- **Interchange by intertwiners of sectors.** -/
theorem exists_interchange_hom (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) (hF₁ : F₁.IsDefect) (hF : F.IsDefect)
    (hF₂ : F₂.IsDefect)
    (hsep₁ : TopologicalSpace.SeparableSpace (E₁.alg standard).space)
    (hsep₂ : TopologicalSpace.SeparableSpace (E₂.alg standard).space)
    (hvac : ∀ (H₀ : Sector E₁ E₁) (K₀ : Sector E₂ E₂) (L₀ : Sector F F), H₀.IsVacuum →
      K₀.IsVacuum → Sector.IsHorizontalFusion ψ ψ H₀ K₀ L₀ → L₀.IsVacuum)
    (hL : Sector.IsHorizontalFusion φ ψ H K L) (hL' : Sector.IsHorizontalFusion ψ χ H' K' L')
    (hX : L.IsVerticalFusion L' X) (hV : H.IsVerticalFusion H' V)
    (hW : K.IsVerticalFusion K' W) (hY : Sector.IsHorizontalFusion φ χ V W Y) :
    ∃ (f : Sector.Hom Y X) (g : Sector.Hom X Y), (∀ v, g.toCLM (f.toCLM v) = v) ∧
      (∀ v, f.toCLM (g.toCLM v) = v) ∧ ∀ v, ‖f.toCLM v‖ = ‖v‖ := by
  obtain ⟨i, hi⟩ := exists_isometric_iso
    (isUnitarilyEquivalent_interchange hA hB hC hE₁ hE₂ hF hsep₁ hsep₂ hvac hL hL' hX hV hW hY)
  obtain ⟨f, g, hf, hg⟩ := exists_sector_iso hA hC hF₁ hF₂ i
  have hf' : f.toCLM = i.hom.toCLM := congrArg Bimodule.Hom.toCLM hf
  have hg' : g.toCLM = i.inv.toCLM := congrArg Bimodule.Hom.toCLM hg
  exact ⟨f, g, fun v => by
      rw [hf', hg']
      exact DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM i.hom_inv_id) v,
    fun v => by
      rw [hf', hg']
      exact DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM i.inv_hom_id) v,
    fun v => by rw [hf']; exact hi v⟩

/-- **Interchange for sectors between defects of finite nets.** -/
theorem exists_interchange_defectSector {a b c : FiniteNet} {D₁ E₁ G₁ : Defect a b}
    {D₂ E₂ G₂ : Defect b c} {F₁ F F₂ : Defect a c}
    {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F.net}
    {χ : BicolouredNet.Fusion G₁.net G₂.net F₂.net} {H : DefectSector D₁ E₁}
    {H' : DefectSector E₁ G₁} {K : DefectSector D₂ E₂} {K' : DefectSector E₂ G₂}
    {L : DefectSector F₁ F} {L' : DefectSector F F₂} {X : DefectSector F₁ F₂}
    {V : DefectSector D₁ G₁} {W : DefectSector D₂ G₂} {Y : DefectSector F₁ F₂}
    (hvac : ∀ (H₀ : Sector E₁.net E₁.net) (K₀ : Sector E₂.net E₂.net) (L₀ : Sector F.net F.net),
      H₀.IsVacuum → K₀.IsVacuum → Sector.IsHorizontalFusion ψ ψ H₀ K₀ L₀ → L₀.IsVacuum)
    (hL : Sector.IsHorizontalFusion φ ψ H.sector K.sector L.sector)
    (hL' : Sector.IsHorizontalFusion ψ χ H'.sector K'.sector L'.sector)
    (hX : L.sector.IsVerticalFusion L'.sector X.sector)
    (hV : H.sector.IsVerticalFusion H'.sector V.sector)
    (hW : K.sector.IsVerticalFusion K'.sector W.sector)
    (hY : Sector.IsHorizontalFusion φ χ V.sector W.sector Y.sector) :
    ∃ (f : Sector.Hom Y.sector X.sector) (g : Sector.Hom X.sector Y.sector),
      (∀ v, g.toCLM (f.toCLM v) = v) ∧ (∀ v, f.toCLM (g.toCLM v) = v) ∧
        ∀ v, ‖f.toCLM v‖ = ‖v‖ :=
  exists_interchange_hom a.isConformal b.isConformal c.isConformal E₁.isDefect E₂.isDefect
    F₁.isDefect F.isDefect F₂.isDefect (E₁.separable standard) (E₂.separable standard) hvac
    hL hL' hX hV hW hY

end FieldTheoryResults.ConformalNets
