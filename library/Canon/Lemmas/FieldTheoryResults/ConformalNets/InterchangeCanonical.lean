/-
The canonical interchange of horizontal and vertical fusion.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusedFaithful
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Pair
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Slice

/-!
# The canonical interchange

Given an identification of a horizontal fusion of vacuum sectors of the middle defects with a
vacuum sector of their fusion, there is exactly one unitary from the horizontal fusion of two
vertical fusions to the vertical fusion of the two horizontal ones that matches the slices: for
maps `a` and `b` of the lower sectors into vacuum sectors, commuting with the upper half continued
over the gluing interval, it carries the fused map of the two slices to the slice by the fused
map. It respects the two halves, and it is natural once the identification is.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsInterchange`: the canonical interchange.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isInterchange`: it exists.
* `FieldTheoryResults.ConformalNets.IsInterchange.unique`: it is the only one.
* `FieldTheoryResults.ConformalNets.IsInterchange.isBimoduleUnitary`: it respects the two halves.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

/-- A map of sectors commutes with the upper half continued up to `5/3`. -/
def IsBlackEndMap {A B : Net} {E G : BicolouredNet A B} (K : Sector E G) (H₀ : Sector E E)
    (T : K.space →L[ℂ] H₀.space) : Prop :=
  ∀ z, T ∘L K.upper _ isUpper_toBlackEnd_standard z =
    H₀.upper _ isUpper_toBlackEnd_standard z ∘L T

/-- A map of sectors commutes with the upper half continued down to `-5/3`. -/
def IsWhiteEndMap {A B : Net} {E G : BicolouredNet A B} (K : Sector E G) (H₀ : Sector E E)
    (T : K.space →L[ℂ] H₀.space) : Prop :=
  ∀ z, T ∘L K.upper _ isUpper_toWhiteEnd_standard z =
    H₀.upper _ isUpper_toWhiteEnd_standard z ∘L T

section Ends

variable {A B : Net} {E G : BicolouredNet A B} {K : Sector E G} {H₀ : Sector E E}
  {T : K.space →L[ℂ] H₀.space}

/-- Such a map commutes with the upper half. -/
theorem IsBlackEndMap.comp_upper (h : IsBlackEndMap K H₀ T) (x : (E.alg standard).Elements) :
    T ∘L K.upper _ isUpper_standard x = H₀.upper _ isUpper_standard x ∘L T :=
  comp_upper_incl isUpper_toBlackEnd_standard h isUpper_standard (le_refl _)
    (by norm_num [standard, toBlackEnd]) x

/-- Such a map commutes with the upper left part. -/
theorem IsBlackEndMap.comp_leftPart (h : IsBlackEndMap K H₀ T)
    (x : (E.alg standard.leftPart).Elements) :
    T ∘L K.upper _ isUpper_leftPart x = H₀.upper _ isUpper_leftPart x ∘L T :=
  comp_upper_incl isUpper_toBlackEnd_standard h isUpper_leftPart (le_refl _)
    (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num) x

/-- Such a map commutes with the upper half. -/
theorem IsWhiteEndMap.comp_upper (h : IsWhiteEndMap K H₀ T) (x : (E.alg standard).Elements) :
    T ∘L K.upper _ isUpper_standard x = H₀.upper _ isUpper_standard x ∘L T :=
  comp_upper_incl isUpper_toWhiteEnd_standard h isUpper_standard
    (by norm_num [standard, toWhiteEnd]) (le_refl _) x

/-- Such a map commutes with the upper right part. -/
theorem IsWhiteEndMap.comp_rightPart (h : IsWhiteEndMap K H₀ T)
    (x : (E.alg standard.rightPart).Elements) :
    T ∘L K.upper _ isUpper_rightPart x = H₀.upper _ isUpper_rightPart x ∘L T :=
  comp_upper_incl isUpper_toWhiteEnd_standard h isUpper_rightPart
    (show (-(5 / 3) : ℝ) ≤ -(1 / 3) by norm_num) (le_refl _) x

end Ends

variable {A B C : Net} {D₁ E₁ G₁ : BicolouredNet A B} {D₂ E₂ G₂ : BicolouredNet B C}
  {F₁ F F₂ : BicolouredNet A C} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F} {χ : BicolouredNet.Fusion G₁ G₂ F₂}
  {S : StandardForm (B.alg gluingInterval).alg} {S₁ : StandardForm (E₁.alg standard).alg}
  {S₂ : StandardForm (E₂.alg standard).alg} {S₀ : StandardForm (F.alg standard).alg}
  {H : Sector D₁ E₁} {H' : Sector E₁ G₁} {K : Sector D₂ E₂} {K' : Sector E₂ G₂}
  {L : Sector F₁ F} {L' : Sector F F₂} {X : Sector F₁ F₂} {V : Sector D₁ G₁}
  {W : Sector D₂ G₂} {Y : Sector F₁ F₂} {H₀ : Sector E₁ E₁} {K₀ : Sector E₂ E₂}
  {L₀ : Sector F F} {cV : VerticalFusion S₁ H H' V} {cW : VerticalFusion S₂ K K' W}
  {cL : HorizontalFusion S φ ψ H K L} {cL' : HorizontalFusion S ψ χ H' K' L'}
  {cX : VerticalFusion S₀ L L' X} {cY : HorizontalFusion S φ χ V W Y}
  {c₀ : HorizontalFusion S ψ ψ H₀ K₀ L₀} {u₁ : S₁.space ≃ₗᵢ[ℂ] H₀.space}
  {u₂ : S₂.space ≃ₗᵢ[ℂ] K₀.space} {u₀ : S₀.space ≃ₗᵢ[ℂ] L₀.space} {U : Y.space ≃ₗᵢ[ℂ] X.space}

/-- The maps that `a` and `b` induce on the two sides of the interchange: `P` on the horizontal
fusion of the vertical ones, `Q` on the vertical fusion of the horizontal ones. -/
structure InterchangeTest (cV : VerticalFusion S₁ H H' V) (cW : VerticalFusion S₂ K K' W)
    (cL : HorizontalFusion S φ ψ H K L) (cL' : HorizontalFusion S ψ χ H' K' L')
    (cX : VerticalFusion S₀ L L' X) (cY : HorizontalFusion S φ χ V W Y)
    (c₀ : HorizontalFusion S ψ ψ H₀ K₀ L₀) (u₁ : S₁.space ≃ₗᵢ[ℂ] H₀.space)
    (u₂ : S₂.space ≃ₗᵢ[ℂ] K₀.space) (u₀ : S₀.space ≃ₗᵢ[ℂ] L₀.space) where
  /-- The map of the lower left sector. -/
  a : H'.space →L[ℂ] H₀.space
  /-- The map of the lower right sector. -/
  b : K'.space →L[ℂ] K₀.space
  /-- The slice by `a`. -/
  Va : V.space →L[ℂ] H.space
  /-- The slice by `b`. -/
  Wb : W.space →L[ℂ] K.space
  /-- The fused map. -/
  M : L'.space →L[ℂ] L₀.space
  /-- The fused map of the slices. -/
  P : Y.space →L[ℂ] L.space
  /-- The slice by the fused map. -/
  Q : X.space →L[ℂ] L.space
  /-- `a` commutes with the upper half continued over the gluing interval. -/
  isBlackEndMap : IsBlackEndMap H' H₀ a
  /-- `b` commutes with the upper half continued over the gluing interval. -/
  isWhiteEndMap : IsWhiteEndMap K' K₀ b
  /-- The slice by `a`. -/
  isSlice_first : IsSlice cV u₁ a Va
  /-- The slice by `b`. -/
  isSlice_second : IsSlice cW u₂ b Wb
  /-- The fused map. -/
  isPairMap : IsPairMap cL' c₀ a b M
  /-- The fused map of the slices. -/
  isPairMap_slices : IsPairMap cY cL Va Wb P
  /-- The slice by the fused map. -/
  isSlice : IsSlice cX u₀ M Q

/-- `U` is the canonical interchange: it matches the maps induced by every two maps into vacuum
sectors. -/
def IsInterchange (cV : VerticalFusion S₁ H H' V) (cW : VerticalFusion S₂ K K' W)
    (cL : HorizontalFusion S φ ψ H K L) (cL' : HorizontalFusion S ψ χ H' K' L')
    (cX : VerticalFusion S₀ L L' X) (cY : HorizontalFusion S φ χ V W Y)
    (c₀ : HorizontalFusion S ψ ψ H₀ K₀ L₀) (u₁ : S₁.space ≃ₗᵢ[ℂ] H₀.space)
    (u₂ : S₂.space ≃ₗᵢ[ℂ] K₀.space) (u₀ : S₀.space ≃ₗᵢ[ℂ] L₀.space)
    (U : Y.space ≃ₗᵢ[ℂ] X.space) : Prop :=
  ∀ (t : InterchangeTest cV cW cL cL' cX cY c₀ u₁ u₂ u₀) v, t.Q (U v) = t.P v

namespace InterchangeTest

variable (t : InterchangeTest cV cW cL cL' cX cY c₀ u₁ u₂ u₀)

/-- The map of the lower left sector commutes with the gluing interval. -/
theorem commutesFirst : CommutesFirst H' H₀ t.a := fun y =>
  comp_black_of_upper isUpper_toBlackEnd_standard t.isBlackEndMap isBlack_gluingBlack
    le_rfl (B.map toGluingBlack y)

/-- The map of the lower right sector commutes with the gluing interval. -/
theorem commutesSecond : CommutesSecond K' K₀ t.b := fun n =>
  comp_white_of_upper isUpper_toWhiteEnd_standard t.isWhiteEndMap isWhite_gluingWhite
    (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) (B.map toGluingWhite n)

/-- The left slice commutes with the gluing interval. -/
theorem commutesFirst_slice (hB : B.IsConformal)
    (hu₁ : IsBimoduleUnitary S₁.toBimodule H₀.toBimodule u₁) : CommutesFirst V H t.Va := fun y =>
  t.isSlice_first.comp_blackEnd hB hu₁ isUpper_toBlackEnd_standard t.isBlackEndMap
    (B.map toGluingBlack y)

/-- The right slice commutes with the gluing interval. -/
theorem commutesSecond_slice (hB : B.IsConformal)
    (hu₂ : IsBimoduleUnitary S₂.toBimodule K₀.toBimodule u₂) : CommutesSecond W K t.Wb := fun n =>
  t.isSlice_second.comp_whiteEnd hB hu₂ isUpper_toWhiteEnd_standard t.isWhiteEndMap
    (B.map toGluingWhite n)

/-- The fused map commutes with the upper half. -/
theorem comp_upper (z : (F.alg standard).Elements) :
    t.M ∘L L'.upper _ isUpper_standard z = L₀.upper _ isUpper_standard z ∘L t.M :=
  t.isPairMap.comp_upper t.commutesFirst t.isBlackEndMap.comp_leftPart
    t.isWhiteEndMap.comp_rightPart z

end InterchangeTest

/-- The lower half of `E₁` seen in the fused one, with its image. -/
theorem lower_leftPart_eq (H : Sector D₁ E₁) (x : (E₁.alg standard.reverse.leftPart).Elements) :
    H.lower _ isLower_leftPart x = H.lower _ isLower_standard_reverse
      (E₁.map (Emb.incl (I := standard.reverse.leftPart) (J := standard.reverse) (le_refl _)
        (by norm_num [standard, BiInterval.reverse, BiInterval.leftPart])) x) :=
  (H.lower_incl _ _ _ _ x).symm

/-- The lower half of `E₂` seen in the fused one, with its image. -/
theorem lower_rightPart_eq (K : Sector D₂ E₂) (y : (E₂.alg standard.reverse.rightPart).Elements) :
    K.lower _ isLower_rightPart y = K.lower _ isLower_standard_reverse
      (E₂.map (Emb.incl (I := standard.reverse.rightPart) (J := standard.reverse)
        (by norm_num [standard, BiInterval.reverse, BiInterval.rightPart]) (le_refl _)) y) :=
  (K.lower_incl _ _ _ _ y).symm

/-- The entries of two tests, with operators of the lower sectors between them. -/
theorem InterchangeTest.entry (hB : B.IsConformal)
    (hu₁ : IsBimoduleUnitary S₁.toBimodule H₀.toBimodule u₁)
    (hu₂ : IsBimoduleUnitary S₂.toBimodule K₀.toBimodule u₂)
    (hu₀ : IsBimoduleUnitary S₀.toBimodule L₀.toBimodule u₀)
    (s t : InterchangeTest cV cW cL cL' cX cY c₀ u₁ u₂ u₀)
    {za : (G₁.alg standard.reverse).Elements} {zb : (G₂.alg standard.reverse).Elements}
    {z : (F₂.alg standard.reverse).Elements}
    {x : (E₁.alg standard.reverse.leftPart).Elements}
    {y : (E₂.alg standard.reverse.rightPart).Elements}
    (ha : CommutesFirst H' H' (H'.lower _ isLower_standard_reverse za))
    (haV : CommutesFirst V V (V.lower _ isLower_standard_reverse za))
    (hoL : IsFusedPair cL'.product cL'.product (H'.lower _ isLower_standard_reverse za)
      (K'.lower _ isLower_standard_reverse zb)
      ((cL'.iso.symm : L'.space →L[ℂ] cL'.product.toBimodule.space) ∘L
        L'.lower _ isLower_standard_reverse z ∘L
        (cL'.iso : cL'.product.toBimodule.space →L[ℂ] L'.space)))
    (hoY : IsFusedPair cY.product cY.product (V.lower _ isLower_standard_reverse za)
      (W.lower _ isLower_standard_reverse zb)
      ((cY.iso.symm : Y.space →L[ℂ] cY.product.toBimodule.space) ∘L
        Y.lower _ isLower_standard_reverse z ∘L
        (cY.iso : cY.product.toBimodule.space →L[ℂ] Y.space)))
    (hx : s.a ∘L H'.lower _ isLower_standard_reverse za ∘L t.a.adjoint =
      H₀.lower _ isLower_leftPart x)
    (hy : s.b ∘L K'.lower _ isLower_standard_reverse zb ∘L t.b.adjoint =
      K₀.lower _ isLower_rightPart y) :
    s.Q ∘L X.lower _ isLower_standard_reverse z ∘L t.Q.adjoint =
      s.P ∘L Y.lower _ isLower_standard_reverse z ∘L t.P.adjoint := by
  have e₁ := s.isSlice_first.entry hu₁ t.isSlice_first t.isBlackEndMap.comp_upper
    (hx.trans (lower_leftPart_eq H₀ x))
  have e₂ := s.isSlice_second.entry hu₂ t.isSlice_second t.isWhiteEndMap.comp_upper
    (hy.trans (lower_rightPart_eq K₀ y))
  rw [← lower_leftPart_eq] at e₁
  rw [← lower_rightPart_eq] at e₂
  exact (s.isSlice.entry hu₀ t.isSlice t.comp_upper (s.isPairMap.entry t.commutesFirst
      t.commutesSecond t.isPairMap ha hoL hx hy)).trans
    (s.isPairMap_slices.entry (t.commutesFirst_slice hB hu₁) (t.commutesSecond_slice hB hu₂)
      t.isPairMap_slices haV hoY e₁ e₂).symm

section

variable (hB : B.IsConformal) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) (hH₀ : H₀.IsVacuum)
  (hK₀ : K₀.IsVacuum) (hu₁ : IsBimoduleUnitary S₁.toBimodule H₀.toBimodule u₁)
  (hu₂ : IsBimoduleUnitary S₂.toBimodule K₀.toBimodule u₂)
  (hu₀ : IsBimoduleUnitary S₀.toBimodule L₀.toBimodule u₀)

include hB hE₁ hH₀ in
/-- By Haag duality an entry of two black end maps is an action of the lower left part. -/
theorem exists_entry_blackEnd {a a' : H'.space →L[ℂ] H₀.space} (ha : IsBlackEndMap H' H₀ a)
    (ha' : IsBlackEndMap H' H₀ a') {o : H'.space →L[ℂ] H'.space}
    (ho : ∀ z, o ∘L H'.upper _ isUpper_toBlackEnd_standard z =
      H'.upper _ isUpper_toBlackEnd_standard z ∘L o) :
    ∃ x, a ∘L o ∘L a'.adjoint = H₀.lower _ isLower_leftPart x :=
  exists_lower_of_commute_blackEnd hH₀ hB hE₁ isUpper_toBlackEnd_standard _
    (commute_entry ha ha' ho)

include hB hE₂ hK₀ in
/-- By Haag duality an entry of two white end maps is an action of the lower right part. -/
theorem exists_entry_whiteEnd {b b' : K'.space →L[ℂ] K₀.space} (hb : IsWhiteEndMap K' K₀ b)
    (hb' : IsWhiteEndMap K' K₀ b') {o : K'.space →L[ℂ] K'.space}
    (ho : ∀ z, o ∘L K'.upper _ isUpper_toWhiteEnd_standard z =
      K'.upper _ isUpper_toWhiteEnd_standard z ∘L o) :
    ∃ y, b ∘L o ∘L b'.adjoint = K₀.lower _ isLower_rightPart y :=
  exists_lower_of_commute_whiteEnd hK₀ hB hE₂ isUpper_toWhiteEnd_standard _
    (commute_entry hb hb' ho)

include hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀ in
/-- The two sides have the same Gram operators. -/
theorem InterchangeTest.gram (s t : InterchangeTest cV cW cL cL' cX cY c₀ u₁ u₂ u₀) :
    s.Q ∘L t.Q.adjoint = s.P ∘L t.P.adjoint := by
  obtain ⟨x, hx⟩ := exists_entry_blackEnd hB hE₁ hH₀ s.isBlackEndMap t.isBlackEndMap (o := 1)
    fun z => (one_comp_eq _).trans (comp_one_eq _).symm
  obtain ⟨y, hy⟩ := exists_entry_whiteEnd hB hE₂ hK₀ s.isWhiteEndMap t.isWhiteEndMap (o := 1)
    fun z => (one_comp_eq _).trans (comp_one_eq _).symm
  have h := s.entry hB hu₁ hu₂ hu₀ t (za := 1) (zb := 1) (z := 1) (x := x) (y := y)
  simp only [map_one, one_comp_eq] at h hx hy
  have hone : ∀ {D : BicolouredNet A B} {E : BicolouredNet A B} (H : Sector D E),
      CommutesFirst H H 1 := fun H _ => (one_comp_eq _).trans (comp_one_eq _).symm
  refine h (hone H') (hone V) ?_ ?_ hx hy
  · refine fun ξ ξ' η e => (isFusedPair_one ξ ξ' η e).symm.trans ?_ |>.symm
    exact cL'.iso.symm_apply_apply _ |>.symm
  · refine fun ξ ξ' η e => (isFusedPair_one ξ ξ' η e).symm.trans ?_ |>.symm
    exact cY.iso.symm_apply_apply _ |>.symm

include hB hu₁ hu₂ in
/-- Tests from resolutions: their maps resolve the two sides. -/
theorem exists_test_resolution (hu₀ : IsBimoduleUnitary S₀.toBimodule L₀.toBimodule u₀)
    {ι ι' : Type} {T : ι → (H'.space →L[ℂ] H₀.space)} {T' : ι' → (K'.space →L[ℂ] K₀.space)}
    (ha : ∀ i, IsBlackEndMap H' H₀ (T i)) (hb : ∀ j, IsWhiteEndMap K' K₀ (T' j)) :
    ∃ t : ι × ι' → InterchangeTest cV cW cL cL' cX cY c₀ u₁ u₂ u₀,
      (∀ p, (t p).a = T p.1 ∧ (t p).b = T' p.2) ∧
        (IsResolution T → IsResolution T' →
          IsResolution (fun p => (t p).P) ∧ IsResolution fun p => (t p).Q) := by
  obtain ⟨Va, hVa, hVa'⟩ := exists_isSlice_resolution (c := cV) hu₁ fun i => (ha i).comp_upper
  obtain ⟨Wb, hWb, hWb'⟩ := exists_isSlice_resolution (c := cW) hu₂ fun j => (hb j).comp_upper
  have hca : ∀ i, CommutesFirst H' H₀ (T i) := fun i y =>
    comp_black_of_upper isUpper_toBlackEnd_standard (ha i) isBlack_gluingBlack
      le_rfl (B.map toGluingBlack y)
  have hcb : ∀ j, CommutesSecond K' K₀ (T' j) := fun j n =>
    comp_white_of_upper isUpper_toWhiteEnd_standard (hb j) isWhite_gluingWhite
      (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) (B.map toGluingWhite n)
  obtain ⟨M, hM, hM'⟩ := exists_isPairMap_resolution cL' c₀ hca hcb
  obtain ⟨P, hP, hP'⟩ := exists_isPairMap_resolution cY cL
    (fun i y => (hVa i).comp_blackEnd hB hu₁ isUpper_toBlackEnd_standard (ha i)
      (B.map toGluingBlack y))
    fun j n => (hWb j).comp_whiteEnd hB hu₂ isUpper_toWhiteEnd_standard (hb j)
      (B.map toGluingWhite n)
  obtain ⟨Q, hQ, hQ'⟩ := exists_isSlice_resolution (c := cX) hu₀ (T := M) fun p z =>
    (hM p).comp_upper (hca p.1) (ha p.1).comp_leftPart (hb p.2).comp_rightPart z
  exact ⟨fun p => ⟨T p.1, T' p.2, Va p.1, Wb p.2, M p, P p, Q p, ha _, hb _, hVa _, hWb _, hM p,
    hP p, hQ p⟩, fun p => ⟨rfl, rfl⟩, fun h h' => ⟨hP' (hVa' h) (hWb' h'), hQ' (hM' h h')⟩⟩

include hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀ in
/-- There are tests that resolve both sides. -/
theorem exists_resolving_tests :
    ∃ (κ : Type) (t : κ → InterchangeTest cV cW cL cL' cX cY c₀ u₁ u₂ u₀),
      IsResolution (fun p => (t p).P) ∧ IsResolution fun p => (t p).Q := by
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_blackEnd H' hH₀ hB hE₁ isUpper_toBlackEnd_standard
  obtain ⟨ι', T', hT', hTu'⟩ :=
    exists_resolution_whiteEnd K' hK₀ hB hE₂ isUpper_toWhiteEnd_standard
  obtain ⟨t, -, ht⟩ := exists_test_resolution (cV := cV) (cW := cW) (cL := cL) (cL' := cL')
    (cX := cX) (cY := cY) (c₀ := c₀) hB hu₁ hu₂ hu₀ (T := T) (T' := T')
    hTu hTu'
  exact ⟨_, t, ht hT hT'⟩

include hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀ in
/-- **The canonical interchange exists.** -/
theorem exists_isInterchange :
    ∃ U, IsInterchange cV cW cL cL' cX cY c₀ u₁ u₂ u₀ U := by
  obtain ⟨κ, t, hP, hQ⟩ := exists_resolving_tests (cV := cV) (cW := cW) (cL := cL) (cL' := cL')
    (cX := cX) (cY := cY) (c₀ := c₀) hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀
  have g := InterchangeTest.gram (cV := cV) (cW := cW) (cL := cL) (cL' := cL')
    (cX := cX) (cY := cY) (c₀ := c₀) hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀
  obtain ⟨U, hU⟩ := exists_unitary_of_gram hQ hP fun p q => g (t p) (t q)
  refine ⟨U, fun s => DFunLike.congr_fun (hP.hom_ext (A := s.Q ∘L
    (U.toContinuousLinearEquiv : Y.space →L[ℂ] X.space)) (B := s.P) fun q => ?_)⟩
  have hUq : ∀ w, U ((t q).P.adjoint w) = (t q).Q.adjoint w := fun w => hQ.ext fun r =>
    (hU r _).trans (DFunLike.congr_fun (g (t r) (t q)) w).symm
  refine ContinuousLinearMap.ext fun w => ?_
  show s.Q (U ((t q).P.adjoint w)) = s.P ((t q).P.adjoint w)
  rw [hUq]
  exact DFunLike.congr_fun (g s (t q)) w

include hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀ in
/-- **The canonical interchange is the only one.** -/
theorem IsInterchange.unique {U' : Y.space ≃ₗᵢ[ℂ] X.space}
    (h : IsInterchange cV cW cL cL' cX cY c₀ u₁ u₂ u₀ U)
    (h' : IsInterchange cV cW cL cL' cX cY c₀ u₁ u₂ u₀ U') : U = U' := by
  obtain ⟨κ, t, -, hQ⟩ := exists_resolving_tests (cV := cV) (cW := cW) (cL := cL) (cL' := cL')
    (cX := cX) (cY := cY) (c₀ := c₀) hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀
  exact LinearIsometryEquiv.ext fun v => hQ.ext fun p => (h (t p) v).trans (h' (t p) v).symm

include hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀ in
/-- **The canonical interchange respects the two halves.** -/
theorem IsInterchange.isBimoduleUnitary (h : IsInterchange cV cW cL cL' cX cY c₀ u₁ u₂ u₀ U) :
    IsBimoduleUnitary Y.toBimodule X.toBimodule U := by
  obtain ⟨κ, t, hP, hQ⟩ := exists_resolving_tests (cV := cV) (cW := cW) (cL := cL) (cL' := cL')
    (cX := cX) (cY := cY) (c₀ := c₀) hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀
  have g := InterchangeTest.gram (cV := cV) (cW := cW) (cL := cL) (cL' := cL')
    (cX := cX) (cY := cY) (c₀ := c₀) hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀
  refine ⟨fun x v => hQ.ext fun p => ?_, fun y v => ?_⟩
  · show (t p).Q (U (Y.upper _ isUpper_standard x v)) =
      (t p).Q (X.upper _ isUpper_standard x (U v))
    rw [h]
    refine (DFunLike.congr_fun ((t p).isPairMap_slices.comp_upper
      ((t p).commutesFirst_slice hB hu₁) (fun z => comp_upper_incl isUpper_standard
        (t p).isSlice_first.comp_upper isUpper_leftPart (le_refl _)
          (by norm_num [standard, BiInterval.leftPart]) z)
      (fun z => comp_upper_incl isUpper_standard (t p).isSlice_second.comp_upper isUpper_rightPart
        (by norm_num [standard, BiInterval.rightPart]) (le_refl _) z) x) v).trans ?_
    refine (congrArg (L.upper _ isUpper_standard x) (h (t p) v).symm).trans ?_
    exact (DFunLike.congr_fun ((t p).isSlice.comp_upper x) (U v)).symm
  · let u : Y.space →L[ℂ] X.space := (U.toContinuousLinearEquiv : Y.space →L[ℂ] X.space)
    have hL₁ : standard.reverse.leftPart.hi ≤ standard.reverse.hi := by
      norm_num [standard, BiInterval.reverse, BiInterval.leftPart]
    have hR₁ : standard.reverse.lo ≤ standard.reverse.rightPart.lo := by
      norm_num [standard, BiInterval.reverse, BiInterval.rightPart]
    have hleft : ∀ a, u ∘L Y.lower _ isLower_standard_reverse (χ.left _ a) =
        X.lower _ isLower_standard_reverse (χ.left _ a) ∘L u := fun a =>
      ContinuousLinearMap.ext <| hQ.intertwine hP U (fun p => h (t p))
        (fun p q => g (t p) (t q)) fun p q => by
        obtain ⟨x, hx⟩ := exists_entry_blackEnd hB hE₁ hH₀ (t p).isBlackEndMap (t q).isBlackEndMap
          (o := H'.lower _ isLower_leftPart a) fun z =>
            (H'.upper_lower_comm isUpper_toBlackEnd_standard isLower_leftPart
              (show (5 / 3 + 1 / 3 : ℝ) ≤ 2 by norm_num)
              (show (-2 : ℝ) ≤ -1 + -1 by norm_num) z a).symm
        obtain ⟨y, hy⟩ := exists_entry_whiteEnd hB hE₂ hK₀ (t p).isWhiteEndMap (t q).isWhiteEndMap
          (o := 1) fun z => (one_comp_eq _).trans (comp_one_eq _).symm
        have hL : ∀ {D : BicolouredNet A B} (H : Sector D G₁),
            H.lower _ isLower_standard_reverse (G₁.map (Emb.incl
              (I := standard.reverse.leftPart) (J := standard.reverse)
              (le_refl _) hL₁) a) =
              H.lower _ isLower_leftPart a := fun H => H.lower_incl _ _ _ _ a
        refine (t p).entry hB hu₁ hu₂ hu₀ (t q) (za := G₁.map (Emb.incl
              (I := standard.reverse.leftPart) (J := standard.reverse)
              (le_refl _) hL₁) a)
          (zb := 1) (x := x) (y := y) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hL]; exact lower_leftPart_comp_right H' a
        · rw [hL]; exact lower_leftPart_comp_right V a
        · rw [hL, map_one]
          exact isFusedPair_of_actsOnFirst (cL'.isHorizontalFusionUnitary.halves.2.2.1 a)
        · rw [hL, map_one]
          exact isFusedPair_of_actsOnFirst (cY.isHorizontalFusionUnitary.halves.2.2.1 a)
        · rw [hL]; exact hx
        · rw [map_one]; exact hy
    have hright : ∀ b, u ∘L Y.lower _ isLower_standard_reverse (χ.right _ b) =
        X.lower _ isLower_standard_reverse (χ.right _ b) ∘L u := fun b =>
      ContinuousLinearMap.ext <| hQ.intertwine hP U (fun p => h (t p))
        (fun p q => g (t p) (t q)) fun p q => by
        obtain ⟨x, hx⟩ := exists_entry_blackEnd hB hE₁ hH₀ (t p).isBlackEndMap (t q).isBlackEndMap
          (o := 1) fun z => (one_comp_eq _).trans (comp_one_eq _).symm
        obtain ⟨y, hy⟩ := exists_entry_whiteEnd hB hE₂ hK₀ (t p).isWhiteEndMap (t q).isWhiteEndMap
          (o := K'.lower _ isLower_rightPart b) fun z =>
            (K'.upper_lower_comm isUpper_toWhiteEnd_standard isLower_rightPart
              (show (1 + 1 : ℝ) ≤ 2 by norm_num)
              (show (-2 : ℝ) ≤ -(5 / 3) + -(1 / 3) by norm_num) z b).symm
        have hR : ∀ {D : BicolouredNet B C} (K : Sector D G₂),
            K.lower _ isLower_standard_reverse (G₂.map (Emb.incl
              (I := standard.reverse.rightPart) (J := standard.reverse)
              hR₁ (le_refl _)) b) =
              K.lower _ isLower_rightPart b := fun K => K.lower_incl _ _ _ _ b
        refine (t p).entry hB hu₁ hu₂ hu₀ (t q) (za := 1)
          (zb := G₂.map (Emb.incl (I := standard.reverse.rightPart) (J := standard.reverse)
              hR₁ (le_refl _)) b) (x := x) (y := y) ?_ ?_ ?_ ?_ ?_ ?_
        · rw [map_one]; exact fun _ => (one_comp_eq _).trans (comp_one_eq _).symm
        · rw [map_one]; exact fun _ => (one_comp_eq _).trans (comp_one_eq _).symm
        · rw [hR, map_one]
          exact isFusedPair_of_actsOnSecond (cL'.isHorizontalFusionUnitary.halves.2.2.2 b)
        · rw [hR, map_one]
          exact isFusedPair_of_actsOnSecond (cY.isHorizontalFusionUnitary.halves.2.2.2 b)
        · rw [map_one]; exact hx
        · rw [hR]; exact hy
    exact DFunLike.congr_fun (Sector.comp_eq_of_generated (M := F₂.alg standard.reverse)
      (f₁ := χ.left standard.reverse)
      (f₂ := χ.right standard.reverse)
      (Y.lower_normal _ isLower_standard_reverse) (X.lower_normal _ isLower_standard_reverse)
      (fun z => map_star (χ.left standard.reverse).toStarAlgHom z)
      (fun z => map_star (χ.right standard.reverse).toStarAlgHom z)
      (χ.generate standard.reverse) u hleft hright (F₂.map standard.flip y)) v

end

end FieldTheoryResults.ConformalNets

end
