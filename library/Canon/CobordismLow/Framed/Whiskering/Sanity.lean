import Canon.CobordismLow.Framed.Whiskering
import Canon.CobordismLow.Framed.TwoCell
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.Padding
import Canon.Lemmas.CobordismLow.WhiskerLeft
import Canon.Lemmas.CobordismLow.WhiskerRight
import Canon.Lemmas.CobordismLow.WhiskerRightExists
import Canon.Lemmas.CobordismLow.WhiskerRightLaws
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.ExchangeLaw
import Canon.Lemmas.CobordismLow.WhiskerAssoc
import Canon.CobordismLow.Framed.Examples
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests of the whiskerings of framed 2-bordisms
-/

namespace CobordismLow.Whiskering.Tests

open Set
open scoped ContDiff

open FramedSurface FramedTwoBordism

variable {X Y Z : FramedPoints}

/-- The sliding with `μ = 1` pushes frames forward by the differential of the sliding map. -/
theorem shearFrame_one_eq_fderiv (A : FramedSurface) {c : ℝ → ℝ} (hc : Differentiable ℝ c)
    (q : SurfaceSpace) (i : Fin 2) :
    A.shearFrame c (fun _ ↦ 1) q i =
      fderiv ℝ (fun p : SurfaceSpace ↦ (p.1, (p.2.1 + c p.1, p.2.2))) (unshear c q)
        (A.frame (unshear c q) i) := by
  have hf : HasFDerivAt (fun p : SurfaceSpace ↦ p.2.1) _ (unshear c q) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × Ambient) (p := unshear c q)).fst
  have hg : HasFDerivAt (fun p : SurfaceSpace ↦ c p.1) _ (unshear c q) :=
    (hc q.1).hasDerivAt.hasFDerivAt.comp (unshear c q) hasFDerivAt_fst
  have hu : HasFDerivAt (fun p : SurfaceSpace ↦ p.2.2) _ (unshear c q) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × Ambient) (p := unshear c q)).snd
  have h : HasFDerivAt (fun p : SurfaceSpace ↦ (p.1, (p.2.1 + c p.1, p.2.2))) _ (unshear c q) :=
    hasFDerivAt_fst.prodMk ((hf.add hg).prodMk hu)
  rw [h.fderiv]
  simp [shearFrame, unshear, Prod.ext_iff, mul_comm]

/-- Sliding by a constant is the translation in time. -/
theorem shearFrame_const (A : FramedSurface) (L : ℝ) (μ : ℝ → ℝ) (q : SurfaceSpace) :
    A.shearFrame (fun _ ↦ L) μ q = (A.translate 0 L).frame q := by
  funext i
  show A.frame _ i + _ = A.frame (q - _) i
  rw [show q - ((0 : ℝ), (L, (0 : Ambient))) = unshear (fun _ ↦ L) q by
    simp [unshear, Prod.ext_iff]]
  simp [unshear, Prod.ext_iff]

/-- The slid frame of a height-directed vector on the standard point is tilted by the slope. -/
theorem shearFrame_positive_sheet :
    FramedPoints.positive.sheet.shearFrame (fun s ↦ 2 * s) (fun _ ↦ 1) (0, (0, 0)) 0 =
      ((1, (2, 0)) : SurfaceSpace) := by
  have h : deriv (fun s : ℝ ↦ 2 * s) 0 = 2 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 2).deriv.trans (mul_one 2)
  simp [shearFrame, unshear, FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton,
    h]

/-- The curve of a profile is sent to time zero. -/
theorem unshear_curve (c : ℝ → ℝ) (s : ℝ) (u : Ambient) :
    unshear c (s, (c s, u)) = (s, (0, u)) := by
  simp [unshear]

/-- A constant is a profile between equal lengths. -/
theorem isProfile_const {L : ℝ} (hL : 0 ≤ L) : IsProfile L L fun _ ↦ L :=
  ⟨contDiff_const, fun _ ↦ hL, 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- There is a profile between any two lengths. -/
theorem exists_isProfile {L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L') : ∃ c, IsProfile L L' c :=
  ⟨fun s ↦ L + (L' - L) * Real.smoothTransition s,
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff), fun s ↦ by
      nlinarith [Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s],
    1, fun s hs ↦ by simp [Real.smoothTransition.zero_of_nonpos (show s ≤ 0 by linarith)],
    fun s hs ↦ by simp [Real.smoothTransition.one_of_one_le hs]⟩

/-- A constant is no profile between different lengths. -/
theorem not_isProfile_const_one : ¬ IsProfile 0 1 fun _ ↦ 0 := fun h ↦
  let ⟨K, _, hK⟩ := h.exists_eq
  zero_ne_one (hK K le_rfl)

/-- A profile is nowhere negative. -/
theorem not_isProfile_neg : ¬ IsProfile (-1) (-1) fun _ ↦ -1 := fun h ↦ by
  linarith [h.nonneg 0]

/-- A height itself is no profile. -/
theorem not_isProfile_height (L L' : ℝ) : ¬ IsProfile L L' fun s ↦ s := fun h ↦ by
  obtain ⟨K, -, hK⟩ := h.exists_eq
  linarith [hK K le_rfl, hK (K + 1) (by linarith)]

/-- A whiskering on the left is unique. -/
theorem isWhiskerLeft_unique {M : FramedBordism X Y} {N N' : FramedBordism Y Z}
    {S : FramedTwoBordism N N'} {U U' : FramedTwoBordism (M.comp N) (M.comp N')}
    (h : IsWhiskerLeft M S U) (h' : IsWhiskerLeft M S U') : U.toSurface = U'.toSurface := by
  obtain ⟨η, hη, h₁, h₂⟩ := h
  obtain ⟨η', hη', h₁', h₂'⟩ := h'
  have key : ∀ q : SurfaceSpace, (q ∈ U.toSurface.carrier ↔ q ∈ U'.toSurface.carrier) ∧
      U.toSurface.frame q = U'.toSurface.frame q := fun q ↦ by
    rcases le_or_gt q.2.1 M.length with h | h
    · have e := h₁ q (show q.2.1 < M.length + η by linarith)
      have e' := h₁' q (show q.2.1 < M.length + η' by linarith)
      exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
    · have e := h₂ q (show M.length - η < q.2.1 by linarith)
      have e' := h₂' q (show M.length - η' < q.2.1 by linarith)
      exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
  exact FramedSurface.ext (Set.ext fun q ↦ (key q).1) (funext fun q ↦ (key q).2)

/-- Whiskering on the left shows the 1-bordism up to its length. -/
theorem isWhiskerLeft_mem_of_le {M : FramedBordism X Y} {N N' : FramedBordism Y Z}
    {S : FramedTwoBordism N N'} {U : FramedTwoBordism (M.comp N) (M.comp N')}
    (h : IsWhiskerLeft M S U) {s t : ℝ} {u : Ambient} (ht : t ≤ M.length) :
    (s, (t, u)) ∈ U.toSurface.carrier ↔ (s, (t, u)) ∈ M.toSurface.carrier := by
  obtain ⟨η, hη, h₁, -⟩ := h
  exact (h₁ _ (show t < M.length + η by linarith)).1

/-- Whiskering on the left shows the framing of the 1-bordism up to its length. -/
theorem isWhiskerLeft_frame_of_le {M : FramedBordism X Y} {N N' : FramedBordism Y Z}
    {S : FramedTwoBordism N N'} {U : FramedTwoBordism (M.comp N) (M.comp N')}
    (h : IsWhiskerLeft M S U) {s t : ℝ} {u : Ambient} (ht : t ≤ M.length) :
    U.toSurface.frame (s, (t, u)) = M.toSurface.frame (s, (t, u)) := by
  obtain ⟨η, hη, h₁, -⟩ := h
  exact (h₁ _ (show t < M.length + η by linarith)).2

/-- Whiskering on the left shows the 2-bordism later by the length of the 1-bordism. -/
theorem isWhiskerLeft_mem_add {M : FramedBordism X Y} {N N' : FramedBordism Y Z}
    {S : FramedTwoBordism N N'} {U : FramedTwoBordism (M.comp N) (M.comp N')}
    (h : IsWhiskerLeft M S U) {s t : ℝ} {u : Ambient} (ht : 0 ≤ t) :
    (s, (t + M.length, u)) ∈ U.toSurface.carrier ↔ (s, (t, u)) ∈ S.toSurface.carrier := by
  obtain ⟨η, hη, -, h₂⟩ := h
  have e := (h₂ (s, (t + M.length, u)) (show M.length - η < t + M.length by linarith)).1
  rw [e]
  show (s, (t + M.length, u)) - ((0 : ℝ), (M.length, (0 : Ambient))) ∈ S.toSurface.carrier ↔ _
  simp

/-- Whiskering on the right shows the 2-bordism before the start of its slid partner. -/
theorem isWhiskerRight_mem_of_nonpos {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) {s t : ℝ} {u : Ambient} (ht : t ≤ 0) :
    (s, (t, u)) ∈ U.toSurface.carrier ↔ (s, (t, u)) ∈ S.toSurface.carrier := by
  obtain ⟨c, μ, η, hη, hc, -, -, -, h₁, -⟩ := h
  exact (h₁ _ (show t < c s + η by linarith [hc.nonneg s])).1

/-- The slid 1-bordism never starts earlier than time zero: where both pieces are still their sheets,
whiskering on the right has the points of the source and turns no vector of their frames towards
another height. -/
theorem isWhiskerRight_start {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) {δ : ℝ} (hS : AgreeOn (beforeTime δ) S.toSurface X.sheet)
    (hN : AgreeOn (beforeTime δ) N.toSurface Y.sheet) {q : SurfaceSpace} (hq : q.2.1 < δ)
    (i : Fin 2) :
    (q ∈ U.toSurface.carrier ↔ q ∈ X.sheet.carrier) ∧
      (U.toSurface.frame q i).1 = (X.sheet.frame q i).1 := by
  obtain ⟨c, μ, η, hη, hc, -, -, hSY, h₁, h₂⟩ := h
  rcases lt_or_ge q.2.1 (c q.1 + η) with ht | ht
  · exact ⟨(h₁ q ht).1.trans (hS q hq).1, by rw [(h₁ q ht).2, (hS q hq).2]⟩
  · have hr : c q.1 - η < q.2.1 := by linarith
    have e := hN (unshear c q) (show q.2.1 - c q.1 < δ by linarith [hc.nonneg q.1])
    have hXY := (hS q hq).1.symm.trans (hSY q hr).1
    have hf : X.sheet.frame q = Y.sheet.frame q := (hS q hq).2.symm.trans (hSY q hr).2
    refine ⟨((h₂ q hr).1.trans e.1).trans (Iff.trans (Iff.rfl) hXY.symm), ?_⟩
    rw [(h₂ q hr).2, hf]
    simp only [shearFrame, Prod.fst_add, add_zero, e.2]
    simp [unshear, FramedPoints.sheet]

/-- Far below, whiskering on the right shows the 1-bordism later by the length of the source. -/
theorem isWhiskerRight_mem_below {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) : ∃ K, ∀ (s t : ℝ) (u : Ambient), s ≤ -K → 0 ≤ t →
      ((s, (t + M.length, u)) ∈ U.toSurface.carrier ↔ (s, (t, u)) ∈ N.toSurface.carrier) := by
  obtain ⟨c, μ, η, hη, hc, -, -, -, -, h₂⟩ := h
  obtain ⟨K, hK, -⟩ := hc.exists_eq
  refine ⟨K, fun s t u hs ht ↦ ?_⟩
  have e := (h₂ (s, (t + M.length, u))
    (show c s - η < t + M.length by rw [hK s hs]; linarith)).1
  rw [e]
  simp [unshear, hK s hs]

/-- Far above, whiskering on the right shows the 1-bordism later by the length of the target. -/
theorem isWhiskerRight_mem_above {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) : ∃ K, ∀ (s t : ℝ) (u : Ambient), K ≤ s → 0 ≤ t →
      ((s, (t + M'.length, u)) ∈ U.toSurface.carrier ↔ (s, (t, u)) ∈ N.toSurface.carrier) := by
  obtain ⟨c, μ, η, hη, hc, -, -, -, -, h₂⟩ := h
  obtain ⟨K, -, hK⟩ := hc.exists_eq
  refine ⟨K, fun s t u hs ht ↦ ?_⟩
  have e := (h₂ (s, (t + M'.length, u))
    (show c s - η < t + M'.length by rw [hK s hs]; linarith)).1
  rw [e]
  simp [unshear, hK s hs]

/-- Whiskering on the left shows the framing of the 2-bordism later by the length of the
1-bordism. -/
theorem isWhiskerLeft_frame_add {M : FramedBordism X Y} {N N' : FramedBordism Y Z}
    {S : FramedTwoBordism N N'} {U : FramedTwoBordism (M.comp N) (M.comp N')}
    (h : IsWhiskerLeft M S U) {s t : ℝ} {u : Ambient} (ht : 0 ≤ t) :
    U.toSurface.frame (s, (t + M.length, u)) = S.toSurface.frame (s, (t, u)) := by
  obtain ⟨η, hη, -, h₂⟩ := h
  rw [(h₂ (s, (t + M.length, u)) (show M.length - η < t + M.length by linarith)).2, frame_translate]
  simp

/-- Whiskering on the right shows the framing of the 2-bordism before the start of its slid
partner. -/
theorem isWhiskerRight_frame_of_nonpos {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) {s t : ℝ} {u : Ambient} (ht : t ≤ 0) :
    U.toSurface.frame (s, (t, u)) = S.toSurface.frame (s, (t, u)) := by
  obtain ⟨c, μ, η, hη, hc, -, -, -, h₁, -⟩ := h
  exact (h₁ _ (show t < c s + η by linarith [hc.nonneg s])).2

/-- Far below, whiskering on the right shows the framing of the 1-bordism later by the length of
the source. -/
theorem isWhiskerRight_frame_below {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) : ∃ K, ∀ (s t : ℝ) (u : Ambient), s ≤ -K → 0 ≤ t →
      U.toSurface.frame (s, (t + M.length, u)) = N.toSurface.frame (s, (t, u)) := by
  obtain ⟨c, μ, η, hη, hc, -, -, -, -, h₂⟩ := h
  obtain ⟨K, hK, -⟩ := hc.exists_eq
  refine ⟨K + 1, fun s t u hs ht ↦ ?_⟩
  have hc' : deriv c s = 0 :=
    (Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (Iio_mem_nhds (show s < -K by linarith))
      fun r (hr : r < -K) ↦ hK r hr.le)).trans (deriv_const s M.length)
  rw [(h₂ (s, (t + M.length, u))
    (show c s - η < t + M.length by rw [hK s (by linarith)]; linarith)).2]
  funext i
  simp [shearFrame, unshear, hK s (by linarith), hc']

/-- Far above, whiskering on the right shows the framing of the 1-bordism later by the length of
the target. -/
theorem isWhiskerRight_frame_above {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) : ∃ K, ∀ (s t : ℝ) (u : Ambient), K ≤ s → 0 ≤ t →
      U.toSurface.frame (s, (t + M'.length, u)) = N.toSurface.frame (s, (t, u)) := by
  obtain ⟨c, μ, η, hη, hc, -, -, -, -, h₂⟩ := h
  obtain ⟨K, -, hK⟩ := hc.exists_eq
  refine ⟨K + 1, fun s t u hs ht ↦ ?_⟩
  have hc' : deriv c s = 0 :=
    (Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (Ioi_mem_nhds (show K < s by linarith))
      fun r (hr : K < r) ↦ hK r hr.le)).trans (deriv_const s M'.length)
  rw [(h₂ (s, (t + M'.length, u))
    (show c s - η < t + M'.length by rw [hK s (by linarith)]; linarith)).2]
  funext i
  simp [shearFrame, unshear, hK s (by linarith), hc']

/-- Whiskering on the right shows all of the 2-bordism that differs from the sheet of the middle
object. -/
theorem isWhiskerRight_frame_of_ne_sheet {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) {q : SurfaceSpace}
    (hq : S.toSurface.frame q ≠ Y.sheet.frame q) :
    U.toSurface.frame q = S.toSurface.frame q := by
  obtain ⟨c, μ, η, hη, -, -, -, hS, h₁, -⟩ := h
  rcases lt_or_ge q.2.1 (c q.1 + η) with ht | ht
  · exact (h₁ q ht).2
  · exact absurd (hS q (show c q.1 - η < q.2.1 by linarith)).2 hq

/-- The product on a composite is the whiskering on the left of the product on its second
factor. -/
theorem isWhiskerLeft_product (M : FramedBordism X Y) {N : FramedBordism Y Z}
    {I : FramedTwoBordism N N} (hI : I.toSurface = N.toSurface)
    {J : FramedTwoBordism (M.comp N) (M.comp N)} (hJ : J.toSurface = (M.comp N).toSurface) :
    IsWhiskerLeft M I J := by
  rw [IsWhiskerLeft, hI, hJ]
  exact M.exists_agreeOn_comp N

/-- The product on a composite is the whiskering on the right of the product on its first
factor. -/
theorem isWhiskerRight_product {M : FramedBordism X Y} {I : FramedTwoBordism M M}
    (hI : I.toSurface = M.toSurface) (N : FramedBordism Y Z)
    {J : FramedTwoBordism (M.comp N) (M.comp N)} (hJ : J.toSurface = (M.comp N).toSurface) :
    IsWhiskerRight I N J := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := M.exists_agreeOn_comp N
  obtain ⟨δ', hδ', -, hY⟩ := M.exists_collar
  refine ⟨fun _ ↦ M.length, fun _ ↦ 0, min δ δ', lt_min hδ hδ',
    isProfile_const M.length_nonneg, contDiff_const, fun _ _ ↦ rfl, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [hI]
    exact hY.mono fun q (hq : M.length - min δ δ' < q.2.1) ↦
      show M.length - δ' < q.2.1 by linarith [min_le_right δ δ']
  · rw [hI, hJ]
    exact h₁.mono fun q (hq : q.2.1 < M.length + min δ δ') ↦
      show q.2.1 < M.length + δ by linarith [min_le_left δ δ']
  · have hq' : M.length - min δ δ' < q.2.1 := hq
    have e := h₂ q (show M.length - δ < q.2.1 by linarith [min_le_left δ δ'])
    have h : q - ((0 : ℝ), (M.length, (0 : Ambient))) = unshear (fun _ ↦ M.length) q := by
      simp [unshear, Prod.ext_iff]
    rw [hJ, e.2, shearFrame_const]
    exact ⟨e.1.trans (iff_of_eq (congrArg (fun r ↦ r ∈ N.toSurface.carrier) h)), rfl⟩

/-- An elbow follows a 2-bordism that lengthens the strands at its two ends. -/
theorem exists_isWhiskerRight_elbow
    (S : FramedTwoBordism (FramedBordism.id Models.elbowSource)
      (FramedBordism.cylinder Models.elbowSource 1 zero_le_one)) :
    ∃ U, IsWhiskerRight S Models.elbow U :=
  exists_isWhiskerRight S Models.elbow

/-- Every 2-bordism can be glued horizontally to a 1-bordism on either side. -/
theorem exists_whiskerings {W : FramedPoints} (M : FramedBordism W X) {N N' : FramedBordism X Y}
    (S : FramedTwoBordism N N') (P : FramedBordism Y Z) :
    (∃ U, IsWhiskerLeft M S U) ∧ ∃ U, IsWhiskerRight S P U :=
  ⟨exists_isWhiskerLeft M S, exists_isWhiskerRight S P⟩

/-- Whiskerings on the right by any profiles and corrections are isomorphic-isotopic. -/
theorem isWhiskerRight_unique {M M' : FramedBordism X Y} {S : FramedTwoBordism M M'}
    {N : FramedBordism Y Z} {U U' : FramedTwoBordism (M.comp N) (M'.comp N)}
    (h : IsWhiskerRight S N U) (h' : IsWhiskerRight S N U') : U.IsEquivalent U' :=
  h.isEquivalent h' (FramedSurface.IsEquivalent.refl _)

/-- A 2-bordism that lengthens the strands at the two ends of an elbow exists and is followed by
it. -/
theorem exists_isWhiskerRight_elbow_lengthening :
    ∃ (S : FramedTwoBordism (FramedBordism.id Models.elbowSource)
      (FramedBordism.cylinder Models.elbowSource 1 zero_le_one)) (U : _),
      IsWhiskerRight S Models.elbow U :=
  ⟨shape _ _ rfl, exists_isWhiskerRight _ _⟩

/-- Equivalent 2-bordisms have equivalent whiskerings on either side. -/
theorem isWhiskerLeft_isWhiskerRight_congr {W : FramedPoints} {M : FramedBordism W X}
    {N N' : FramedBordism X Y} {P : FramedBordism Y Z} {S S' : FramedTwoBordism N N'}
    {U U' : FramedTwoBordism (M.comp N) (M.comp N')}
    {V V' : FramedTwoBordism (N.comp P) (N'.comp P)} (hS : S.IsEquivalent S')
    (hU : IsWhiskerLeft M S U) (hU' : IsWhiskerLeft M S' U') (hV : IsWhiskerRight S P V)
    (hV' : IsWhiskerRight S' P V') : U.IsEquivalent U' ∧ V.IsEquivalent V' :=
  ⟨hU.isEquivalent hU' hS, hV.isEquivalent hV' hS⟩

/-- Whiskering on the left respects vertical gluing. -/
theorem isWhiskerLeft_vcomp {M : FramedBordism X Y} {N N' N'' : FramedBordism Y Z}
    {S : FramedTwoBordism N N'} {T : FramedTwoBordism N' N''}
    {U : FramedTwoBordism (M.comp N) (M.comp N')}
    {U' : FramedTwoBordism (M.comp N') (M.comp N'')} {V : FramedTwoBordism N N''}
    {G V' : FramedTwoBordism (M.comp N) (M.comp N'')} (hU : IsWhiskerLeft M S U)
    (hU' : IsWhiskerLeft M T U') (hV : IsVertComp S T V) (hG : IsVertComp U U' G)
    (hV' : IsWhiskerLeft M V V') : G.IsEquivalent V' :=
  hU.vcomp hU' hV hG hV'

/-- Whiskering on the right respects vertical gluing. -/
theorem isWhiskerRight_vcomp {M M' M'' : FramedBordism X Y} {N : FramedBordism Y Z}
    {S : FramedTwoBordism M M'} {T : FramedTwoBordism M' M''}
    {U : FramedTwoBordism (M.comp N) (M'.comp N)} {U' : FramedTwoBordism (M'.comp N) (M''.comp N)}
    {V : FramedTwoBordism M M''} {G W : FramedTwoBordism (M.comp N) (M''.comp N)}
    (hU : IsWhiskerRight S N U) (hU' : IsWhiskerRight T N U') (hV : IsVertComp S T V)
    (hG : IsVertComp U U' G) (hW : IsWhiskerRight V N W) : G.IsEquivalent W :=
  hU.vcomp hU' hV hG hW

/-- Gluing an identity before a 2-bordism changes nothing, and gluing one after it gives an
equivalent 2-bordism. -/
theorem isWhiskerLeft_id_left_isWhiskerRight_id_right {M M' : FramedBordism X Y}
    {S : FramedTwoBordism M M'}
    {U : FramedTwoBordism ((FramedBordism.id X).comp M) ((FramedBordism.id X).comp M')}
    {V : FramedTwoBordism (M.comp (FramedBordism.id Y)) (M'.comp (FramedBordism.id Y))}
    (hU : IsWhiskerLeft (FramedBordism.id X) S U)
    (hV : IsWhiskerRight S (FramedBordism.id Y) V) :
    U.toSurface = S.toSurface ∧ V.toSurface.IsEquivalent S.toSurface :=
  ⟨hU.toSurface_id_left, hV.id_right⟩

/-- Gluing a composite before a 2-bordism is gluing its two factors one by one. -/
theorem isWhiskerLeft_comp {W : FramedPoints} {L : FramedBordism W X} {M : FramedBordism X Y}
    {N N' : FramedBordism Y Z} {S : FramedTwoBordism N N'}
    {U : FramedTwoBordism ((L.comp M).comp N) ((L.comp M).comp N')}
    {V : FramedTwoBordism (M.comp N) (M.comp N')}
    {V' : FramedTwoBordism (L.comp (M.comp N)) (L.comp (M.comp N'))}
    (hU : IsWhiskerLeft (L.comp M) S U) (hV : IsWhiskerLeft M S V) (hV' : IsWhiskerLeft L V V') :
    U.toSurface.IsEquivalent V'.toSurface :=
  hU.comp_left hV hV'

/-- Gluing a composite after a 2-bordism is gluing its two factors one by one. -/
theorem isWhiskerRight_comp {W : FramedPoints} {M M' : FramedBordism W X} {N : FramedBordism X Y}
    {P : FramedBordism Y Z} {S : FramedTwoBordism M M'}
    {U : FramedTwoBordism (M.comp (N.comp P)) (M'.comp (N.comp P))}
    {V : FramedTwoBordism (M.comp N) (M'.comp N)}
    {V' : FramedTwoBordism ((M.comp N).comp P) ((M'.comp N).comp P)}
    (hU : IsWhiskerRight S (N.comp P) U) (hV : IsWhiskerRight S N V)
    (hV' : IsWhiskerRight V P V') : U.toSurface.IsEquivalent V'.toSurface :=
  hU.comp_right hV hV'

/-- The two ways of gluing two 2-bordisms horizontally are equivalent: below the one on the right
and then the one on the left, or the other way round. -/
theorem isWhiskerLeft_isWhiskerRight_exchange {f g : FramedBordism X Y} {h i : FramedBordism Y Z}
    {S : FramedTwoBordism f g} {T : FramedTwoBordism h i}
    {A : FramedTwoBordism (f.comp h) (f.comp i)} {B : FramedTwoBordism (f.comp i) (g.comp i)}
    {C : FramedTwoBordism (f.comp h) (g.comp h)} {D : FramedTwoBordism (g.comp h) (g.comp i)}
    {U U' : FramedTwoBordism (f.comp h) (g.comp i)} (hA : IsWhiskerLeft f T A)
    (hB : IsWhiskerRight S i B) (hU : IsVertComp A B U) (hC : IsWhiskerRight S h C)
    (hD : IsWhiskerLeft g T D) (hU' : IsVertComp C D U') : U.IsEquivalent U' :=
  isEquivalent_exchange hA hB hU hC hD hU'

/-- The untwisted circle cell is no whiskering of the twisted one by an identity. -/
theorem not_isWhiskerLeft_fullTwist :
    ¬ IsWhiskerLeft (FramedBordism.id FramedPoints.empty) (TwistedCylinder.fullTwist 1)
      ((TwistedCylinder.fullTwist 0).copy (FramedBordism.id_comp _).symm
        (FramedBordism.id_comp _).symm) := fun h ↦ by
  have e := h.toSurface_id_left
  rw [FramedTwoBordism.copy_toSurface, TwistedCylinder.fullTwist_zero] at e
  exact TwistedCylinder.not_isEquivalent_fullTwist one_ne_zero
    (show FramedSurface.IsEquivalent _ _ by rw [← e]; exact FramedSurface.IsEquivalent.refl _)

/-- The untwisted circle cell is no whiskering on the right of the twisted one by an identity. -/
theorem not_isWhiskerRight_fullTwist :
    ¬ IsWhiskerRight (TwistedCylinder.fullTwist 1) (FramedBordism.id FramedPoints.empty)
      ((TwistedCylinder.fullTwist 0).copy (FramedBordism.comp_id _).symm
        (FramedBordism.comp_id _).symm) := fun h ↦ by
  have e := h.id_right.symm
  rw [FramedTwoBordism.copy_toSurface, TwistedCylinder.fullTwist_zero] at e
  exact TwistedCylinder.not_isEquivalent_fullTwist one_ne_zero e

end CobordismLow.Whiskering.Tests
