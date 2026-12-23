import Canon.CobordismLow.Framed.TwoBordism
import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Elbows
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.MorseProfiles

/-!
# Framed births, deaths and saddles

The bands of the birth and death of a circle and of the two saddles, framed along their folds,
join the identities to the composites of the folded elbows. The height component of the fold
framing is `1` where the band grows with the height and `-1` where it shrinks.

## Main definitions

* `CobordismLow.FramedModel.birth`, `CobordismLow.FramedModel.death`: the cells of a circle.
* `CobordismLow.FramedModel.split`, `CobordismLow.FramedModel.merge`: the saddles.

## Main results

* `CobordismLow.FramedModel.toSubmanifold_oriented_birth` and its companions: the oriented
  2-bordisms are those of the oriented bands.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open Canon.Bord2 (IsRegularFunction sheet elbowFn cupCapFn capCupFn lineSurface)
open Real (smoothTransition)

/-- The fold of a regular function is nondegenerate if the function does not move against `k`
at its zeros. -/
theorem fold_ne_zero_of_mul_nonneg {G : ℝ × ℝ → ℝ} (hG : IsRegularFunction G) (k : ℤˣ)
    (h : ∀ z, G z = 0 → 0 ≤ ((k : ℤ) : ℝ) * fderiv ℝ G z (1, 0)) (z : ℝ × ℝ) (hz : G z = 0) :
    ((k : ℤ) : ℝ) * fderiv ℝ G z (1, 0) + fderiv ℝ G z (0, 1) * fderiv ℝ G z (0, 1) ≠ 0 := by
  intro hsum
  have h₁ := h z hz
  have h₂ : fderiv ℝ G z (0, 1) = 0 :=
    mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg (fderiv ℝ G z (0, 1))])
  have h₃ : fderiv ℝ G z (1, 0) = 0 := by
    have hk : ((k : ℤ) : ℝ) ≠ 0 := by simp
    rw [h₂, mul_zero, add_zero] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left hk
  exact hG.fderiv_ne_zero z hz (ContinuousLinearMap.ext fun v ↦ by
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul, h₂, h₃]
    simp)

/-- Over an open part of the plane on which one function is the other moved, the standard fold
framing of the band of the one is that of the other moved. -/
theorem agreeOn_standard_translate {G G' : ℝ × ℝ → ℝ} (hG : IsRegularFunction G)
    (hG' : IsRegularFunction G') (k : ℤˣ) {h h'} (a b : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (he : ∀ z ∈ U, G' z = G (z - (a, b))) :
    FramedSurface.AgreeOn (heightTime ⁻¹' U) (FoldData.standard hG' k h').framing.surface
      ((FoldData.standard hG k h).framing.surface.translate a b) := by
  intro p hp
  set B' := (FoldData.standard hG' k h').framing
  set B := (FoldData.standard hG k h).framing
  have hc : bandCoords (p - (a, (b, 0))) = (p.1 - a, p.2.1 - b, Canon.firstCoord p.2.2) := by
    simp [bandCoords_apply]
  have hz : G' (p.1, p.2.1) = G (p.1 - a, p.2.1 - b) := he _ hp
  have hmem : p ∈ B'.surface.carrier ↔ p - (a, (b, 0)) ∈ B.surface.carrier := by
    simp only [BandFraming.mem_surface, hc, bandCoords_apply, sheet, hz]
    simp [bandEmbed_apply, Prod.ext_iff]
  refine ⟨hmem, ?_⟩
  change _ = B.surface.frame (p - (a, (b, 0)))
  by_cases hq : p ∈ B'.surface.carrier
  · have hd : fderiv ℝ G' (p.1, p.2.1) = fderiv ℝ G (p.1 - a, p.2.1 - b) := by
      have hev : G' =ᶠ[𝓝 (p.1, p.2.1)] fun z ↦ G (z - (a, b)) := by
        filter_upwards [hU.mem_nhds hp] with z hz using he z hz
      rw [hev.fderiv_eq, fderiv_comp_sub]
      simp
    funext i
    rw [B'.frame_surface hq, B.frame_surface (hmem.1 hq), hc, bandCoords_apply]
    refine congrArg bandEmbed (congrFun ?_ i)
    change foldField G' _ _ _ _ = foldField G _ _ _ _
    simp [foldField, foldVec, foldRot, foldDs, foldDt, FoldData.standard, hd]
  · rw [B'.surface.frame_eq_zero p hq, B.surface.frame_eq_zero _ fun h ↦ hq (hmem.2 h)]

/-- Over an open part of the plane on which two functions are equal their standard fold framings
agree. -/
theorem agreeOn_standard {G G' : ℝ × ℝ → ℝ} (hG : IsRegularFunction G)
    (hG' : IsRegularFunction G') (k : ℤˣ) {h h'} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (he : ∀ z ∈ U, G' z = G z) :
    FramedSurface.AgreeOn (heightTime ⁻¹' U) (FoldData.standard hG' k h').framing.surface
      (FoldData.standard hG k h).framing.surface := by
  have := agreeOn_standard_translate hG hG' k (h := h) (h' := h') 0 0 hU fun z hz ↦ by
    rw [he z hz, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero]
  have h₀ : (FoldData.standard hG k ‹_›).framing.surface.translate 0 0 =
      (FoldData.standard hG k ‹_›).framing.surface :=
    BandFraming.translate_surface _ _ 0 0 (fun s t ↦ by simp) fun s t y _ ↦ by simp
  exact h₀ ▸ this

namespace FramedModel

open Canon.Bord2 (birthShape splitShape)

/-- The profile of a cup over a cap has zero as a regular value. -/
theorem isRegularFunction_cupCapFn : IsRegularFunction cupCapFn :=
  ⟨Canon.Bord2.contDiff_cupCapFn, fun t ht h ↦ by
    refine Canon.Bord2.deriv_capCupFn_ne_zero (t := t)
      (by rw [Canon.Bord2.cupCapFn_eq, neg_eq_zero] at ht; exact ht) ?_
    have h' : deriv cupCapFn t = 0 := by rw [← fderiv_apply_one_eq_deriv, h]; rfl
    rwa [funext Canon.Bord2.cupCapFn_eq, deriv.fun_neg, neg_eq_zero] at h'⟩

/-- The profile of a cap over a cup has zero as a regular value. -/
theorem isRegularFunction_capCupFn : IsRegularFunction capCupFn :=
  ⟨Canon.Bord2.contDiff_capCupFn, fun t ht h ↦ by
    refine Canon.Bord2.deriv_capCupFn_ne_zero (t := t) ht ?_
    rw [← fderiv_apply_one_eq_deriv, h]
    rfl⟩

/-- The composite of the folded coevaluation and evaluation is the folded band of the circle. -/
theorem toSurface_coevFold_comp_evFold (k : ℤˣ) :
    ((coevFold k).comp (evFold k)).toSurface = (foldBand isRegularFunction_cupCapFn k).surface := by
  refine FramedSurface.eq_of_agreeOn_univ fun q _ ↦ ?_
  rcases le_or_gt q.2.1 1 with h | h
  · refine (((coevFold k).agreeOn_comp_of_le (evFold k)).trans ?_) q h
    refine ((agreeOn_standard (isRegularFunction_timeFn isRegularFunction_neg_elbowFn)
      (isRegularFunction_timeFn isRegularFunction_cupCapFn) k (U := {z | z.2 < 5 / 4})
      (isOpen_lt continuous_snd continuous_const) fun z hz ↦ ?_).symm).mono fun p hp ↦ ?_
    · change cupCapFn z.2 = -elbowFn z.2
      rw [Canon.Bord2.cupCapFn_eq, Canon.Bord2.capCupFn_of_le (le_of_lt hz)]
    · change p.2.1 < 5 / 4
      have hp' : p.2.1 ≤ 1 := hp
      linarith
  · refine (((coevFold k).agreeOn_comp_of_gt (evFold k)).trans ?_) q h
    refine ((agreeOn_standard_translate (isRegularFunction_timeFn isRegularFunction_elbowFn)
      (isRegularFunction_timeFn isRegularFunction_cupCapFn) k 0 1 (U := {z | 3 / 4 < z.2})
      (isOpen_lt continuous_const continuous_snd) fun z hz ↦ ?_).symm).mono fun p hp ↦ ?_
    · change cupCapFn z.2 = elbowFn (z.2 - 1)
      rw [Canon.Bord2.cupCapFn_eq, Canon.Bord2.capCupFn_of_ge (le_of_lt hz), neg_neg]
    · change 3 / 4 < p.2.1
      have hp' : 1 < p.2.1 := hp
      linarith

/-- The composite of the folded evaluation and coevaluation is the folded band of two elbows. -/
theorem toSurface_evFold_comp_coevFold (k : ℤˣ) :
    ((evFold k).comp (coevFold k)).toSurface = (foldBand isRegularFunction_capCupFn k).surface := by
  refine FramedSurface.eq_of_agreeOn_univ fun q _ ↦ ?_
  rcases le_or_gt q.2.1 1 with h | h
  · refine (((evFold k).agreeOn_comp_of_le (coevFold k)).trans ?_) q h
    refine ((agreeOn_standard (isRegularFunction_timeFn isRegularFunction_elbowFn)
      (isRegularFunction_timeFn isRegularFunction_capCupFn) k (U := {z | z.2 < 5 / 4})
      (isOpen_lt continuous_snd continuous_const) fun z hz ↦ ?_).symm).mono fun p hp ↦ ?_
    · exact Canon.Bord2.capCupFn_of_le (le_of_lt hz)
    · change p.2.1 < 5 / 4
      have hp' : p.2.1 ≤ 1 := hp
      linarith
  · refine (((evFold k).agreeOn_comp_of_gt (coevFold k)).trans ?_) q h
    refine ((agreeOn_standard_translate (isRegularFunction_timeFn isRegularFunction_neg_elbowFn)
      (isRegularFunction_timeFn isRegularFunction_capCupFn) k 0 1 (U := {z | 3 / 4 < z.2})
      (isOpen_lt continuous_const continuous_snd) fun z hz ↦ ?_).symm).mono fun p hp ↦ ?_
    · change capCupFn z.2 = -elbowFn (z.2 - 1)
      exact Canon.Bord2.capCupFn_of_ge (le_of_lt hz)
    · change 3 / 4 < p.2.1
      have hp' : 1 < p.2.1 := hp
      linarith

/-- The height derivative of a band moving by a monotone factor in front of a shape. -/
theorem fderiv_growing {τ P : ℝ → ℝ} {τ' : ℝ} (c : ℝ) (hP : ContDiff ℝ ∞ P)
    (hτ : ContDiff ℝ ∞ τ) {z : ℝ × ℝ} (hτ' : HasDerivAt τ τ' z.1) :
    fderiv ℝ (fun x : ℝ × ℝ ↦ c + τ x.1 * P x.2) z (1, 0) = τ' * P z.2 :=
  (Canon.Bord2.hasDerivAt_slices (contDiff_const.add
    ((hτ.comp contDiff_fst).mul (hP.comp contDiff_snd))) z.1 z.2).1.unique
      ((hτ'.mul_const (P z.2)).const_add c)

/-- The smooth transition is differentiable. -/
theorem hasDerivAt_smoothTransition (s : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition s) s :=
  (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)) s).hasDerivAt

/-- The derivative of the reversed smooth transition. -/
theorem hasDerivAt_smoothTransition_reverse (s : ℝ) :
    HasDerivAt (fun u ↦ smoothTransition (1 - u)) (-deriv smoothTransition (1 - s)) s := by
  simpa [Function.comp_def] using
    (hasDerivAt_smoothTransition (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)

/-- The reversed smooth transition is smooth. -/
theorem contDiff_smoothTransition_reverse :
    ContDiff ℝ ∞ fun u : ℝ ↦ smoothTransition (1 - u) :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The height-dependent profile of the death has zero as a regular value. -/
theorem isRegularFunction_deathFn :
    IsRegularFunction fun x : ℝ × ℝ ↦ -1 + smoothTransition (1 - x.1) * birthShape x.2 := by
  have := Canon.Bord2.isRegularFunction_affine Canon.Bord2.isRegularFunction_birthFn
    (k := -1) (by norm_num) 1 0
  convert this using 2 with x
  rw [add_zero, show (-1 : ℝ) * x.1 + 1 = 1 - x.1 by ring]

/-- The height-dependent profile of the split has zero as a regular value. -/
theorem isRegularFunction_joinFn :
    IsRegularFunction fun x : ℝ × ℝ ↦ 1 + smoothTransition (1 - x.1) * -splitShape x.2 := by
  have := Canon.Bord2.isRegularFunction_affine Canon.Bord2.isRegularFunction_splitFn
    (k := -1) (by norm_num) 1 0
  convert this using 2 with x
  rw [add_zero, show (-1 : ℝ) * x.1 + 1 = 1 - x.1 by ring]

/-- The band of the birth of a circle, folded with `k = 1`. -/
def birthBand : BandFraming fun x : ℝ × ℝ ↦ -1 + smoothTransition x.1 * birthShape x.2 :=
  (FoldData.standard Canon.Bord2.isRegularFunction_birthFn 1
    (fold_ne_zero_of_mul_nonneg Canon.Bord2.isRegularFunction_birthFn 1 fun z _ ↦ by
      rw [fderiv_growing (-1) Canon.Bord2.contDiff_birthShape smoothTransition.contDiff
        (hasDerivAt_smoothTransition z.1)]
      simpa using mul_nonneg (Canon.Bord2.deriv_smoothTransition_nonneg z.1)
        (Canon.Bord2.birthShape_mem z.2).1)).framing

/-- The band of the death of a circle, folded with `k = -1`. -/
def deathBand : BandFraming fun x : ℝ × ℝ ↦ -1 + smoothTransition (1 - x.1) * birthShape x.2 :=
  (FoldData.standard isRegularFunction_deathFn (-1)
    (fold_ne_zero_of_mul_nonneg isRegularFunction_deathFn (-1) fun z _ ↦ by
      rw [fderiv_growing (-1) Canon.Bord2.contDiff_birthShape contDiff_smoothTransition_reverse
        (hasDerivAt_smoothTransition_reverse z.1)]
      simpa using mul_nonneg (Canon.Bord2.deriv_smoothTransition_nonneg (1 - z.1))
        (Canon.Bord2.birthShape_mem z.2).1)).framing

/-- The band of the saddle from two elbows to two strands, folded with `k = 1`. -/
def splitBand : BandFraming fun x : ℝ × ℝ ↦ 1 + smoothTransition (1 - x.1) * -splitShape x.2 :=
  (FoldData.standard isRegularFunction_joinFn 1
    (fold_ne_zero_of_mul_nonneg isRegularFunction_joinFn 1 fun z _ ↦ by
      rw [fderiv_growing 1 Canon.Bord2.contDiff_splitShape.neg contDiff_smoothTransition_reverse
        (hasDerivAt_smoothTransition_reverse z.1)]
      simpa using mul_nonneg (Canon.Bord2.deriv_smoothTransition_nonneg (1 - z.1))
        (Canon.Bord2.splitShape_mem z.2).1)).framing

/-- The band of the saddle from two strands to two elbows, folded with `k = -1`. -/
def mergeBand : BandFraming fun x : ℝ × ℝ ↦ 1 + smoothTransition x.1 * -splitShape x.2 :=
  (FoldData.standard Canon.Bord2.isRegularFunction_splitFn (-1)
    (fold_ne_zero_of_mul_nonneg Canon.Bord2.isRegularFunction_splitFn (-1) fun z _ ↦ by
      rw [fderiv_growing 1 Canon.Bord2.contDiff_splitShape.neg smoothTransition.contDiff
        (hasDerivAt_smoothTransition z.1)]
      simpa using mul_nonneg (Canon.Bord2.deriv_smoothTransition_nonneg z.1)
        (Canon.Bord2.splitShape_mem z.2).1)).framing

/-- The birth of a circle. -/
def birth : FramedTwoBordism (FramedBordism.id FramedPoints.empty)
    ((coevFold 1).comp (evFold 1)) where
  toSurface := birthBand.surface
  isCompact_inter _ hK := birthBand.isCompact_surface_inter hK
  exists_bottom := ⟨0, birthBand.agreeOn_empty (U := {z | z.1 < 0}) fun z hz ↦ by
    simp [smoothTransition.zero_of_nonpos (le_of_lt hz)]⟩
  exists_top := ⟨1, by
    rw [toSurface_coevFold_comp_evFold]
    exact agreeOn_standard (isRegularFunction_timeFn isRegularFunction_cupCapFn) _ 1
      (U := {z | 1 < z.1}) (isOpen_lt continuous_const continuous_fst) fun z hz ↦ by
        simp [smoothTransition.one_of_one_le (le_of_lt hz), birthShape]⟩
  exists_left := ⟨1 / 4, by norm_num, birthBand.agreeOn_empty (U := {z | z.2 < 1 / 4})
    fun z hz ↦ by simp [Canon.Bord2.birthShape_eq_zero (Or.inl (le_of_lt hz))]⟩
  exists_right := ⟨7 / 4, birthBand.agreeOn_empty (U := {z | 7 / 4 < z.2})
    fun z hz ↦ by simp [Canon.Bord2.birthShape_eq_zero (Or.inr (le_of_lt hz))]⟩

/-- The death of a circle. -/
def death : FramedTwoBordism ((coevFold (-1)).comp (evFold (-1)))
    (FramedBordism.id FramedPoints.empty) where
  toSurface := deathBand.surface
  isCompact_inter _ hK := deathBand.isCompact_surface_inter hK
  exists_bottom := ⟨0, by
    rw [toSurface_coevFold_comp_evFold]
    exact agreeOn_standard (isRegularFunction_timeFn isRegularFunction_cupCapFn) _ (-1)
      (U := {z | z.1 < 0}) (isOpen_lt continuous_fst continuous_const) fun z hz ↦ by
        simp [smoothTransition.one_of_one_le (show 1 ≤ 1 - z.1 by
          linarith [show z.1 < 0 from hz]), birthShape]⟩
  exists_top := ⟨1, deathBand.agreeOn_empty (U := {z | 1 < z.1}) fun z hz ↦ by
    simp [smoothTransition.zero_of_nonpos (show 1 - z.1 ≤ 0 by linarith [show 1 < z.1 from hz])]⟩
  exists_left := ⟨1 / 4, by norm_num, deathBand.agreeOn_empty (U := {z | z.2 < 1 / 4})
    fun z hz ↦ by simp [Canon.Bord2.birthShape_eq_zero (Or.inl (le_of_lt hz))]⟩
  exists_right := ⟨7 / 4, deathBand.agreeOn_empty (U := {z | 7 / 4 < z.2})
    fun z hz ↦ by simp [Canon.Bord2.birthShape_eq_zero (Or.inr (le_of_lt hz))]⟩

/-- A band framed along its folds is the pair end over an open part of the plane on which its
function is `1`. -/
theorem agreeOn_standard_pairEnd {G : ℝ × ℝ → ℝ} (hG : IsRegularFunction G) (k : ℤˣ) {h}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h₁ : ∀ z ∈ U, G z = 1) :
    FramedSurface.AgreeOn (heightTime ⁻¹' U) (FoldData.standard hG k h).framing.surface
      pairEnd.sheet :=
  (FoldData.standard hG k h).framing.agreeOn_pairEnd h₁ fun _ hq hz ↦
    FoldData.field_standard_of_eq_one hG k hz (mem_of_superset (hU.mem_nhds hq) h₁)

/-- The saddle from two elbows to two strands. -/
def split : FramedTwoBordism ((evFold 1).comp (coevFold 1)) (FramedBordism.id pairEnd) where
  toSurface := splitBand.surface
  isCompact_inter _ hK := splitBand.isCompact_surface_inter hK
  exists_bottom := ⟨0, by
    rw [toSurface_evFold_comp_coevFold]
    exact agreeOn_standard (isRegularFunction_timeFn isRegularFunction_capCupFn) _ 1
      (U := {z | z.1 < 0}) (isOpen_lt continuous_fst continuous_const) fun z hz ↦ by
        simp [smoothTransition.one_of_one_le (show 1 ≤ 1 - z.1 by
          linarith [show z.1 < 0 from hz]), splitShape]⟩
  exists_top := ⟨1, agreeOn_standard_pairEnd _ 1 (U := {z | 1 < z.1})
    (isOpen_lt continuous_const continuous_fst) fun z hz ↦ by
      simp [smoothTransition.zero_of_nonpos (show 1 - z.1 ≤ 0 by linarith [show 1 < z.1 from hz])]⟩
  exists_left := ⟨1 / 4, by norm_num, agreeOn_standard_pairEnd _ 1 (U := {z | z.2 < 1 / 4})
    (isOpen_lt continuous_snd continuous_const) fun z hz ↦ by
      simp [Canon.Bord2.splitShape_eq_zero (Or.inl (le_of_lt hz))]⟩
  exists_right := ⟨7 / 4, agreeOn_standard_pairEnd _ 1 (U := {z | 7 / 4 < z.2})
    (isOpen_lt continuous_const continuous_snd) fun z hz ↦ by
      simp [Canon.Bord2.splitShape_eq_zero (Or.inr (le_of_lt hz))]⟩

/-- The saddle from two strands to two elbows. -/
def merge : FramedTwoBordism (FramedBordism.id pairEnd)
    ((evFold (-1)).comp (coevFold (-1))) where
  toSurface := mergeBand.surface
  isCompact_inter _ hK := mergeBand.isCompact_surface_inter hK
  exists_bottom := ⟨0, agreeOn_standard_pairEnd _ (-1) (U := {z | z.1 < 0})
    (isOpen_lt continuous_fst continuous_const) fun z hz ↦ by
      simp [smoothTransition.zero_of_nonpos (le_of_lt hz)]⟩
  exists_top := ⟨1, by
    rw [toSurface_evFold_comp_coevFold]
    exact agreeOn_standard (isRegularFunction_timeFn isRegularFunction_capCupFn) _ (-1)
      (U := {z | 1 < z.1}) (isOpen_lt continuous_const continuous_fst) fun z hz ↦ by
        simp [smoothTransition.one_of_one_le (le_of_lt hz), splitShape]⟩
  exists_left := ⟨1 / 4, by norm_num, agreeOn_standard_pairEnd _ (-1) (U := {z | z.2 < 1 / 4})
    (isOpen_lt continuous_snd continuous_const) fun z hz ↦ by
      simp [Canon.Bord2.splitShape_eq_zero (Or.inl (le_of_lt hz))]⟩
  exists_right := ⟨7 / 4, agreeOn_standard_pairEnd _ (-1) (U := {z | 7 / 4 < z.2})
    (isOpen_lt continuous_const continuous_snd) fun z hz ↦ by
      simp [Canon.Bord2.splitShape_eq_zero (Or.inr (le_of_lt hz))]⟩

/-- The surface of the birth is that of the profile of birth. -/
theorem toSubmanifold_oriented_birth :
    birth.oriented.toSubmanifold = lineSurface Canon.Bord2.birthProfile.regular (-1 : ℤˣ) :=
  FoldData.orientation_surface _

/-- The surface of the death is that of the reversed profile of birth. -/
theorem toSubmanifold_oriented_death :
    death.oriented.toSubmanifold =
      lineSurface (Canon.Bord2.birthProfile.reverse 1).regular (-1 : ℤˣ) :=
  FoldData.orientation_surface _

/-- The surface of the split is that of the reversed profile of split. -/
theorem toSubmanifold_oriented_split :
    split.oriented.toSubmanifold =
      lineSurface (Canon.Bord2.splitProfile.reverse 1).regular (-1 : ℤˣ) :=
  FoldData.orientation_surface _

/-- The surface of the merge is that of the profile of split. -/
theorem toSubmanifold_oriented_merge :
    merge.oriented.toSubmanifold = lineSurface Canon.Bord2.splitProfile.regular (-1 : ℤˣ) :=
  FoldData.orientation_surface _

end FramedModel

end CobordismLow
