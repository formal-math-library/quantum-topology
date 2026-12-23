import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcCells
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.FoldFraming
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetExamples
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetOps
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Elbows

/-!
# Framed elbows

The evaluation of the standard positive and negative points is the band of a function of time
falling from `1` to `-1`, framed by the height and its tangent. The coevaluation is the band of
the negative of that function, framed in the same way. The same band framed along its fold gives
the two adjoints of the evaluation: the framing makes half a turn along the elbow, in one sense
or in the other.

## Main definitions

* `CobordismLow.FramedModel.pairEnd`: the positive and the negative point side by side.
* `CobordismLow.FoldData.standard`: the fold framing which is constant on straight strands.
* `CobordismLow.FramedModel.ev`, `CobordismLow.FramedModel.coev`: the tangential elbows.
* `CobordismLow.FramedModel.evFold k`, `CobordismLow.FramedModel.coevFold k`: the folded elbows;
  the coevaluations folded with `k = 1` and `k = -1` are the adjoints of the evaluation.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open Canon.Bord2 (IsRegularFunction sheet band elbowFn lineSurface lineSurface_comp_snd)

namespace FramedModel

/-- The standard positive point, tagged by `0`, beside the standard negative point, tagged by
`1`. -/
abbrev pairEnd : FramedPoints := FramedPoints.positive.disjUnion FramedPoints.negative

/-- The pair consists of the origin and the first unit vector. -/
theorem mem_pairEnd {x : Ambient} : x ∈ pairEnd.carrier ↔ x = 0 ∨ x = Canon.firstAxis := by
  have h₀ : pointTag 0 0 = 0 := by simp [pointTag]
  have h₁ : pointTag 1 0 = Canon.firstAxis := by simp [pointTag, tagAxis, Canon.firstAxis]
  simp [pairEnd, FramedPoints.disjUnion, FramedPoints.positive, FramedPoints.negative,
    FramedPoints.singleton, pointTagEmbedding, h₀, h₁]

/-- The frames of the two points of the pair: one positive, one negative. -/
theorem frame_pairEnd (y : ℝ) (hy : y = 0 ∨ y = 1) :
    pairEnd.frame (y • Canon.firstAxis) = ![(1, 0), (0, 1 - 2 * y)] := by
  have h₀ : (0 : ℝ) • Canon.firstAxis = pointTag 0 0 := by simp [pointTag]
  have h₁ : (1 : ℝ) • Canon.firstAxis = pointTag 1 0 := by
    simp [pointTag, tagAxis, Canon.firstAxis]
  rcases hy with rfl | rfl
  · rw [h₀]
    change Function.extend (pointTag 0) _ 0 _ + Function.extend (pointTag 1) _ 0 _ = _
    rw [(injective_pointTag 0).extend_apply, Function.extend_apply' _ _ _
      fun ⟨v, hv⟩ ↦ pointTag_ne one_ne_zero v 0 hv]
    simp [FramedPoints.positive, FramedPoints.singleton]
  · rw [h₁]
    change Function.extend (pointTag 0) _ 0 _ + Function.extend (pointTag 1) _ 0 _ = _
    rw [(injective_pointTag 1).extend_apply, Function.extend_apply' _ _ _
      fun ⟨v, hv⟩ ↦ pointTag_ne zero_ne_one v 0 hv]
    norm_num [FramedPoints.positive, FramedPoints.negative, FramedPoints.singleton]

end FramedModel

open FramedModel (pairEnd)

namespace BandFraming

variable {G : ℝ × ℝ → ℝ} (B : BandFraming G)

/-- Where a band is two straight strands with their constant frames it is the thickening of the
positive and the negative point. -/
theorem agreeOn_pairEnd {U : Set (ℝ × ℝ)} (hG : ∀ z ∈ U, G z = 1)
    (hF : ∀ q, (q.1, q.2.1) ∈ U → sheet G q = 0 →
      B.field q = ![(1, 0, 0), (0, 1 - 2 * q.2.2, 0)]) :
    FramedSurface.AgreeOn (heightTime ⁻¹' U) B.surface pairEnd.sheet := by
  intro p hp
  have key : p ∈ B.surface.carrier ↔ p.2.2 ∈ pairEnd.carrier := by
    have hG' : G (p.1, p.2.1) = 1 := hG _ hp
    rw [B.mem_surface, FramedModel.mem_pairEnd]
    simp only [bandCoords_apply, bandEmbed_apply, sheet, hG', Prod.ext_iff, true_and]
    constructor
    · rintro ⟨h, hx⟩
      have h' : Canon.firstCoord p.2.2 * (Canon.firstCoord p.2.2 - 1) = 0 := by
        linear_combination h / 4
      rcases mul_eq_zero.1 h' with h' | h'
      · exact Or.inl (by rw [← hx, h', zero_smul])
      · exact Or.inr (by rw [← hx, sub_eq_zero.1 h', one_smul])
    · rintro (h | h) <;> norm_num [h, Canon.firstCoord_firstAxis]
  refine ⟨key, ?_⟩
  by_cases h : p ∈ B.surface.carrier
  · have hy : Canon.firstCoord p.2.2 = 0 ∨ Canon.firstCoord p.2.2 = 1 := by
      rcases FramedModel.mem_pairEnd.1 (key.1 h) with e | e <;>
        simp [e, Canon.firstCoord_firstAxis]
    have hx : Canon.firstCoord p.2.2 • Canon.firstAxis = p.2.2 :=
      congrArg (fun q : SurfaceSpace ↦ q.2.2) h.2
    have hfr := FramedModel.frame_pairEnd _ hy
    rw [hx] at hfr
    funext i
    rw [B.frame_surface h, hF (bandCoords p) hp h.1]
    change _ = ((pairEnd.frame p.2.2 i).1, ((pairEnd.frame p.2.2 i).2, (0 : Ambient)))
    rw [hfr]
    fin_cases i <;> simp [bandEmbed_apply, bandCoords_apply]
  · rw [B.surface.frame_eq_zero p h, pairEnd.sheet.frame_eq_zero p fun h' ↦ h (key.2 h')]

/-- Where the function of a band is negative the band is empty. -/
theorem agreeOn_empty {U : Set (ℝ × ℝ)} (hG : ∀ z ∈ U, G z < 0) :
    FramedSurface.AgreeOn (heightTime ⁻¹' U) B.surface FramedPoints.empty.sheet := by
  intro p hp
  have h : p ∉ B.surface.carrier := fun h ↦ by
    have h' := h.1
    simp only [sheet] at h'
    nlinarith [hG _ hp, show G ((bandCoords p).1, (bandCoords p).2.1) = G (heightTime p) from rfl]
  have h' : p ∉ FramedPoints.empty.sheet.carrier := Finset.notMem_empty _
  exact ⟨iff_of_false h h', by
    rw [B.surface.frame_eq_zero p h, FramedPoints.empty.sheet.frame_eq_zero p h']⟩

variable {g : ℝ → ℝ} (C : BandFraming (timeFn g))

/-- The band of a function of time framed by fields independent of the height is invariant in
height. -/
theorem isHeightInvariant_surface (hF : ∀ a q, C.field (q.1 + a, q.2) = C.field q) :
    C.surface.IsHeightInvariant := fun a ↦
  C.translate_surface C a 0 (fun _ _ ↦ by simp) fun s t y _ ↦ by
    simpa using hF a (s - a, (t, y))

/-- The framed bordism of a band of a function of time. -/
def bordism {X Y : FramedPoints} {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ a q, C.field (q.1 + a, q.2) = C.field q)
    (hcol : ∃ δ > 0, FramedSurface.AgreeOn (FramedSurface.beforeTime δ) C.surface X.sheet ∧
      FramedSurface.AgreeOn (FramedSurface.afterTime (L - δ)) C.surface Y.sheet) :
    FramedBordism X Y where
  length := L
  toSurface := C.surface
  length_nonneg := hL
  isHeightInvariant := C.isHeightInvariant_surface hF
  isCompact_slab := C.isCompact_surface_inter (isCompact_singleton.prod isCompact_Icc)
  exists_collar := hcol

/-- The band of an antitone function is joined at each height to its early ends. -/
theorem reachesEnds_of_antitone (hg : Antitone g) : C.surface.ReachesEnds := by
  intro p hp R
  obtain ⟨h0, hpe⟩ := C.mem_surface.1 hp
  simp only [bandCoords_apply, sheet] at h0
  set t := p.2.1
  set y := Canon.firstCoord p.2.2
  have hc : Continuous g := (C.regular.contDiff.continuous.comp (continuous_const.prodMk
    continuous_id : Continuous fun u : ℝ ↦ ((0 : ℝ), u)))
  obtain ⟨ε, hε, hy⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 2 * y - 1 = ε * Real.sqrt (g t) := by
    have hgt : g t = (2 * y - 1) ^ 2 := by simp only [timeFn] at h0; linarith
    rcases le_total 0 (2 * y - 1) with h | h
    · exact ⟨1, one_mul 1, by rw [hgt, Real.sqrt_sq h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [hgt, Real.sqrt_sq_eq_abs, abs_of_nonpos h]; ring⟩
  let φ : ℝ → SurfaceSpace := fun u ↦ bandEmbed (p.1, (u, (1 + ε * Real.sqrt (g u)) / 2))
  refine ⟨φ '' Iic t, isPreconnected_Iic.image φ (by fun_prop), ?_,
    ⟨t, self_mem_Iic, ?_⟩, ?_, φ (min t (-(|R| + 1))), ⟨_, mem_Iic.2 (min_le_left _ _), rfl⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine C.bandEmbed_mem.2 ?_
    have h : 0 ≤ g u := (show 0 ≤ g t by
      simp only [timeFn] at h0; nlinarith [sq_nonneg (2 * y - 1)]).trans (hg hu)
    simp only [sheet, timeFn]
    rw [show 2 * ((1 + ε * Real.sqrt (g u)) / 2) - 1 = ε * Real.sqrt (g u) by ring, mul_pow,
      sq ε, hε, one_mul, Real.sq_sqrt h, sub_self]
  · conv_rhs => rw [← hpe, bandCoords_apply]
    simp only [φ]
    rw [show (1 + ε * Real.sqrt (g t)) / 2 = y by linarith]
  · rintro _ ⟨u, -, rfl⟩
    rfl
  · have : min t (-(|R| + 1)) ≤ -(|R| + 1) := min_le_right _ _
    change R < |min t (-(|R| + 1))|
    rw [abs_of_nonpos (by linarith [abs_nonneg R])]
    linarith [le_abs_self R]

/-- The band of a monotone function is joined at each height to its late ends. -/
theorem reachesEnds_of_monotone (hg : Monotone g) : C.surface.ReachesEnds := by
  intro p hp R
  obtain ⟨h0, hpe⟩ := C.mem_surface.1 hp
  simp only [bandCoords_apply, sheet] at h0
  set t := p.2.1
  set y := Canon.firstCoord p.2.2
  have hc : Continuous g := (C.regular.contDiff.continuous.comp (continuous_const.prodMk
    continuous_id : Continuous fun u : ℝ ↦ ((0 : ℝ), u)))
  obtain ⟨ε, hε, hy⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 2 * y - 1 = ε * Real.sqrt (g t) := by
    have hgt : g t = (2 * y - 1) ^ 2 := by simp only [timeFn] at h0; linarith
    rcases le_total 0 (2 * y - 1) with h | h
    · exact ⟨1, one_mul 1, by rw [hgt, Real.sqrt_sq h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [hgt, Real.sqrt_sq_eq_abs, abs_of_nonpos h]; ring⟩
  let φ : ℝ → SurfaceSpace := fun u ↦ bandEmbed (p.1, (u, (1 + ε * Real.sqrt (g u)) / 2))
  refine ⟨φ '' Ici t, isPreconnected_Ici.image φ (by fun_prop), ?_,
    ⟨t, self_mem_Ici, ?_⟩, ?_, φ (max t (|R| + 1)), ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine C.bandEmbed_mem.2 ?_
    have h : 0 ≤ g u := (show 0 ≤ g t by
      simp only [timeFn] at h0; nlinarith [sq_nonneg (2 * y - 1)]).trans (hg hu)
    simp only [sheet, timeFn]
    rw [show 2 * ((1 + ε * Real.sqrt (g u)) / 2) - 1 = ε * Real.sqrt (g u) by ring, mul_pow,
      sq ε, hε, one_mul, Real.sq_sqrt h, sub_self]
  · conv_rhs => rw [← hpe, bandCoords_apply]
    simp only [φ]
    rw [show (1 + ε * Real.sqrt (g t)) / 2 = y by linarith]
  · rintro _ ⟨u, -, rfl⟩
    rfl
  · change R < |max t (|R| + 1)|
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self R) (lt_add_one _))
      ((le_max_right _ _).trans (le_abs_self _))

end BandFraming

namespace FoldData

variable {G : ℝ × ℝ → ℝ}

/-- The fold framing with height component `k = ±1` and time component `∂ₜG`, turned by the angle
`π ((1 - k) / 2 + k y)`. -/
def standard (hG : IsRegularFunction G) (k : ℤˣ)
    (h : ∀ z, G z = 0 →
      ((k : ℤ) : ℝ) * fderiv ℝ G z (1, 0) + fderiv ℝ G z (0, 1) * fderiv ℝ G z (0, 1) ≠ 0) :
    FoldData G where
  k := ((k : ℤ) : ℝ)
  b z := fderiv ℝ G z (0, 1)
  angle q := Real.pi * ((1 - ((k : ℤ) : ℝ)) / 2 + ((k : ℤ) : ℝ) * q.2.2)
  k_ne_zero := by simp
  regular := hG
  contDiff_b := (hG.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  contDiff_angle := by fun_prop
  fold_ne_zero := h

/-- Over an open set where the function is `1` the standard fold framing is the constant frame of
the two strands. -/
theorem field_standard_of_eq_one (hG : IsRegularFunction G) (k : ℤˣ) {h} {q : ℝ × ℝ × ℝ}
    (hq : sheet G q = 0) (h₁ : G =ᶠ[𝓝 (q.1, q.2.1)] fun _ ↦ (1 : ℝ)) :
    (standard hG k h).field q = ![(1, 0, 0), (0, 1 - 2 * q.2.2, 0)] := by
  have hd : fderiv ℝ G (q.1, q.2.1) = 0 := by
    rw [h₁.fderiv_eq]; simp
  simp only [sheet, h₁.self_of_nhds] at hq
  have hy : q.2.2 = 0 ∨ q.2.2 = 1 := by
    rcases mul_eq_zero.1 (show q.2.2 * (q.2.2 - 1) = 0 by linear_combination hq / 4) with e | e
    exacts [Or.inl e, Or.inr (sub_eq_zero.1 e)]
  rcases Int.units_eq_one_or k with rfl | rfl <;> rcases hy with e | e <;>
    norm_num [field, standard, foldField, foldVec, foldRot, foldDs, foldDt, hd, e]

end FoldData

namespace FramedModel

/-- The profile of the evaluation has zero as a regular value. -/
theorem isRegularFunction_elbowFn : IsRegularFunction elbowFn := by
  refine ⟨Canon.Bord2.contDiff_elbowFn, fun t ht h ↦ ?_⟩
  have h' : deriv elbowFn t = 0 := by rw [← fderiv_apply_one_eq_deriv, h]; rfl
  rw [Canon.Bord2.elbowFn_eq_zero_iff.1 ht, Canon.Bord2.hasDerivAt_elbowFn_half.deriv] at h'
  norm_num at h'

/-- The profile of the coevaluation has zero as a regular value. -/
theorem isRegularFunction_neg_elbowFn : IsRegularFunction fun t ↦ -elbowFn t :=
  ⟨isRegularFunction_elbowFn.contDiff.neg, fun t ht h ↦
    isRegularFunction_elbowFn.fderiv_ne_zero t (neg_eq_zero.1 ht)
      (neg_eq_zero.1 (fderiv_fun_neg.symm.trans h))⟩

/-- The profile of the evaluation is antitone. -/
theorem antitone_elbowFn : Antitone elbowFn := fun a b h ↦ by
  unfold elbowFn
  linarith [Real.smoothTransition.monotone (show 2 * a - 1 / 2 ≤ 2 * b - 1 / 2 by linarith)]

/-- Where a function of time is regular its fold is nondegenerate. -/
theorem fold_timeFn_ne_zero {g : ℝ → ℝ} (hg : IsRegularFunction g) (k : ℝ) (z : ℝ × ℝ)
    (hz : timeFn g z = 0) :
    k * fderiv ℝ (timeFn g) z (1, 0) +
      fderiv ℝ (timeFn g) z (0, 1) * fderiv ℝ (timeFn g) z (0, 1) ≠ 0 := by
  obtain ⟨hs, ht⟩ := fderiv_timeFn hg.contDiff z
  rw [hs, ht, mul_zero, zero_add]
  refine mul_self_ne_zero.2 fun h ↦ hg.fderiv_ne_zero z.2 hz (ContinuousLinearMap.ext_ring ?_)
  rw [fderiv_apply_one_eq_deriv, h]
  rfl

/-- The standard fold framing of the band of a regular function of time. -/
def foldBand {g : ℝ → ℝ} (hg : IsRegularFunction g) (k : ℤˣ) : BandFraming (timeFn g) :=
  (FoldData.standard (isRegularFunction_timeFn hg) k
    fun z hz ↦ fold_timeFn_ne_zero hg _ z hz).framing

/-- The standard fold framing of a band of a function of time does not depend on the height. -/
theorem field_foldBand_add {g : ℝ → ℝ} (hg : IsRegularFunction g) (k : ℤˣ) (a : ℝ)
    (q : ℝ × ℝ × ℝ) : (foldBand hg k).field (q.1 + a, q.2) = (foldBand hg k).field q := by
  obtain ⟨h₁, h₂⟩ := fderiv_timeFn hg.contDiff (q.1 + a, q.2.1)
  obtain ⟨e₁, e₂⟩ := fderiv_timeFn hg.contDiff (q.1, q.2.1)
  simp [foldBand, FoldData.framing, FoldData.field, FoldData.standard, foldField, foldVec,
    foldRot, foldDs, foldDt, h₁, h₂, e₁, e₂]

/-- At times below a quarter the profile of the evaluation is locally one. -/
theorem eventually_elbowFn_eq_one {q : ℝ × ℝ × ℝ} (h : q.2.1 < 1 / 4) :
    timeFn elbowFn =ᶠ[𝓝 (q.1, q.2.1)] fun _ ↦ (1 : ℝ) := by
  filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with z hz
  exact Canon.Bord2.elbowFn_of_le (le_of_lt hz)

/-- At times above three quarters the profile of the coevaluation is locally one. -/
theorem eventually_neg_elbowFn_eq_one {q : ℝ × ℝ × ℝ} (h : 3 / 4 < q.2.1) :
    timeFn (fun t ↦ -elbowFn t) =ᶠ[𝓝 (q.1, q.2.1)] fun _ ↦ (1 : ℝ) := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with z hz
  change -elbowFn z.2 = 1
  rw [Canon.Bord2.elbowFn_of_ge (le_of_lt hz), neg_neg]

/-- A tangential field on straight strands is their constant frame. -/
theorem field_tangentialFraming_of_eq_one {g : ℝ → ℝ} (hg : IsRegularFunction g) {q : ℝ × ℝ × ℝ}
    (h : timeFn g =ᶠ[𝓝 (q.1, q.2.1)] fun _ ↦ (1 : ℝ)) :
    (tangentialFraming hg).field q = ![(1, 0, 0), (0, 1 - 2 * q.2.2, 0)] := by
  have hd : deriv g q.2.1 = 0 := by
    rw [← (fderiv_timeFn hg.contDiff (q.1, q.2.1)).2, h.fderiv_eq]
    simp
  simp [tangentialFraming, tangentialField, hd]

/-- A framing of the band of the evaluation which is standard at early times. -/
theorem exists_collar_elbow (B : BandFraming (timeFn elbowFn))
    (hB : ∀ q, q.2.1 < 1 / 4 → sheet (timeFn elbowFn) q = 0 →
      B.field q = ![(1, 0, 0), (0, 1 - 2 * q.2.2, 0)]) :
    ∃ δ > 0, FramedSurface.AgreeOn (FramedSurface.beforeTime δ) B.surface pairEnd.sheet ∧
      FramedSurface.AgreeOn (FramedSurface.afterTime (1 - δ)) B.surface
        FramedPoints.empty.sheet :=
  ⟨1 / 4, by norm_num,
    B.agreeOn_pairEnd (U := {z | z.2 < 1 / 4}) (fun z hz ↦ Canon.Bord2.elbowFn_of_le (le_of_lt hz))
      hB,
    B.agreeOn_empty (U := {z | 1 - 1 / 4 < z.2}) fun z hz ↦ by
      change elbowFn z.2 < 0
      simp only [mem_ofPred_eq] at hz
      rw [Canon.Bord2.elbowFn_of_ge (by linarith)]
      norm_num⟩

/-- A framing of the band of the coevaluation which is standard at late times. -/
theorem exists_collar_neg_elbow (B : BandFraming (timeFn fun t ↦ -elbowFn t))
    (hB : ∀ q, 3 / 4 < q.2.1 → sheet (timeFn fun t ↦ -elbowFn t) q = 0 →
      B.field q = ![(1, 0, 0), (0, 1 - 2 * q.2.2, 0)]) :
    ∃ δ > 0, FramedSurface.AgreeOn (FramedSurface.beforeTime δ) B.surface
        FramedPoints.empty.sheet ∧
      FramedSurface.AgreeOn (FramedSurface.afterTime (1 - δ)) B.surface pairEnd.sheet :=
  ⟨1 / 4, by norm_num,
    B.agreeOn_empty (U := {z | z.2 < 1 / 4}) fun z hz ↦ by
      change -elbowFn z.2 < 0
      rw [Canon.Bord2.elbowFn_of_le (le_of_lt hz)]
      norm_num,
    B.agreeOn_pairEnd (U := {z | 1 - 1 / 4 < z.2}) (fun z hz ↦ by
        change -elbowFn z.2 = 1
        simp only [mem_ofPred_eq] at hz
        rw [Canon.Bord2.elbowFn_of_ge (by linarith), neg_neg])
      fun q hq h ↦ hB q (by simp only [mem_ofPred_eq] at hq; linarith) h⟩

/-- The evaluation: the elbow framed by the height and its tangent. -/
def ev : FramedBordism pairEnd FramedPoints.empty :=
  (tangentialFraming isRegularFunction_elbowFn).bordism zero_le_one (fun _ _ ↦ rfl)
    (exists_collar_elbow _ fun _ h _ ↦
      field_tangentialFraming_of_eq_one _ (eventually_elbowFn_eq_one h))

/-- The coevaluation, the positive point first: the elbow framed by the height and its tangent. -/
def coev : FramedBordism FramedPoints.empty pairEnd :=
  (tangentialFraming isRegularFunction_neg_elbowFn).bordism zero_le_one (fun _ _ ↦ rfl)
    (exists_collar_neg_elbow _ fun _ h _ ↦
      field_tangentialFraming_of_eq_one _ (eventually_neg_elbowFn_eq_one h))

/-- The elbow of the evaluation framed along its fold, turning in the sense `k`. -/
def evFold (k : ℤˣ) : FramedBordism pairEnd FramedPoints.empty :=
  (foldBand isRegularFunction_elbowFn k).bordism zero_le_one
    (field_foldBand_add isRegularFunction_elbowFn k)
    (exists_collar_elbow _ fun _ h hq ↦
      FoldData.field_standard_of_eq_one _ k hq (eventually_elbowFn_eq_one h))

/-- The elbow of the coevaluation framed along its fold, turning in the sense `k`. -/
def coevFold (k : ℤˣ) : FramedBordism FramedPoints.empty pairEnd :=
  (foldBand isRegularFunction_neg_elbowFn k).bordism zero_le_one
    (field_foldBand_add isRegularFunction_neg_elbowFn k)
    (exists_collar_neg_elbow _ fun _ h hq ↦
      FoldData.field_standard_of_eq_one _ k hq (eventually_neg_elbowFn_eq_one h))

/-- The pair underlies a positive and a negative point. -/
theorem orientedPoints_pairEnd : pairEnd.orientedPoints =
    (Canon.BordismPoints.point 1).disjUnion (Canon.BordismPoints.point (-1)) := by
  rw [FramedPoints.orientedPoints_disjUnion, FramedPoints.orientedPoints_positive,
    FramedPoints.orientedPoints_negative]

/-- A curve of the line whose cylinder is a given orientation. -/
theorem curve_eq_of_orientation {X Y : FramedPoints} (M : FramedBordism X Y) {g : ℝ → ℝ}
    (hg : IsRegularFunction (band g)) {hg' : IsRegularFunction (sheet (timeFn g))}
    (h : M.toSurface.orientation = lineSurface hg' (-1 : ℤˣ)) :
    M.oriented.toSubmanifold = Canon.Bord2.lineCurve hg (-1 : ℤˣ) :=
  eq_of_cylinder_eq (M.cylinder_oriented.trans (h.trans (lineSurface_comp_snd hg _)))

/-- The evaluation underlies the oriented evaluation, as a submanifold. -/
theorem toSubmanifold_oriented_ev :
    ev.oriented.toSubmanifold = (Canon.Bord2.evaluation (1 : ℤˣ)).toSubmanifold :=
  curve_eq_of_orientation ev _ (orientation_tangentialFraming isRegularFunction_elbowFn)

/-- A folded evaluation underlies the oriented evaluation, as a submanifold. -/
theorem toSubmanifold_oriented_evFold (k : ℤˣ) :
    (evFold k).oriented.toSubmanifold = (Canon.Bord2.evaluation (1 : ℤˣ)).toSubmanifold :=
  curve_eq_of_orientation (evFold k) _ (FoldData.orientation_surface _)

/-- The coevaluation underlies the oriented coevaluation, as a submanifold. -/
theorem toSubmanifold_oriented_coev :
    coev.oriented.toSubmanifold = (Canon.Bord2.coevaluation (1 : ℤˣ)).toSubmanifold :=
  curve_eq_of_orientation coev _ (orientation_tangentialFraming isRegularFunction_neg_elbowFn)

/-- A folded coevaluation underlies the oriented coevaluation, as a submanifold. -/
theorem toSubmanifold_oriented_coevFold (k : ℤˣ) :
    (coevFold k).oriented.toSubmanifold = (Canon.Bord2.coevaluation (1 : ℤˣ)).toSubmanifold :=
  curve_eq_of_orientation (coevFold k) _ (FoldData.orientation_surface _)

/-- The evaluation has no closed component. -/
theorem reachesEnds_ev : ev.toSurface.ReachesEnds :=
  (tangentialFraming isRegularFunction_elbowFn).reachesEnds_of_antitone antitone_elbowFn

/-- The coevaluation has no closed component. -/
theorem reachesEnds_coev : coev.toSurface.ReachesEnds :=
  (tangentialFraming isRegularFunction_neg_elbowFn).reachesEnds_of_monotone antitone_elbowFn.neg

/-- A folded coevaluation has no closed component. -/
theorem reachesEnds_coevFold (k : ℤˣ) : (coevFold k).toSurface.ReachesEnds :=
  (foldBand isRegularFunction_neg_elbowFn k).reachesEnds_of_monotone antitone_elbowFn.neg

end FramedModel

end CobordismLow
