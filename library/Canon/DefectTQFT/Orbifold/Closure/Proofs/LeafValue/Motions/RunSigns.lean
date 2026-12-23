/-
The sides of a picture with straightened crossings against the profiles of the runs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunProfile
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunSlopes
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedCorners
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Straightened
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingRuns

/-!
# The sides against the profiles

A side leaves the room of its strand once, moving across to its side, and comes near no other
strand of its layer.  Where the profile rests under it, it is near its own strand or beyond all
strands, and there its own time has the sign of the run.  So for a small scale the sides between
strands climb, the one at the left rim falls and the one at the right rim turns once.

## Main results

* `FurtherProofs.Orbifold.StraightenedPicture.side_apart`: the other strands of the layer.
* `FurtherProofs.Orbifold.StraightenedPicture.eventually_climbs`: the inner sides.
* `FurtherProofs.Orbifold.StraightenedPicture.eventually_falls`: the left rim.
* `FurtherProofs.Orbifold.StraightenedPicture.eventually_turns`: the right rim.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open DefectTQFT.DualModel (abs_outward)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ}
  {E : Figure C} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

namespace StraightenedPicture

variable (P : StraightenedPicture E T sl R N coupon)

/-- The place across of a leg. -/
def across (x : RegionIndex g) (c : Bool) (j : Fin 4) (t : ℝ) : ℝ :=
  (P.leg x c j t).2.1

/-- The time of a leg on its sheet. -/
def sheet (x : RegionIndex g) (c : Bool) (j : Fin 4) (t : ℝ) : ℝ :=
  sheetTime c (P.leg x c j t).2.2

variable {P}

/-- A leg is smooth where it is in the band. -/
theorem smooth_of_band {x : RegionIndex g} {c : Bool} {j : Fin 4} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hT : P.sheet x c j t ∈ Icc P.p P.q) :
    ContDiffAt ℝ ∞ (P.leg x c j) t := by
  refine (P.leg_shows x c j t ⟨ht, ?_⟩).1
  obtain ⟨h₁, h₂⟩ := hT
  have := P.lev_pos
  have := P.lev_lt
  have := P.q_lt_fin
  cases c <;> simp only [sheet, sheetTime, outward, Bool.false_eq_true, if_false, if_true,
    mem_ofPred_eq, mem_Icc] at h₁ h₂ ⊢ <;> constructor <;> linarith

theorem contDiffAt_across {x : RegionIndex g} {c : Bool} {j : Fin 4} {t : ℝ}
    (h : ContDiffAt ℝ ∞ (P.leg x c j) t) :
    ContDiffAt ℝ ∞ (P.across x c j) t ∧ ContDiffAt ℝ ∞ (P.sheet x c j) t :=
  ⟨h.snd.fst, contDiffAt_const.mul (h.snd.snd.sub contDiffAt_const)⟩

/-- Up to the tip a side is in the room or outside it on its side, moving on. -/
theorem side_screen (x : RegionIndex g) (c out : Bool) {t : ℝ} (ht : t ∈ Icc 0 P.tip) :
    |P.across x c (outLeg x out) t - rayPlace (.inl x)| < P.room ∨
      P.room ≤ outward out * (P.across x c (outLeg x out) t - rayPlace (.inl x)) ∧
        0 < outward out * deriv (P.across x c (outLeg x out)) t := by
  have h := P.leg_across x c (outLeg x out) t ht
  have e := h.self_of_nhds
  simp only at e
  rw [show deriv (P.across x c (outLeg x out)) t =
    deriv (fun s => rayPlace (.inl x) + crossingAcross x P.G (P.twist x) (outLeg x out) s) t from
    h.deriv_eq, deriv_const_add, across, e, add_sub_cancel_left]
  exact ((P.shape x).side out t ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩).imp id fun h => ⟨h.1, h.2.1⟩

/-- An inner side keeps to its side all along. -/
theorem side_step {x : RegionIndex g} (c : Bool) {out : Bool} (hx : ¬ IsRim x out) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |P.across x c (outLeg x out) t - rayPlace (.inl x)| < P.room ∨
      P.room ≤ outward out * (P.across x c (outLeg x out) t - rayPlace (.inl x)) ∧
        0 < outward out * deriv (P.across x c (outLeg x out)) t := by
  rcases le_total t P.tip with h | h
  · exact P.side_screen x c out ⟨ht.1, h⟩
  · refine .inr ⟨?_, ?_⟩
    · have := P.side_own x c out t ⟨h, ht.2⟩
      simp only [across]
      linarith [P.room_pos]
    · rw [show deriv (P.across x c (outLeg x out)) t = (deriv (P.leg x c (outLeg x out)) t).2.1 from
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
          (P.leg_differentiable x c _ t ht).hasDerivAt).deriv]
      exact (P.side_across x c out hx t ⟨h, ht.2⟩).1

/-- **A side comes near no other strand of its layer.** -/
theorem side_apart (x : RegionIndex g) (c out : Bool) {x' : RegionIndex g}
    (hx' : layerOf x' = layerOf x) (hne : x' ≠ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    2 * P.room < |P.across x c (outLeg x out) t - rayPlace (.inl x')| := by
  rcases le_total P.tip t with h | h
  · exact (P.side_other x c out x' hx' hne t ⟨h, ht.2⟩).1
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s =>
      outward out * (P.across x c (outLeg x out) s - rayPlace (.inl x)) := ⟨_, rfl⟩
  have hsep := P.gap_sep (.inl x') (.inl x) (by simpa using hne)
  have hr := P.room_lt
  have h0 := P.room_pos
  -- no farther out than at the tip, unless in the room
  have hmax : -P.room < f t ∧ (P.room ≤ f t → f t ≤ f P.tip) := by
    refine ⟨?_, fun hft => ?_⟩
    · rw [hf]
      rcases P.side_screen x c out ⟨ht.1, h⟩ with h' | h'
      · have := abs_lt.1 h'
        cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;> linarith
      · linarith [h'.1]
    · rcases h.eq_or_lt with rfl | hlt
      · rfl
      have hd : ∀ s ∈ Icc t P.tip, DifferentiableAt ℝ (P.leg x c (outLeg x out)) s := fun s hs =>
        P.leg_differentiable x c _ s ⟨ht.1.trans hs.1, hs.2.trans P.tip_mem.2.le⟩
      have hc : ContinuousOn f (Icc t P.tip) := fun s hs => by
        rw [hf]
        exact (((hd s hs).continuousAt.snd.fst.sub continuousAt_const).const_mul
          _).continuousWithinAt
      refine (lt_of_deriv_pos_of_le hlt hc (fun s hs hfs => ?_) hft).le
      have hs' : s ∈ Icc 0 P.tip := ⟨ht.1.trans hs.1, hs.2⟩
      have hde : deriv f s = outward out * deriv (P.across x c (outLeg x out)) s := by
        rw [hf, deriv_const_mul_field, deriv_sub_const]
      rcases P.side_screen x c out hs' with h' | h'
      · exfalso
        rw [hf] at hfs
        refine h'.not_ge ?_
        exact hfs.trans ((le_abs_self _).trans (by rw [abs_mul, abs_outward, one_mul]))
      · rw [hde]
        exact h'.2
  have htip := P.side_other x c out x' hx' hne P.tip ⟨le_rfl, P.tip_mem.2.le⟩
  obtain ⟨hfar, hiff⟩ := htip
  have hown := P.side_own x c out P.tip ⟨le_rfl, P.tip_mem.2.le⟩
  simp only [hf] at hmax
  have hcase : rayPlace (.inl x) < rayPlace (.inl x') ∨ rayPlace (.inl x') < rayPlace (.inl x) :=
    (rayPlace_injective.ne (show (Sum.inl x : RegionStrand g) ≠ .inl x' by
      simpa using Ne.symm hne)).lt_or_gt
  rw [lt_abs] at hfar hsep ⊢
  simp only [across] at hfar hiff hown hmax ⊢
  obtain ⟨hlow, hup⟩ := hmax
  rcases lt_or_ge (outward out * ((P.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x))) P.room
    with hsm | hbig
  · cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at * <;>
      rcases hsep with h' | h' <;> first | (left; linarith) | (right; linarith)
  · have hle := hup hbig
    rcases hcase with hlt | hgt
    · have htipl := hiff.2 hlt
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at * <;>
        rcases hfar with h' | h' <;> rcases hsep with h'' | h'' <;>
          first | (left; linarith) | (right; linarith)
    · have htipl : rayPlace (.inl x') ≤ (P.leg x c (outLeg x out) P.tip).2.1 :=
        not_lt.1 fun h => hgt.not_gt (hiff.1 h)
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at * <;>
        rcases hfar with h' | h' <;> rcases hsep with h'' | h'' <;>
          (left; linarith)

/-- **About its strand the time of a side has the sign of its side.** -/
theorem side_sign (x : RegionIndex g) (c out : Bool) {t : ℝ} (ht : t ∈ Icc 0 P.tip)
    (hU : |P.across x c (outLeg x out) t - rayPlace (.inl x)| ≤ 2 * P.room) :
    0 < outward out * deriv (P.sheet x c (outLeg x out)) t := by
  have e := (P.leg_across x c (outLeg x out) t ht).self_of_nhds
  simp only at e
  rw [across, e, add_sub_cancel_left] at hU
  obtain ⟨hS, hev⟩ := P.leg_level x c (outLeg x out) t ht hU
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  have hst := ((P.shape x).straight _ (isBent_out x out) t ht' hU).2
  rw [(outward_twistCorner x).1 out] at hst
  have hdS : DifferentiableAt ℝ
      (crossingLevel x P.G (P.twist x) P.K (outLeg x out)) t :=
    differentiableAt_of_deriv_ne_zero (fun h => by simp [h] at hst)
  rw [show deriv (P.sheet x c (outLeg x out)) t =
    deriv (fun s => P.level c (crossingLevel x P.G (P.twist x) P.K (outLeg x out) s)) t from
    hev.deriv_eq, show deriv (fun s => P.level c
      (crossingLevel x P.G (P.twist x) P.K (outLeg x out) s)) t = _ from
    (((P.level_smooth c _ hS).differentiableAt (by simp)).hasDerivAt.comp t hdS.hasDerivAt).deriv]
  nlinarith [P.level_deriv c _ hS]

variable {B start first last top stop : ℝ} {φ : Fin 2 → ℝ → ℝ}
  (hp : IsRunProfile g P.room P.gap B start first last top stop φ)

include hp

/-- An inner side runs between the first and the last place. -/
theorem inner_range {x : RegionIndex g} (c : Bool) {out : Bool} (hx : ¬ IsRim x out) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : P.across x c (outLeg x out) t ∈ Ioo first last := by
  obtain ⟨x', l, -, hl, -, hpos, -⟩ := exists_neighbour hx
  have hne : x' ≠ x := fun h => by simp [h] at hpos
  have h₁ := hp.first_lt (.inl x)
  have h₂ := hp.lt_last (.inl x)
  have h₁' := hp.first_lt (.inl x')
  have h₂' := hp.lt_last (.inl x')
  have hr := P.room_lt
  have hr0 := P.room_pos
  rcases P.side_step c hx ht with h | ⟨h, -⟩
  · obtain ⟨a, b⟩ := abs_lt.1 h
    exact ⟨by linarith, by linarith⟩
  · rcases le_total P.tip t with htt | htt
    · have hiff := (P.side_other x c out x' hl hne t ⟨htt, ht.2⟩).2
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true, across] at h hpos ⊢
      · have : rayPlace (.inl x') ≤ (P.leg x c (outLeg x false) t).2.1 :=
          not_lt.1 fun h' => by linarith [hiff.1 h']
        exact ⟨by linarith, by linarith⟩
      · have := hiff.2 (by linarith)
        exact ⟨by linarith, by linarith⟩
    · -- the side is apart from its neighbour, so it does not pass it
      have hall : ∀ s ∈ Icc t P.tip, P.across x c (outLeg x out) s ≠ rayPlace (.inl x') :=
        fun s hs e => by
          have := P.side_apart x c out hl hne (t := s)
            ⟨ht.1.trans hs.1, hs.2.trans P.tip_mem.2.le⟩
          rw [e, sub_self, abs_zero] at this
          linarith
      have hiff := (P.side_other x c out x' hl hne P.tip ⟨le_rfl, P.tip_mem.2.le⟩).2
      have hc : ContinuousOn (P.across x c (outLeg x out)) (Icc t P.tip) := fun s hs =>
        (P.leg_differentiable x c _ s
          ⟨ht.1.trans hs.1, hs.2.trans P.tip_mem.2.le⟩).continuousAt.snd.fst.continuousWithinAt
      cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h hpos
      · have htip : rayPlace (.inl x') ≤ P.across x c (outLeg x false) P.tip :=
          not_lt.1 fun h' => by linarith [hiff.1 h']
        have : rayPlace (.inl x') < P.across x c (outLeg x false) t := not_le.1 fun h' => by
          obtain ⟨s, hs, e⟩ := intermediate_value_Icc htt hc ⟨h', htip⟩
          exact hall s hs e
        exact ⟨by linarith, by linarith⟩
      · have htip := hiff.2 (by linarith : rayPlace (.inl x) < rayPlace (.inl x'))
        have : P.across x c (outLeg x true) t < rayPlace (.inl x') := not_le.1 fun h' => by
          obtain ⟨s, hs, e⟩ := intermediate_value_Icc' htt hc ⟨htip.le, h'⟩
          exact hall s hs e
        exact ⟨by linarith, by linarith⟩

/-- Beyond the tip a rim is beyond the profile. -/
theorem rim_beyond {x : RegionIndex g} (c : Bool) {out : Bool} (hx : IsRim x out) {t : ℝ}
    (ht : t ∈ Icc P.tip 1) :
    if out then stop < P.across x c (outLeg x out) t
      else P.across x c (outLeg x out) t < start := by
  obtain ⟨s₀, hs₀⟩ := hp.attained
  have h := (P.side_rim x c out hx t ht).2 s₀
  rw [hs₀] at h
  obtain ⟨h₁, h₂⟩ := hp.inside
  cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true, across] at h ⊢ <;>
    linarith

/-- **What a side with a flat profile under it does**, before the top of the runs. -/
theorem flat_cases (x : RegionIndex g) (c out : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hstep : |P.across x c (outLeg x out) t - rayPlace (.inl x)| < P.room ∨
      P.room ≤ outward out * (P.across x c (outLeg x out) t - rayPlace (.inl x)) ∧
        0 < outward out * deriv (P.across x c (outLeg x out)) t)
    (hu : P.across x c (outLeg x out) t < top) :
    0 ≤ outward out * (deriv (φ (layerOf x)) (P.across x c (outLeg x out) t) *
      deriv (P.across x c (outLeg x out)) t) ∧
    (deriv (φ (layerOf x)) (P.across x c (outLeg x out) t) *
        deriv (P.across x c (outLeg x out)) t = 0 →
      |P.across x c (outLeg x out) t - rayPlace (.inl x)| < 2 * P.room ∨
        P.across x c (outLeg x out) t ≤ start) := by
  have hr := P.room_pos
  rcases hstep with h | ⟨h, hd⟩
  · rw [hp.flat x _ (by linarith)]
    exact ⟨by simp, fun _ => .inl (by linarith)⟩
  refine ⟨by linarith [mul_nonneg (hp.nonneg (layerOf x) _ hu.le) hd.le], fun h0 => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨hfar, hs⟩ := hn
  rcases mul_eq_zero.1 h0 with h' | h'
  · refine (hp.climbs (layerOf x) _ ⟨hs, hu⟩ fun x' hx' => ?_).ne' h'
    by_cases hxx : x' = x
    · exact hxx ▸ hfar
    · exact (P.side_apart x c out hx' hxx ht).le
  · simp [h'] at hd

/-- **An inner side climbs** for a small scale. -/
theorem eventually_climbs {x : RegionIndex g} (c : Bool) {out : Bool} (hx : ¬ IsRim x out) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      0 < outward out * deriv (fun s => (P.q - P.p) / 10 *
        φ (layerOf x) (P.across x c (outLeg x out) s) + ε * P.sheet x c (outLeg x out) s) t := by
  have hband : ∀ t ∈ Icc (0 : ℝ) 1, P.sheet x c (outLeg x out) t ∈ Icc P.p P.q := fun t ht => by
    rcases le_total t P.tip with h | h
    · exact Ioo_subset_Icc_self
        (P.middle_band x c _ ((leg_ne x).2.1 out).2 t ⟨ht.1, h⟩)
    · exact (P.side_across x c out hx t ⟨h, ht.2⟩).2
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (P.across x c (outLeg x out)) t ∧
      ContDiffAt ℝ ∞ (P.sheet x c (outLeg x out)) t := fun t ht =>
    contDiffAt_across (smooth_of_band ht (hband t ht))
  have hA : 0 < (P.q - P.p) / 10 := by linarith [P.p_lt]
  refine eventually_rise_add isCompact_Icc (hp.smooth _) (fun t ht => (hs t ht).1)
    (fun t ht => (hs t ht).2) (fun t ht => ?_) fun t ht h0 => ?_
  · have := (flat_cases hp x c out ht (P.side_step c hx ht)
      ((inner_range hp c hx ht).2.trans hp.last_lt)).1
    nlinarith
  · have hh := (flat_cases hp x c out ht (P.side_step c hx ht)
      ((inner_range hp c hx ht).2.trans hp.last_lt)).2 (by
        simpa [hA.ne', mul_assoc, show outward out ≠ 0 by cases out <;> simp [outward]] using h0)
    rcases hh with h | h
    · refine P.side_sign x c out ⟨ht.1, not_lt.1 fun hlt => ?_⟩ h.le
      have := P.side_own x c out t ⟨hlt.le, ht.2⟩
      exact h.not_ge (this.le.trans ((le_abs_self _).trans (by
        rw [abs_mul, abs_outward, one_mul]
        exact le_rfl)))
    · linarith [(inner_range hp c hx ht).1, hp.start_lt]

/-- **The left rim falls** up to the tip for a small scale. -/
theorem eventually_falls (x : RegionIndex g) (c : Bool) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 P.tip,
      deriv (fun s => (P.q - P.p) / 10 * φ (layerOf x) (P.across x c (outLeg x false) s) +
        ε * P.sheet x c (outLeg x false) s) t < 0 := by
  have htip : ∀ t ∈ Icc 0 P.tip, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  have hA : 0 < (P.q - P.p) / 10 := by linarith [P.p_lt]
  have hu : ∀ t ∈ Icc 0 P.tip, P.across x c (outLeg x false) t < top := fun t ht => by
    have := hp.lt_last (.inl x)
    have := hp.last_lt
    have := P.room_lt
    have := P.room_pos
    rcases P.side_screen x c false ht with h | ⟨h, -⟩
    · linarith [(abs_lt.1 h).2]
    · simp only [outward, Bool.false_eq_true, if_false] at h
      linarith
  refine (eventually_rise_add (σ := -1) (A := (P.q - P.p) / 10) isCompact_Icc (hp.smooth _)
    (fun t ht => (contDiffAt_across (P.leg_smooth x c _ t ht)).1)
    (fun t ht => (contDiffAt_across (P.leg_smooth x c _ t ht)).2) (fun t ht => ?_)
    fun t ht h0 => ?_).mono fun ε hε t ht => by linarith [hε t ht]
  · have h := (flat_cases hp x c false (htip t ht) (P.side_screen x c false ht) (hu t ht)).1
    simp only [outward, Bool.false_eq_true, if_false] at h
    nlinarith
  · have h := (flat_cases hp x c false (htip t ht) (P.side_screen x c false ht) (hu t ht)).2 (by
      simpa [hA.ne', mul_assoc] using h0)
    rcases h with h | h
    · simpa [outward] using P.side_sign x c false ht h.le
    · have hcl := hp.clear _ (.inl (h.trans hp.start_lt.le))
      have hw := hcl x
      have hfall := P.side_fall x c false t ht (by
        have e := (P.leg_across x c (outLeg x false) t ht).self_of_nhds
        simp only at e
        rw [across, e, add_sub_cancel_left] at hw
        linarith [P.room_pos]) hcl
      simp only [neg_one_mul, neg_pos] at hfall ⊢
      exact hfall

/-- **The right rim turns once** for a small scale. -/
theorem eventually_turns {x : RegionIndex g} (c : Bool) (hx : IsRim x true)
    (hstart : |P.across x c (outLeg x true) 0 - rayPlace (.inl x)| < P.room) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ t₀ ∈ Ioo 0 P.tip,
      last < P.across x c (outLeg x true) t₀ ∧
      (∀ t ∈ Ico 0 t₀, 0 < deriv (fun s => (P.q - P.p) / 10 *
        φ (layerOf x) (P.across x c (outLeg x true) s) + ε * P.sheet x c (outLeg x true) s) t) ∧
      (∀ t ∈ Ioc t₀ P.tip, deriv (fun s => (P.q - P.p) / 10 *
        φ (layerOf x) (P.across x c (outLeg x true) s) + ε * P.sheet x c (outLeg x true) s) t < 0) ∧
      iteratedDeriv 2 (fun s => (P.q - P.p) / 10 *
        φ (layerOf x) (P.across x c (outLeg x true) s) + ε * P.sheet x c (outLeg x true) s) t₀ ≠ 0 ∧
      ∀ t ∈ Icc 0 t₀, P.across x c (outLeg x true) t = last →
        (P.q - P.p) / 10 * φ (layerOf x) (P.across x c (outLeg x true) P.tip) +
            ε * P.sheet x c (outLeg x true) P.tip <
          (P.q - P.p) / 10 * φ (layerOf x) (P.across x c (outLeg x true) t) +
            ε * P.sheet x c (outLeg x true) t := by
  have htip : ∀ t ∈ Icc 0 P.tip, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨ht.1, ht.2.trans P.tip_mem.2.le⟩
  have hr := P.room_lt
  have hr0 := P.room_pos
  have hsr := rim_beyond hp c hx (t := P.tip) ⟨le_rfl, P.tip_mem.2.le⟩
  rw [if_pos rfl] at hsr
  have hlr := hp.lt_last (.inl x)
  refine eventually_rimTurn (by linarith [P.p_lt]) (by linarith [P.tip_mem.1]) (hp.smooth _)
    hp.last_lt hp.top_lt (fun t ht => (contDiffAt_across (P.leg_smooth x c _ t ht)).1)
    (fun t ht => (contDiffAt_across (P.leg_smooth x c _ t ht)).2)
    (by linarith [(abs_lt.1 hstart).2]) hsr (fun t ht hl => ?_) (fun t ht hb => ?_)
    (fun v hv => ?_) (hp.turn _).1 (hp.turn _).2 (hp.down _) (hp.beyond _) (hp.low _)
    fun t ht hh => ?_
  · rcases P.side_screen x c true ht with h | ⟨-, h⟩
    · linarith [(abs_lt.1 h).2]
    · simpa [outward] using h
  · obtain ⟨h₁, h₂⟩ := flat_cases hp x c true (htip t ht) (P.side_screen x c true ht) hb
    simp only [outward, if_true, one_mul] at h₁
    refine ⟨h₁, fun h0 => ?_⟩
    rcases h₂ h0 with h | h
    · simpa [outward] using P.side_sign x c true ht h.le
    · exfalso
      have := hp.first_lt (.inl x)
      have := hp.start_lt
      rcases P.side_screen x c true ht with h' | ⟨h', -⟩
      · linarith [(abs_lt.1 h').1]
      · simp only [outward, if_true, one_mul] at h'
        linarith
  · refine hp.climbs _ v ⟨?_, hv.2⟩ fun x' _ => ?_
    · linarith [hv.1, hp.first_lt (.inl x), hp.start_lt]
    · linarith [hp.clear v (.inr hv.1) x', P.room_pos]
  · have hcl := hp.clear _ (.inr ((hp.last_lt.trans hp.top_lt).le.trans hh))
    have hw := hcl x
    have e := (P.leg_across x c (outLeg x true) t ht).self_of_nhds
    simp only at e
    rw [across, e, add_sub_cancel_left] at hw
    exact P.side_fall x c true t ht (by linarith) hcl

end StraightenedPicture

end FurtherProofs.Orbifold

end
