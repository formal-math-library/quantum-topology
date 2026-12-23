/-
The lifted tetrahedra are regular in the book.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensPush

/-!
# The tetrahedra of the pushed book are regular in the book

Read in the book, a lifted tetrahedron is a local diffeomorphism along its figure with the sign
of the old one: off the rays it is the old one, along a ray it is the coordinates about the
strand after a change of the time with positive speed.  Where two faces stay glued nothing has
moved, so the two lifted tetrahedra together are the old ones.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.eventually_lift_glued`: at a glued face.
* `FieldTheoryResults.Orbifold.IsLensFamily.isLocalDiffeomorphAt_lift`: along the figures, with the signs.
* `FieldTheoryResults.Orbifold.IsLensFamily.isLocalDiffeomorphAt_sew_lift`: across the glued faces.
-/

open Set Function Filter Topology RibbonGraphB
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord rowTable slots monodromy_bookWord after)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart IsStraightening slope simplexPoint)
open DefectTQFT.TetraSystem (inward faceWeights)
open Canon.HandlebodyProfile (edge)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold.IsLensFamily

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
  {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h) {c : ℝ} (hc : 0 < c)
  (hcF : ((bookFlips w).length : ℝ) * c + MoveBall.rate ≤ 1 / 2)
  (hzero : ∀ s, c ≤ s → χ s = 0)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
  {e : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S e τ r)
  {hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))}
  {ℓ : Fin (bookFlips w).length → C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap e ℓ)
include hΦ

include H hc hcF hzero hT hℓ in
/-- **At a face that stays glued nothing has moved**, along the whole ray. -/
theorem eventually_lift_glued {x y : Fin (bookFlips w).length × Fin 4}
    (hxy : cutMate (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)) ℓ x =
      some y) {s : ℝ} (hs : s ∈ Icc 0 (r x)) :
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s),
      (ℓ x.1 (simplexPoint (inward x.2 z.1 z.2.1 z.2.2)) : V.carrier) =
        e (((heightLayering hh).system P.isBookMap_bookMap).chart x.1
          (inward x.2 z.1 z.2.1 z.2.2)) := by
  obtain ⟨hW, hW', hI⟩ := window_mem hcF x
  have hc2 : c ≤ 1 / 2 := by linarith [hW.1.trans hW.2]
  have hno := mt (hℓ.cutMate_eq_none_iff P.isBookMap_bookMap hT (fun i => hΦ.height_pos_or i) x
    Layering.barycenter_pos).2 (fun h₀ => Option.some_ne_none y (hxy.symm.trans h₀))
  have hρ₀ : ∀ p, 0 ≤ ρ p := fun p => (H.height_mem p).1
  have hsmall : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), |z.1| < 1 / 6 ∧ |z.2.1| < 1 / 6 :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  filter_upwards [hΦ.eventually_lift_face H hc hcF hzero hT hℓ x hs, hT.face x s hs,
    hT.time_mem x s hs, mem_nhdsWithin_of_mem_nhds hsmall] with z hnew hold hz ⟨hu, hv⟩
  set q : stdSimplex ℝ (Fin 3) := ⟨_, TetraSystem.faceWeights_mem hu hv⟩
  rw [hnew q rfl, hold q rfl]
  have hFl : ((heightLayering hh).flips : ℝ) = (bookFlips w).length := rfl
  rw [hFl] at hz
  refine congrArg (fun u => P.bookMap (faceTri (heightLayering hh) x q,
    projIcc 0 1 zero_le_one u)) ?_
  simp only [pushTime, lensTime_eq_sum hc2 hzero]
  have hgoal : ∀ {A B : ℝ}, A = 0 → B = 0 → τ x z + A - B = τ x z := by
    rintro _ _ rfl rfl; ring
  cases hup : (heightLayering hh).isUpperFace x <;> simp only [hup, cond_false, cond_true] at hz
  · refine hgoal ?_ (by rw [hzero (1 - τ x z) (by linarith [hz.2, hW'.2]), mul_zero])
    rcases lowerFace_first_or_le _ hT.level_mem hup with ⟨h₀, -⟩ | hl
    · rw [(hρ₀ _).antisymm' (not_lt.1 fun hp => hno (Or.inl ⟨h₀, hp⟩)), zero_mul]
    · rw [hzero (τ x z) ((hI hl).1.trans hz.1), mul_zero]
  · refine hgoal (by rw [hzero (τ x z) (hW.1.trans hz.1), mul_zero]) ?_
    rcases upperFace_last_or_le _ hT.level_mem hup with ⟨h₁, -⟩ | hl
    · rw [(hρ₀ _).antisymm' (not_lt.1 fun hp => hno (Or.inr ⟨h₁, hp⟩)), zero_mul]
    · rw [hzero (1 - τ x z) (by linarith [(hI hl).2, hz.2]), mul_zero]

variable (hχ : ContDiff ℝ ∞ χ) (hκh : κ * Real.sqrt edge < h)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ε : Fin (bookFlips w).length → ℝ}
  (hS : ∀ k, IsStraightening (slope ((bookSchedule w).ratios k)) (ε k) (S k))

omit hΦ in
include hc hcF hT hB hS in
/-- Between a face and its window the coordinates about the strand of the face are a chart. -/
theorem isLocalDiffeomorphAt_lane (x : Fin (bookFlips w).length × Fin 4) {θ : ℝ}
    (hθ : θ ∈ bif (heightLayering hh).isUpperFace x
      then Icc (((x.1 : ℕ) + 1 / 2 - MoveBall.rate) / (bookFlips w).length)
        ((heightLayering hh).faceLevel x)
      else Icc ((heightLayering hh).faceLevel x)
        (((x.1 : ℕ) + 1 / 2 + MoveBall.rate) / (bookFlips w).length)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (bookChart P.quot (bookWord w) (bookSchedule w).time ∘
        Cell.laneMap (centres (bookWord w) ∘ (bookSchedule w).time)
          (Cell.faceCorners (bookFlips w)[x.1.1] x.2)) ((0 : ℝ), (0 : ℝ), θ) := by
  have hD := P.isDrawn_system_map (he := by rw [hB, image_empty]) hB hS hh hT
  have hlo : (heightLayering hh).isUpperFace x = false →
      θ ∈ Icc ((heightLayering hh).faceLevel x)
        (((x.1 : ℕ) + 1 / 2 + MoveBall.rate) / (bookFlips w).length) := fun h => by
    simpa only [h, cond_false] using hθ
  have hup : (heightLayering hh).isUpperFace x = true →
      θ ∈ Icc (((x.1 : ℕ) + 1 / 2 - MoveBall.rate) / (bookFlips w).length)
        ((heightLayering hh).faceLevel x) := fun h => by
    simpa only [h, cond_true] using hθ
  obtain ⟨k, j⟩ := x
  have hvalid : ∀ m : Fin (bookFlips w).length,
      (bookFlips w)[m.1].Valid (after (rowTable n) ((bookFlips w).take m.1)) :=
    fun m => (bookSchedule w).valid m.isLt
  obtain ⟨hW, hW', -⟩ := window_mem hcF (k, j)
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hr : MoveBall.rate ≤ 1 / 10 := by norm_num [MoveBall.rate]
  have hl := (heightLayering hh).faceLevel_mem (k, j)
  rcases eq_lowerFace_or_eq_upperFace (bookFlips w)[k.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hb := hlo ((heightLayering hh).isUpperFace_lowerFace k b)
    obtain ⟨m, hm, hspan, htab, -⟩ := Cell.exists_table_lower (idx' := Equiv.refl _)
      hD.level_mem hD.level_next hvalid k b hb.1 (by
        show ((bookFlips w).length : ℝ) * _ ≤ (k.1 : ℝ) + 3 / 5
        linarith [(le_div_iff₀ hF).1 hb.2])
    have h := (Cell.isLocalDiffeomorphAt_bookChart_lane P (monodromy_bookWord w) (bookSchedule w)
      (hm.trans k.isLt.le) ((bookFlips w)[k.1].pair b)
      (t := θ) ⟨hl.1.trans hb.1, by linarith [hb.2, hW'.2]⟩ hspan).2
    rw [show after (rowTable n) ((bookFlips w).take m) ((bookFlips w)[k.1].pair b) =
      (bookFlips w)[k.1].lower b from htab] at h
    exact h
  · have hb := hup ((heightLayering hh).isUpperFace_upperFace k b)
    obtain ⟨m, -, hm, hspan, htab, -⟩ := Cell.exists_table_upper (idx' := Equiv.refl _)
      hD.level_mem hD.level_next hvalid k b hb.2 (by
        show (k.1 : ℝ) + 2 / 5 ≤ ((bookFlips w).length : ℝ) * _
        linarith [(div_le_iff₀ hF).1 hb.1])
    have h := (Cell.isLocalDiffeomorphAt_bookChart_lane P (monodromy_bookWord w) (bookSchedule w)
      hm ((bookFlips w)[k.1].pair b)
      (t := θ) ⟨by linarith [hb.1, hW.1], hb.2.trans hl.2⟩ hspan).2
    rw [show after (rowTable n) ((bookFlips w).take m) ((bookFlips w)[k.1].pair b) =
      (bookFlips w)[k.1].upper b from htab] at h
    exact h

include H hc hcF hzero hT hℓ hχ hκh hB hS in
/-- Along a ray a lifted tetrahedron is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_lift_ray (x : Fin (bookFlips w).length × Fin 4) {s : ℝ}
    (hs : s ∈ Ioc 0 (r x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun p => (ℓ x.1 (simplexPoint p) : V.carrier)) (inward x.2 0 0 s) := by
  set μ := fun p : page n => pageMonodromy w ((bookSchedule w).isotopy (1, p))
  set cen := centres (bookWord w) ∘ (bookSchedule w).time
  set Ψ := bookChart P.quot (bookWord w) (bookSchedule w).time
  set p₀ := faceTri (heightLayering hh) x stdSimplex.barycenter
  have hs' := Ioc_subset_Icc_self hs
  have hc2 : c ≤ 1 / 2 := by
    obtain ⟨hW, -, -⟩ := window_mem hcF x
    linarith [hW.1.trans hW.2]
  have hmem := Cell.faceLevel_mem_span (bookSchedule w) (Stages.isCovering_bookFlips w)
    (fun _ => (congrFun (Stages.pageMonodromy_bookWord w) _).symm)
    (Stages.bookFlips_closing w) hh hT.level_mem
  -- the change of the time
  set θ := pushTime (heightLayering hh) ρ χ τ x with hθdef
  have hθ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ), s), ContDiffAt ℝ ∞ θ z :=
    (hT.contDiffAt_time x s hs').mono fun z hz =>
      (contDiff_lensTime hc2 hzero hχ p₀).contDiffAt.comp z hz
  have hθd : fderiv ℝ θ ((0 : ℝ), (0 : ℝ), s) (0, 0, 1) ≠ 0 := by
    have h₁ := ((contDiff_lensTime (ρ := ρ) (μ := μ) hc2 hzero hχ p₀).differentiable (by simp)
      (τ x (0, 0, s))).hasDerivAt
    have h₂ := ((hT.contDiffAt_time x s hs').self_of_nhds.differentiableAt
      (by simp)).hasFDerivAt
    rw [show fderiv ℝ θ ((0 : ℝ), (0 : ℝ), s) = _ from
      (h₁.comp_hasFDerivAt ((0 : ℝ), (0 : ℝ), s) h₂).fderiv]
    simp only [smul_apply, smul_eq_mul]
    exact mul_ne_zero (deriv_lensTime_pos H hc2 hzero hχ ((hΦ.height_le _).trans_lt hκh)
      ((hΦ.height_le _).trans_lt hκh) _).ne' (right_ne_zero_of_mul (hT.deriv_time x s hs').ne')
  -- the value
  have hn : {z : ℝ × ℝ × ℝ | 0 ≤ z.2.2} ∈ 𝓝 ((0 : ℝ), (0 : ℝ), s) :=
    Filter.mem_of_superset ((isOpen_lt continuous_const
      (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2)).mem_nhds hs.1)
      fun z (hz : 0 < z.2.2) => hz.le
  have hbetween := time_mem_between H hcF hzero hT p₀ x hs'
  have hval := hΦ.eventually_lift_face H hc hcF hzero hT hℓ x hs'
  rw [nhdsWithin_eq_nhds.2 hn] at hval hbetween
  have hsmall : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, 0, s), |z.1| + |z.2.1| < 1 / 6 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  have heq : (fun p => (ℓ x.1 (simplexPoint p) : V.carrier)) ∘ TetraSystem.faceDiffeo x.2
      =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ), s)]
      (Ψ ∘ Cell.laneMap cen (Cell.faceCorners (bookFlips w)[x.1.1] x.2)) ∘
        fun z => (z.1, z.2.1, θ z) := by
    filter_upwards [hval, hbetween, hsmall] with z hz hb huv
    have hu : |z.1| < 1 / 6 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) huv
    have hv : |z.2.1| < 1 / 6 := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) huv
    have hpos : ∀ m, 0 < (⟨_, TetraSystem.faceWeights_mem hu hv⟩ : stdSimplex ℝ (Fin 3)) m :=
      fun m => by
        show 0 < faceWeights z.1 z.2.1 m
        fin_cases m <;> simp [faceWeights] <;>
          linarith [neg_abs_le z.1, neg_abs_le z.2.1, le_abs_self z.1, le_abs_self z.2.1]
    exact (hz ⟨_, TetraSystem.faceWeights_mem hu hv⟩ rfl).trans
      (Cell.bookMap_face P (bookSchedule w) (Stages.isCovering_bookFlips w)
        (fun _ => (congrFun (Stages.pageMonodromy_bookWord w) _).symm)
        (Stages.bookFlips_closing w) hh (monodromy_bookWord w) (fun _ _ => rfl) hmem x.1 x.2
        ⟨_, TetraSystem.faceWeights_mem hu hv⟩ rfl hpos hb)
  -- the strand at the new time
  have hlane := isLocalDiffeomorphAt_lane hc hcF hT hB hS x (θ := θ (0, 0, s))
    hbetween.self_of_nhds
  have hface := (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier
    (Cell.isLocalDiffeomorphAt_retime hθ hθd) hlane).congr_of_eventuallyEq heq
  have hinv := (TetraSystem.faceDiffeo x.2).symm.isLocalDiffeomorph
    (TetraSystem.faceDiffeo x.2 ((0 : ℝ), (0 : ℝ), s))
  have h := IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier hinv
    (g := (fun p => (ℓ x.1 (simplexPoint p) : V.carrier)) ∘ TetraSystem.faceDiffeo x.2)
    (by rw [Diffeomorph.symm_apply_apply]; exact hface)
  rw [comp_assoc, show (TetraSystem.faceDiffeo x.2 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ∘
    (TetraSystem.faceDiffeo x.2).symm = id from
      funext (TetraSystem.faceDiffeo x.2).apply_symm_apply, comp_id] at h
  exact h

include H hc hcF hzero hT hℓ hχ hκh hB hS in
/-- **Along its figure a lifted tetrahedron is a local diffeomorphism with the sign of the old
one.** -/
theorem isLocalDiffeomorphAt_lift (k : Fin (bookFlips w).length) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (fun x => (ℓ k (simplexPoint x) : V.carrier)) p ∧
      (if ((heightLayering hh).system P.isBookMap_bookMap).positive k
        then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          V.orientation (fun x => (ℓ k (simplexPoint x) : V.carrier)) p := by
  set he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    by rw [hB, image_empty]
  have hold := (P.isRegular_system_map (he := he) hB hS hh hT).chart_regular k
  have hmid : ∀ q ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
      (∀ j, ∀ s ∈ Ioc 0 (r (k, j)), q ≠ inward j 0 0 s) →
        (fun x => (ℓ k (simplexPoint x) : V.carrier)) =ᶠ[𝓝 q]
          ((P.system hh hB).map e he).chart k := fun q hq hne => by
    filter_upwards [eventually_lift_middle H hcF hzero hT hℓ hS k hq hne] with x hx
    refine hx.trans (((P.system hh hB).chart_map e he k x).trans (congrArg e ?_)).symm
    exact TetraSystem.chart_map ((heightLayering hh).system P.isBookMap_bookMap)
      (Homeomorph.refl _) _ k x
  have hall : ∀ q ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (fun x => (ℓ k (simplexPoint x) : V.carrier)) q := fun q hq => by
    by_cases h : ∀ j, ∀ s ∈ Ioc 0 (r (k, j)), q ≠ inward j 0 0 s
    · exact (hold q hq).1.congr_of_eventuallyEq (hmid q hq h)
    push Not at h
    obtain ⟨j, s, hs, rfl⟩ := h
    exact hΦ.isLocalDiffeomorphAt_lift_ray H hc hcF hzero hT hℓ hχ hκh hB hS (k, j) hs
  refine ⟨hall p hp, ?_⟩
  have hcen : DualModel.square (1 / 2, 1 / 2) ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 :=
    Or.inl ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, rfl⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) Cell.isPreconnected_piece hall hcen ?_ hp
  refine (hold _ hcen).2.congr_of_eventuallyEq (hmid _ hcen fun j s hs e => ?_).symm
  have hz := congrArg (fun q => DualModel.bary q j) e
  rw [← TetraSystem.faceDiffeo_apply j (0, 0, s), TetraSystem.bary_faceDiffeo_self] at hz
  have h4 : DualModel.bary (DualModel.square (1 / 2, 1 / 2)) j = 1 / 4 := by
    fin_cases j <;> norm_num [DualModel.square, DualModel.bary]
  replace hz : DualModel.bary (DualModel.square (1 / 2, 1 / 2)) j = s / 4 := hz
  have hr : r (k, j) ≤ 17 / 200 := (hT.reach (k, j)).2
  linarith [hs.2, h4.symm.trans hz]

include H hc hcF hzero hT hℓ hB hS in
/-- **Across a glued face the two lifted tetrahedra are one smooth map.** -/
theorem isLocalDiffeomorphAt_sew_lift {x y : Fin (bookFlips w).length × Fin 4}
    (hxy : cutMate (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)) ℓ x =
      some y) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun z => ((hℓ.lensSystem P.isBookMap_bookMap hT fun i => hΦ.height_pos_or i).sew x y z :
        V.carrier)) 0 := by
  set T₁ := hℓ.lensSystem P.isBookMap_bookMap hT fun i => hΦ.height_pos_or i
  have hyx := T₁.mate_symm x y hxy
  set he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    by rw [hB, image_empty]
  refine ((P.isRegular_system_map (he := he) hB hS hh hT).sew_regular x y
    (cutMate_eq_some_iff.1 hxy).1).congr_of_eventuallyEq ?_
  have hneg : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, -z.2.2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have ha := eventually_nhdsWithin_iff.1
    (hΦ.eventually_lift_glued H hc hcF hzero hT hℓ hxy (s := 0) ⟨le_rfl, (hT.reach x).1.le⟩)
  have hb := eventually_nhdsWithin_iff.1
    (hΦ.eventually_lift_glued H hc hcF hzero hT hℓ hyx (s := 0) ⟨le_rfl, (hT.reach y).1.le⟩)
  have hchart : ∀ k p, (T₁.chart k p : V.carrier) = (ℓ k (simplexPoint p) : V.carrier) :=
    fun k p => congrArg Subtype.val (Cell.chart_eq_cell T₁ k p)
  have hchart₀ : ∀ k p, ((P.system hh hB).map e he).chart k p =
      e (((heightLayering hh).system P.isBookMap_bookMap).chart k p) := fun k p =>
    ((P.system hh hB).chart_map e he k p).trans (congrArg e
      (TetraSystem.chart_map ((heightLayering hh).system P.isBookMap_bookMap)
        (Homeomorph.refl _) _ k p))
  filter_upwards [hneg.eventually ha, hb] with z hza hzb
  simp only [TetraSystem.sew]
  split_ifs with h
  · rw [hchart, hchart₀]
    exact hza (show (0 : ℝ) ≤ -z.2.2 from neg_nonneg.2 h)
  · rw [hchart, hchart₀]
    exact hzb (le_of_not_ge h)

end FieldTheoryResults.Orbifold.IsLensFamily

end
