/-
The sheets of the standard covering over the ball under a tube.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.BallMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The sheets over the balls under the tubes

A turned tube of good radius is embedded up to its period.  Over its ball the preimage under the
standard covering is the tube, which takes two sheets, and one further sheet: the part outside
the tube is open, as the tube is proper over the ball, and has one point in every fibre.

## Main results

* `BranchedCover.LiftedLink.Tubes.IsGoodRadius.sphereTube_eq_imp`
* `BranchedCover.LiftedLink.Tubes.IsGoodRadius.exists_sheet`
-/

open Metric Set Function Topology
open scoped ComplexConjugate

noncomputable section

namespace BranchedCover

/-- The cosine bounds the imaginary part. -/
theorem abs_im_le_norm_cos (z : ℂ) : |z.im| ≤ ‖Complex.cos z‖ := by
  have h := abs_norm_sub_norm_le (Complex.exp (-z * Complex.I)) (-Complex.exp (z * Complex.I))
  rw [norm_neg, Complex.norm_exp, Complex.norm_exp, sub_neg_eq_add] at h
  simp only [neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg] at h
  calc |z.im| ≤ Real.sinh |z.im| := Real.self_le_sinh_iff.2 (abs_nonneg _)
    _ = |Real.sinh z.im| := (Real.abs_sinh _).symm
    _ ≤ ‖Complex.cos z‖ := by
      rw [Real.sinh_eq, Complex.cos, norm_div, abs_div, abs_two, Complex.norm_ofNat,
        add_comm (Complex.exp (z * Complex.I))]
      gcongr
      simpa using h

/-- A tube coordinate is bounded by its fold. -/
theorem norm_snd_le_tubeFold (p : ℝ × ℂ) : ‖p.2‖ ≤ 2 * ‖tubeFold p‖ := by
  have h1 : |p.2.re| ≤ ‖tubeFold p‖ := norm_fst_le (tubeFold p)
  have h2 : |p.2.im| ≤ ‖tubeFold p‖ := by
    have := abs_im_le_norm_cos (foldVar p)
    rw [foldVar_im] at this
    exact this.trans (norm_snd_le (tubeFold p))
  linarith [Complex.norm_le_abs_re_add_abs_im p.2]

namespace LiftedLink.Tubes

variable {L : LiftedLink} {T : L.Tubes} {ρ : ℝ} {n : Fin L.numComponents → ℤ}
  {i j : Fin L.numComponents}

/-- A thin tube of a good radius is embedded upstairs, up to the period. -/
theorem IsGoodRadius.map_eq_imp (hg : T.IsGoodRadius ρ) {p q : ℝ × ℂ} (hp : ‖p.2‖ ≤ ρ)
    (hq : ‖q.2‖ ≤ ρ) (e : T.map i p = T.map j q) :
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  obtain ⟨rfl, ⟨hz, k, hk⟩ | ⟨hz, k, hk⟩⟩ := hg.eq_imp i j p q hp hq (by rw [e])
  · exact ⟨rfl, hz.symm, k, hk⟩
  · -- a point fixed by the reflection
    have hflip : T.map i p =
        (2 * (reflectCentre (L.side i) : ℂ) - (T.map i p).1, (T.map i p).2) := by
      refine e.trans ?_
      rw [show q = ((tubeFlip p).1 + k, (tubeFlip p).2) from Prod.ext hk hz, map_add_intCast]
      exact map_tubeFlip T i p
    have hc : (T.map i p).1 = reflectCentre (L.side i) := by
      linear_combination (congrArg Prod.fst hflip) / 2
    have hb : cubicCover (cosPoint (T.map i p)) ∈ cubicBranch := by
      rw [cubicCover_cosPoint_mem_cubicBranch_iff, hc]
      cases L.side i <;> simp [reflectCentre, mul_div_cancel₀]
    obtain ⟨h0, m, hm⟩ := (hg.mem_branch_iff i p hp).1 hb
    exact ⟨rfl, by rw [hz, Complex.conj_eq_iff_im.2 h0], k - m, by push_cast; linarith⟩

/-- The turned tubes are embedded up to the period and disjoint. -/
theorem IsGoodRadius.sphereTube_eq_imp (hg : T.IsGoodRadius ρ) {p q : ℝ × ℂ}
    (h : T.sphereTube ρ n i p = T.sphereTube ρ n j q) :
    i = j ∧ ∃ k : ℤ, q = (p.1 + k, p.2) := by
  obtain ⟨rfl, hz, k, hk⟩ := hg.map_eq_imp (norm_squeezeShear_lt hg.pos _ p).le
    (norm_squeezeShear_lt hg.pos _ q).le
    (injOn_cosPoint_coordBox (hg.map_mem_coordBox p) (hg.map_mem_coordBox q) h)
  refine ⟨rfl, k, (isOpenEmbedding_squeezeShear hg.pos (n i)).injective ?_⟩
  rw [squeezeShear_add_intCast]
  exact Prod.ext hk hz.symm

/-- The tube over a fold is the point and its flip. -/
theorem IsGoodRadius.preimage_inter_range (hg : T.IsGoodRadius ρ) (p : ℝ × ℂ) :
    cubicCover ⁻¹' {T.ballMap ρ n i (tubeFold p)} ∩ range (T.sphereTube ρ n i) =
      {T.sphereTube ρ n i p, T.sphereTube ρ n i (tubeFlip p)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hq, q, rfl⟩
    rw [mem_preimage, mem_singleton_iff, ballMap_tubeFold] at hq
    obtain ⟨-, hs⟩ := hg.sameFold_of_cubicCover_eq hq.symm
    obtain ⟨k, rfl | rfl⟩ := sameFold_iff_eq_shift.1 hs
    · exact .inl (T.sphereTube_add_intCast ρ n i p.1 k p.2)
    · exact .inr (T.sphereTube_add_intCast ρ n i _ k _)
  · rintro x (rfl | rfl)
    · exact ⟨(T.ballMap_tubeFold ρ n i p).symm, mem_range_self _⟩
    · refine ⟨?_, mem_range_self _⟩
      rw [mem_preimage, mem_singleton_iff, ← tubeFold_tubeFlip, ballMap_tubeFold]

/-- The flip fixes a point of the tube just over the branch circles. -/
theorem IsGoodRadius.sphereTube_tubeFlip_eq_iff (hg : T.IsGoodRadius ρ) (p : ℝ × ℂ) :
    T.sphereTube ρ n i (tubeFlip p) = T.sphereTube ρ n i p ↔
      T.ballMap ρ n i (tubeFold p) ∈ cubicBranch := by
  rw [hg.ballMap_mem_cubicBranch_iff, tubeFold_snd_eq_one_iff, tubeFold_snd_eq_neg_one_iff]
  constructor
  · intro h
    obtain ⟨-, k, hk⟩ := hg.sphereTube_eq_imp h
    obtain ⟨hk1, hk2⟩ : p.1 = -p.1 + k ∧ p.2 = conj p.2 := Prod.ext_iff.1 hk
    have h0 : p.2.im = 0 := Complex.conj_eq_iff_im.1 hk2.symm
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd k
    · exact .inl ⟨h0, m, by push_cast at hk1; linarith⟩
    · exact .inr ⟨h0, m, by push_cast at hk1; linarith⟩
  · intro h
    obtain ⟨h0, k, hk⟩ : p.2.im = 0 ∧ ∃ k : ℤ, 2 * p.1 = k := by
      rcases h with ⟨h0, m, hm⟩ | ⟨h0, m, hm⟩
      · exact ⟨h0, 2 * m, by push_cast; linarith⟩
      · exact ⟨h0, 2 * m + 1, by push_cast; linarith⟩
    rw [show tubeFlip p = (p.1 + ((-k : ℤ) : ℝ), p.2) from
      Prod.ext (by simp [tubeFlip]; linarith) (Complex.conj_eq_iff_im.2 h0)]
    exact T.sphereTube_add_intCast ρ n i _ _ _

/-- In every fibre over the ball one point is outside the tube. -/
theorem IsGoodRadius.exists_preimage_diff_range_eq (hg : T.IsGoodRadius ρ) (w : ℝ × ℂ) :
    ∃ x, cubicCover ⁻¹' {T.ballMap ρ n i w} \ range (T.sphereTube ρ n i) = {x} := by
  obtain ⟨p, rfl⟩ := tubeFold_surjective w
  set y := T.ballMap ρ n i (tubeFold p) with hy
  rw [← ncard_eq_one, ← sdiff_inter_self_eq_sdiff, inter_comm, hg.preimage_inter_range p]
  have hfin := isThreeFoldModel_cubicCover.finite_fiber y
  have hsub : {T.sphereTube ρ n i p, T.sphereTube ρ n i (tubeFlip p)} ⊆ cubicCover ⁻¹' {y} := by
    rw [hy, ← hg.preimage_inter_range p]
    exact inter_subset_left
  rw [ncard_sdiff hsub]
  by_cases hb : y ∈ cubicBranch
  · obtain ⟨x₁, x₂, hne, hfib, -⟩ := isThreeFoldModel_cubicCover.exists_pair y hb
    rw [hfib, (hg.sphereTube_tubeFlip_eq_iff p).2 hb, pair_eq_singleton, ncard_singleton,
      ncard_pair hne]
  · have h3 := isThreeFoldModel_cubicCover.card_fiber y hb
    rw [Nat.card_coe_set_eq] at h3
    rw [h3, ncard_pair fun e => hb ((hg.sphereTube_tubeFlip_eq_iff p).1 e.symm)]

/-- The tube is closed in the preimage of its ball. -/
theorem IsGoodRadius.isOpen_preimage_diff_range (hg : T.IsGoodRadius ρ) :
    IsOpen (cubicCover ⁻¹' range (T.ballMap ρ n i) \ range (T.sphereTube ρ n i)) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨w, hw⟩ := hx.1
  set C := T.sphereTube ρ n i '' Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) (2 * (‖w‖ + 1))
  have hC : IsClosed C := ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (T.continuous_sphereTube ρ n i)).isClosed
  have hU : IsOpen (cubicCover ⁻¹' (T.ballMap ρ n i '' ball w 1) \ C) :=
    ((hg.isOpenEmbedding_ballMap.isOpenMap _ isOpen_ball).preimage continuous_cubicCover).sdiff hC
  refine Filter.mem_of_superset (hU.mem_nhds
    ⟨⟨w, mem_ball_self one_pos, hw⟩, fun h => hx.2 (image_subset_range _ _ h)⟩) ?_
  rintro z ⟨⟨v, hv, hvz⟩, hzC⟩
  refine ⟨⟨v, hvz⟩, ?_⟩
  rintro ⟨q, rfl⟩
  rw [← ballMap_tubeFold] at hvz
  have hv' : ‖tubeFold q‖ ≤ ‖w‖ + 1 := by
    rw [← (hg.ballMap_eq_imp hvz).2]
    linarith [norm_le_norm_add_norm_sub' v w, mem_ball_iff_norm.1 hv]
  refine hzC ⟨(Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    mem_closedBall_zero_iff.2 (by linarith [norm_snd_le_tubeFold q])⟩, ?_⟩
  conv_rhs => rw [show q = (Int.fract q.1 + (⌊q.1⌋ : ℤ), q.2) from
    Prod.ext (Int.fract_add_floor q.1).symm rfl]
  exact (T.sphereTube_add_intCast ρ n i _ _ _).symm

/-- **The third sheet over a ball.** -/
theorem IsGoodRadius.exists_sheet (hg : T.IsGoodRadius ρ) (n : Fin L.numComponents → ℤ)
    (i : Fin L.numComponents) :
    ∃ s : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding s ∧
      cubicCover ∘ s = T.ballMap ρ n i ∧
      (∀ j, Disjoint (range s) (range (T.sphereTube ρ n j))) ∧
      cubicCover ⁻¹' range (T.ballMap ρ n i) = range (T.sphereTube ρ n i) ∪ range s := by
  choose s hs using hg.exists_preimage_diff_range_eq (n := n) (i := i)
  have hmem : ∀ w, cubicCover (s w) = T.ballMap ρ n i w ∧ s w ∉ range (T.sphereTube ρ n i) :=
    fun w => (hs w).ge rfl
  set S := cubicCover ⁻¹' range (T.ballMap ρ n i) \ range (T.sphereTube ρ n i)
  have himage : ∀ U, s '' U = S ∩ cubicCover ⁻¹' (T.ballMap ρ n i '' U) := fun U => by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨⟨w, (hmem w).1.symm⟩, (hmem w).2⟩, w, hw, (hmem w).1.symm⟩
    · rintro ⟨hx, w, hw, hwx⟩
      exact ⟨w, hw, ((hs w).le ⟨hwx.symm, hx.2⟩).symm⟩
  have hinj : Injective s := fun v w h => hg.isOpenEmbedding_ballMap.injective <| by
    rw [← (hmem v).1, ← (hmem w).1, h]
  have hso : IsOpen S := hg.isOpen_preimage_diff_range
  have hcont : Continuous s := by
    refine continuous_def.2 fun O hO => ?_
    have h : s ⁻¹' O = T.ballMap ρ n i ⁻¹' (cubicCover '' (O ∩ S)) := by
      ext w
      constructor
      · exact fun hw => ⟨s w, ⟨hw, ⟨w, (hmem w).1.symm⟩, (hmem w).2⟩, (hmem w).1⟩
      · rintro ⟨x, ⟨hxO, hxS⟩, hx⟩
        obtain rfl := (hs w).le ⟨hx, hxS.2⟩
        exact hxO
    rw [h]
    exact (isOpenMap_cubicCover _ (hO.inter hso)).preimage (T.continuous_ballMap ρ n i)
  refine ⟨s, .of_continuous_injective_isOpenMap hcont hinj fun U hU => ?_,
    funext fun w => (hmem w).1, fun j => disjoint_left.2 ?_, ?_⟩
  · rw [himage]
    exact hso.inter ((hg.isOpenEmbedding_ballMap.isOpenMap U hU).preimage continuous_cubicCover)
  · rintro _ ⟨w, rfl⟩ ⟨q, hq⟩
    have h := (hmem w).1
    rw [← hq, ← ballMap_tubeFold] at h
    obtain ⟨rfl, -⟩ := hg.ballMap_eq_imp h
    exact (hmem w).2 ⟨q, hq⟩
  · rw [← image_univ (f := s), himage, image_univ, inter_eq_left.2 fun x hx => hx.1]
    refine (union_sdiff_cancel ?_).symm
    rintro _ ⟨q, rfl⟩
    exact ⟨_, T.ballMap_tubeFold ρ n i q⟩

end LiftedLink.Tubes

end BranchedCover
