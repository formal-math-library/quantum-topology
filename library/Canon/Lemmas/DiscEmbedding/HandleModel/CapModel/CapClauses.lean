/-
What the map of the model of a cap covers and meets.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.BehindFront
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.CapMap
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Covered
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding

/-!
# What the map of a cap covers and meets

For a map of the model of a cap, the children are read on the circles of the corners, their tubes
are met only at most at the level, and the low part covers the disc within the window, the places
behind the fronts and the rays up to the level.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsModelMap.eq_socketReading`: the children.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsModelMap.re_le_of_eq_circle`: the level.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsModelMap.disc_mem_lowPart`: the disc.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsModelMap.circle_mem_lowPart`: the rays.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace PlumbedDiscs.CornerPlan

open CapModel StageHandle
open StageEmbedding (stageFibre)

/-- The low part of the image of the model of the children `capChild n φ`. -/
def lowPart {M : Type*} {N : ℕ} (n : Fin N → ℤ) (φ : Fin N → ℂ → ℂ) (Φ : ℂ × ℂ → M) : Set M :=
  Φ '' (handleModel (capChild n φ) ∩ {z | ‖z.1‖ < 1 ∧ ‖z.2‖ ≤ 1 / 2})

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {P : D.CornerPlan} {i : ι} {r : Bool} {N : ℕ}
  {q : Fin N ≃ {pq // pq ∈ D.pairs ∧ pq.1.1 = i}} {w η X₀ k e R S : ℝ} {Ψ : ℂ → ℂ}
  {v : ℂ → ℂ → ℂ} {H : M ≃ₜ M} {φ : Fin N → ℂ → ℂ} {F : Fin N → ℝ → ℝ → ℂ → M}
  {Φ : ℂ × ℂ → M}

/-- A middle of a fibre of the collar is a place of a child of fibre coordinate at most half. -/
theorem middle_mem_collaredBody {n : ℤ} (hn : n = 1 ∨ n = -1) {l a : ℝ} (h : (l, a, 0) ∈ capCollar) :
    levelKink n (collarPlace (l, a, 0)) ∈ collaredBody n ∧
      ‖(levelKink n (collarPlace (l, a, 0))).2‖ ≤ 1 / 2 :=
  ⟨Or.inr ⟨_, ⟨collarPlace_mem h, show 1 / 2 ≤ ‖(collarPlace _).1‖ by
      rw [norm_collarPlace_fst h]; linarith [h.1.2]⟩, rfl⟩,
    (isLevelled_levelKink hn).norm_le_half _ (collarPlace_mem h)
      (show ‖(0 : ℂ)‖ ≤ 1 / 2 by norm_num)⟩

namespace IsModelMap

variable (hm : P.IsModelMap i r q w η X₀ k e Ψ v H φ F Φ) (hφ : ∀ j, IsDiscTurn (φ j))

include hφ in
/-- A place of a child with fibre coordinate at most half is in the low part. -/
theorem capPlace_mem_lowPart (j : Fin N) {u : ℂ × ℂ}
    (hu : u ∈ collaredBody (rowSense (D.sign (q j).1) r)) (h : ‖u.2‖ ≤ 1 / 2) :
    Φ (capPlace N j u) ∈ lowPart (fun j => rowSense (D.sign (q j).1) r) φ Φ := by
  have hn : ∀ j, rowSense (D.sign (q j).1) r = 1 ∨ rowSense (D.sign (q j).1) r = -1 :=
    fun j => rowSense_eq _ _
  have hu1 := collaredBody_subset hn j hu
  refine ⟨capPlace N j u, ⟨?_, norm_parallelDisc_lt j
    (handle_bound (isHandleMap_halfHandle.mapsTo hu1)).1, h⟩, rfl⟩
  rw [handleModel_capChild hn hφ]
  exact Or.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩)

include hm hφ in
/-- A place on the kinky handle or under a stretched front is in the low part. -/
theorem quadrant_mem_lowPart (hF : ∀ j, P.IsSweep (q j).1 r X₀ k e R (F j)) (j : Fin N)
    {p p' : ℝ}
    (h : (∃ z ∈ levelBody (rowSense (D.sign (q j).1) r), ‖z.2‖ ≤ 1 / 2 ∧
        P.rowPlumbing (q j).1 e r (levelPlace (rowSense (D.sign (q j).1) r) z) =
          P.quadrant (q j).1 ((p, p'), 0)) ∨
      ∃ u ∈ Icc (-1 : ℝ) 2, ∃ a ∈ Icc (-Real.pi) Real.pi,
        P.stretch e X₀ u a (0, 0) = (p, p')) :
    H (P.quadrant (q j).1 ((p, p'), 0)) ∈ lowPart (fun j => rowSense (D.sign (q j).1) r) φ Φ := by
  rcases h with ⟨z, hz, hz2, hze⟩ | ⟨u, hu, a, ha, hua⟩
  · rw [← hze, ← hm.level j z hz]
    exact capPlace_mem_lowPart hφ j (Or.inl hz) hz2
  · have hmem : ((u + 1, a, 0) : ℝ × ℝ × ℂ) ∈ capCollar :=
      ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ha, mem_closedBall_self zero_le_one⟩
    have he := hm.sweep j _ hmem (show u + 1 ≤ 3 by linarith [hu.2])
    rw [(hF j).middles _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ a ha, add_sub_cancel_right,
      hua] at he
    rw [← he]
    obtain ⟨h1, h2⟩ := middle_mem_collaredBody (rowSense_eq (D.sign (q j).1) r) hmem
    exact capPlace_mem_lowPart hφ j h1 h2

include hm hφ in
/-- The disc within the level is in the low part. -/
theorem disc_mem_lowPart (hs : P.CapSizes w η X₀ k e R)
    (hO : P.IsPlanarPart i r q η e R S Ψ v) (hS : 0 ≤ S) {x : ℂ} (hx : ‖x‖ < S) :
    H (D.toFun i (x, 0)) ∈ lowPart (fun j => rowSense (D.sign (q j).1) r) φ Φ := by
  have hn : ∀ j, rowSense (D.sign (q j).1) r = 1 ∨ rowSense (D.sign (q j).1) r = -1 :=
    fun j => rowSense_eq _ _
  by_cases hwin : ∃ j, x ∈
      (fun y => P.move i (rowMove (P.start (q j).1) P.scale P.len e y)) '' kinkFill
  · obtain ⟨j, y₀, hy₀, hyx⟩ := hwin
    obtain ⟨z, hz, hz2, hze⟩ := exists_levelPlace_eq_of_mem_kinkFill (hn j)
      (P.isPlumbed_rowPlumbing hs.thin_pos
        (hs.thin_le.trans (by linarith [hs.thin_le, hs.thin_pos] : R ≤ 2 * R))
        (by linarith [hs.radius_le, P.scale_pos.1]) hs.rowsIn (q j).2.1 r) hy₀
    rw [show D.toFun i (x, 0) = P.rowPlumbing (q j).1 e r (y₀, 0) by
      rw [← hyx]
      simp [rowPlumbing, rowMove, (q j).2.2, sheetFlip]]
    rw [← hze, ← hm.level j z hz]
    exact capPlace_mem_lowPart hφ j (Or.inl hz) hz2
  · obtain ⟨a, ha, rfl⟩ := hO.image.superset ⟨mem_closedBall_zero_iff.2 hx.le, fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hwin ⟨j, hj⟩⟩
    have ha0 : (a, (0 : ℂ)) ∈ outerDisc N ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨ha, mem_closedBall_self zero_le_one⟩
    have hlt : ‖a‖ < 1 := (mem_closedBall_zero_iff.1 ha.1).lt_of_ne fun h => by
      rw [(hO.rim a h).1, norm_smul, h, mul_one, Real.norm_of_nonneg hS] at hx
      exact lt_irrefl _ hx
    have he := hm.planar _ ha0
    rw [show v a 0 = 0 from hO.zero a ha] at he
    rw [← he]
    refine ⟨(a, 0), ⟨?_, hlt, by norm_num⟩, rfl⟩
    rw [handleModel_capChild hn hφ]
    exact Or.inl ha0

include hm hφ in
/-- A ray of the circle of a child up to the level is in the low part. -/
theorem circle_mem_lowPart (hs : P.CapSizes w η X₀ k e R) (hH : ∀ j, P.IsShearing H R (q j).1)
    (htube : ∀ j, IsTube J circlePeriods (P.circle w (q j).1))
    (hcov : ∀ j, ∀ p p' : ℝ, 0 ≤ p → 0 ≤ p' → ∀ s ∈ Icc (-13 / 64 : ℝ) (51 / 64),
      p ≤ (P.cornerPlaces s X₀).1 → p' ≤ (P.cornerPlaces s X₀).2 →
        H (P.quadrant (q j).1 ((p, p'), 0)) ∈ lowPart (fun j => rowSense (D.sign (q j).1) r) φ Φ)
    (j : Fin N) (t : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 η) :
    P.circle w (q j).1 ((t : ℂ), (ρ : ℂ)) ∈ lowPart (fun j => rowSense (D.sign (q j).1) r) φ Φ := by
  have hw := hs.rise.width_pos
  have hR : 0 ≤ R := hs.rise.plane_pos.le.trans hs.plane_le
  rcases ray_subset_socketRise hs.rise hρ with hray | ⟨l, hl, hle⟩
  · set X := (circleFibre w (ρ : ℂ)).re
    have him : (circleFibre w (ρ : ℂ)).im = -X := by
      simp only [X, circleFibre_re hw, circleFibre_im hw, ofReal_re, ofReal_im]
      ring
    have hX0 : 0 ≤ X := by
      simp only [X, circleFibre_re hw, ofReal_re, ofReal_im, add_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hρ.1)
    obtain ⟨p, p', hp, hp', s, hs', h1, h2, he'⟩ := P.exists_place_of_loop_ray (R := R)
      hs.radius_le (q j).2.1 t (X := X) ⟨hX0, hray⟩ hs.plane_le
    have := hcov j p p' hp hp' s hs' h1 h2
    rw [he'] at this
    have hH' := hH j t 0 (X : ℂ) (by simp [hR])
      (by simp [abs_of_nonneg hX0]; linarith [hs.plane_le]) (by simp [hR])
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_re, ofReal_im, zero_sub,
      max_eq_left hX0] at hH'
    rw [hH'] at this
    rw [show ((t : ℂ), (ρ : ℂ)) = ((⟨t, 0⟩ : ℂ), (ρ : ℂ)) from
      Prod.ext (Complex.ext rfl rfl) rfl, P.circle_eq_loop hw]
    rw [show bandOffset w 0 = 0 by simp [bandOffset]]
    simp only [ofReal_zero, zero_mul, add_zero]
    rwa [show circleFibre w (ρ : ℂ) = ⟨X, -X⟩ from Complex.ext rfl him]
  · obtain ⟨a, ha, hae⟩ := exists_exp_eq_of_norm continuousOn_socketParam socketParam_pi_eq
      (u := exp ((2 * Real.pi * t : ℝ) * I)) (norm_exp_ofReal_mul_I _)
    obtain ⟨m, hm'⟩ := exp_eq_exp_iff_exists_int.1 hae
    have hst : socketParam a = t + m := by
      have := congrArg Complex.im hm'
      simp at this
      nlinarith [Real.pi_pos]
    have hmem : ((l + 3, a, 0) : ℝ × ℝ × ℂ) ∈ capCollar :=
      ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ha, mem_closedBall_self zero_le_one⟩
    have hval := hm.rise j _ hmem (show (3 : ℝ) ≤ l + 3 by linarith [hl.1])
    rw [add_sub_cancel_right, risePoint, show riseSquare r 0 = (0, 0) by simp [riseSquare],
      hle] at hval
    have hper : P.circle w (q j).1 ((t : ℂ), (ρ : ℂ)) =
        P.circle w (q j).1 ((⟨socketParam a, 0⟩ : ℂ), (ρ : ℂ)) :=
      ((htube j).eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨m, by
        rw [hst]
        apply Complex.ext <;> simp⟩⟩
    rw [hper, ← hval]
    obtain ⟨h1, h2⟩ := middle_mem_collaredBody (rowSense_eq (D.sign (q j).1) r) hmem
    exact capPlace_mem_lowPart hφ j h1 h2

include hm hφ in
/-- The model meets the thin tube of the circle of a child at most at the level. -/
theorem re_le_of_eq_circle (hs : P.CapSizes w η X₀ k e R)
    (hO : P.IsPlanarPart i r q η e R S Ψ v) (hH : ∀ j, P.IsShearing H R (q j).1)
    (htube : ∀ j, IsTube J circlePeriods (P.circle w (q j).1)) {κ : ℝ} (hκ : κ ≤ 1)
    (hκR : κ ≤ R / (4 * w)) (hηκ : 2 * η ≤ κ)
    (hd : Pairwise fun j l => Disjoint (tubeBox (P.circle w (q j).1) κ)
      (tubeBox (P.circle w (q l).1) κ))
    {z : ℂ × ℂ} (hz : z ∈ handleModel (capChild (fun j => rowSense (D.sign (q j).1) r) φ))
    {j : Fin N} {p : ℂ × ℂ} (p1 : |p.1.im| ≤ κ) (p2 : ‖p.2‖ ≤ κ)
    (hp : P.circle w (q j).1 p = Φ z) : p.2.re ≤ η := by
  have hw := hs.rise.width_pos
  have hsmall : w * |p.1.im| ≤ R ∧ w * ‖p.2‖ ≤ R / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * w)).1 hκR
    constructor <;> nlinarith [abs_nonneg p.1.im, norm_nonneg p.2]
  have hbelow : (circleFibre w p.2).re ≤ X₀ ∧ |(circleFibre w p.2).im| ≤ 2 * X₀ → p.2.re ≤ η :=
    fun h => hs.rise.below (p2.trans hκ) h.1 h.2
  rw [handleModel_capChild (fun j => rowSense_eq (D.sign (q j).1) r) hφ] at hz
  rcases hz with hz | hz
  · refine hbelow (hO.mem_strip hs (q j).2.1 (q j).2.2 (hH j) H.injective hz.1
      (mem_closedBall_zero_iff.1 hz.2) hsmall.1 hsmall.2 ?_)
    rw [← hm.planar z hz]
    exact hp.symm
  · obtain ⟨l, u, hu, rfl⟩ := mem_iUnion.1 hz
    rcases hm.cases l u hu with ⟨y, hy, he⟩ | ⟨p', p1', p2', p3', he⟩
    · exact hbelow (P.mem_strip_of_shear_eq_circle (hH j) H.injective hs.behind (q j).2.1
        (q l).2.1 hw hs.thin_pos.le hs.thin_plane hy hsmall.1 hsmall.2
        (he.symm.trans hp.symm)).2
    · have hpe : P.circle w (q j).1 p = P.circle w (q l).1 p' := hp.trans he
      obtain rfl : j = l := by_contra fun hne => disjoint_left.1 (hd hne)
        ⟨p, ⟨p1, p2⟩, rfl⟩ ⟨p', ⟨p1'.trans hηκ, p2'.trans hηκ⟩, hpe.symm⟩
      rw [((htube j).eq_iff _ _).1 hpe |>.1]
      exact p3'

include hm in
/-- A child is read on the circle of its corner at the level. -/
theorem eq_socketReading {j : Fin N} {φ₀ : ℂ → ℂ}
    (hφs : ∀ a ∈ Icc (-Real.pi) Real.pi,
      φ₀ (exp ((2 * Real.pi * socketParam a : ℝ) * I)) = loopPoint a)
    (hj : φ j = φ₀) (htube : IsTube J circlePeriods (P.circle w (q j).1)) {z : ℂ × ℂ}
    (hz : z ∈ handleEdge) :
    Φ (capChild (fun j => rowSense (D.sign (q j).1) r) φ j z) =
      socketReading (P.circle w (q j).1) η η (if r then 1 else -1) z := by
  obtain ⟨hz1, hz2⟩ := handle_bound hz.1
  obtain ⟨a, ha, hae⟩ := exists_exp_eq_of_norm continuousOn_socketParam socketParam_pi_eq
    (u := z.1) hz.2
  have hmem : ((4, a, z.2) : ℝ × ℝ × ℂ) ∈ capCollar :=
    ⟨⟨by norm_num, le_rfl⟩, ha, mem_closedBall_zero_iff.2 hz2⟩
  have hchild : capChild (fun j => rowSense (D.sign (q j).1) r) φ j z =
      capPlace N j (levelKink (rowSense (D.sign (q j).1) r) (collarPlace (4, a, z.2))) := by
    refine congrArg (fun x => capPlace N j (levelKink _ x)) ?_
    show halfHandle (φ j z.1, z.2) = _
    rw [hj, ← hae, hφs a ha]
    simp [halfHandle, collarPlace]
    norm_num
  rw [hchild, hm.rise j _ hmem (by norm_num : (3 : ℝ) ≤ 4)]
  rw [show ((4 : ℝ) - 3) = 1 by norm_num, risePoint, socketRise_one]
  refine (htube.eq_iff _ _).2 ⟨?_, mem_circlePeriods.2 ?_⟩
  · apply Complex.ext <;> simp [riseSquare, stageFibre]
  · obtain ⟨m, hm'⟩ := exp_eq_exp_iff_exists_int.1
      ((show exp ((2 * Real.pi * (z.1.arg / (2 * Real.pi)) : ℝ) * I) = z.1 by
        rw [show (2 * Real.pi * (z.1.arg / (2 * Real.pi)) : ℝ) = z.1.arg by
          field_simp [Real.pi_ne_zero]]
        have h := norm_mul_exp_arg_mul_I z.1
        rwa [show ‖z.1‖ = 1 from hz.2, ofReal_one, one_mul] at h).trans hae.symm)
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm'
    simp only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_re, intCast_re, intCast_im,
      mul_zero, mul_one, add_zero, sub_zero, zero_mul, re_ofNat, im_ofNat] at him
    have h' : z.1.arg / (2 * Real.pi) = socketParam a + m :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
    apply Complex.ext
    · simp [riseSquare, stageFibre]
      linarith
    · simp [riseSquare, stageFibre]

end IsModelMap

end PlumbedDiscs.CornerPlan

end DiscEmbedding
