import Canon.Lemmas.DiscEmbedding.Plumbing.Thin
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Parallels of plumbed discs

Parallels of plumbed discs at small heights meet only in the boxes at the double points, each at
one point, transversely, and no three at one point.

## Main results

* `DiscEmbedding.PlumbedDiscs.parallel_coincidence`: where two parallels meet.
* `DiscEmbedding.PlumbedDiscs.parallel_unique`: no triple points.
* `DiscEmbedding.PlumbedDiscs.finite_parallel_coincidences`: finitely many points.
* `DiscEmbedding.PlumbedDiscs.parallel_transverse`: transversality.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

namespace PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} (D : PlumbedDiscs J M ι)

/-- The preimage of a double point on the given side of its pair. -/
def sideOf (s : ((ι × ℂ) × (ι × ℂ)) × Bool) : ι × ℂ := if s.2 then s.1.1 else s.1.2

/-- Preimages of double points nearer than two radii are one preimage. -/
theorem eq_of_sideOf_close {s s' : ((ι × ℂ) × (ι × ℂ)) × Bool} (hs : s.1 ∈ D.pairs)
    (hs' : s'.1 ∈ D.pairs) (h1 : (sideOf s).1 = (sideOf s').1)
    (h2 : ‖(sideOf s).2 - (sideOf s').2‖ < 2 * D.radius) : s = s' := by
  obtain ⟨z, b⟩ := s
  obtain ⟨z', b'⟩ := s'
  obtain ⟨e1, e2, e3⟩ := D.separated z hs z' hs'
  have e3' := (D.separated z' hs' z hs).2.2
  cases b <;> cases b' <;> simp only [sideOf, Bool.false_eq_true, ↓reduceIte] at h1 h2
  · rcases eq_or_ne z z' with rfl | hne
    · rfl
    · linarith [e2 h1 hne]
  · linarith [e3' h1.symm, norm_sub_rev z.2.2 z'.1.2]
  · linarith [e3 h1]
  · rcases eq_or_ne z z' with rfl | hne
    · rfl
    · linarith [e1 h1 hne]

/-- A pair read from either side is a plumbing. -/
theorem plumbed_sideOf {s : ((ι × ℂ) × (ι × ℂ)) × Bool} (hs : s.1 ∈ D.pairs) {a c : ℂ}
    (ha : ‖a‖ < D.radius) (hc : ‖c‖ < D.radius) :
    D.toFun (sideOf s).1 ((sideOf s).2 + a, c) = D.toFun (sideOf (s.1, !s.2)).1
      ((sideOf (s.1, !s.2)).2 + sheetFlip (D.sign s.1) c, sheetFlip (D.sign s.1) a) := by
  obtain ⟨z, b⟩ := s
  cases b <;> simp only [sideOf, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
  · rw [D.plumbed z hs (sheetFlip (D.sign z) c) (sheetFlip (D.sign z) a)
      (by rwa [norm_sheetFlip]) (by rwa [norm_sheetFlip]), sheetFlip_sheetFlip, sheetFlip_sheetFlip]
  · exact D.plumbed z hs a c ha hc

theorem norm_sideOf {s : ((ι × ℂ) × (ι × ℂ)) × Bool} (hs : s.1 ∈ D.pairs) :
    ‖(sideOf s).2‖ + D.radius < 1 := by
  obtain ⟨z, b⟩ := s
  cases b
  · exact (D.norm_pairs z hs).2
  · exact (D.norm_pairs z hs).1

/-- **Two parallels meet in the box of a pair**, at the point given by their two heights. -/
theorem parallel_coincidence {i j : ι} {x y v w : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hv : ‖v‖ < D.radius) (hw : ‖w‖ < D.radius) (he : D.toFun i (x, v) = D.toFun j (y, w))
    (hne : ¬ (i = j ∧ x = y ∧ v = w)) :
    ∃ s : ((ι × ℂ) × (ι × ℂ)) × Bool, s.1 ∈ D.pairs ∧ (sideOf s).1 = i ∧
      (sideOf (s.1, !s.2)).1 = j ∧ x = (sideOf s).2 + sheetFlip (D.sign s.1) w ∧
      y = (sideOf (s.1, !s.2)).2 + sheetFlip (D.sign s.1) v := by
  obtain ⟨s, hs, rfl, rfl, hxp, hyq⟩ : ∃ s : ((ι × ℂ) × (ι × ℂ)) × Bool, s.1 ∈ D.pairs ∧
      (sideOf s).1 = i ∧ (sideOf (s.1, !s.2)).1 = j ∧ ‖x - (sideOf s).2‖ < D.radius ∧
      ‖y - (sideOf (s.1, !s.2)).2‖ < D.radius := by
    rcases D.eq_imp i j x (mem_closedBall_zero_iff.2 hx) y (mem_closedBall_zero_iff.2 hy) v w hv hw
      he with h | ⟨z, hz, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · exact absurd h hne
    · exact ⟨(z, true), hz, h1, h2, h3, h4⟩
    · exact ⟨(z, false), hz, h1, h2, h3, h4⟩
  refine ⟨s, hs, rfl, rfl, ?_⟩
  set b := D.sign s.1
  set p := (sideOf s).2
  set q := (sideOf (s.1, !s.2)).2
  have hpl := D.plumbed_sideOf hs hxp hv
  rw [add_sub_cancel] at hpl
  have hy' : ‖q + sheetFlip b v‖ ≤ 1 := by
    have := norm_add_le q (sheetFlip b v)
    rw [norm_sheetFlip] at this
    linarith [D.norm_sideOf (s := (s.1, !s.2)) hs, hv]
  rcases D.eq_imp _ _ _ (mem_closedBall_zero_iff.2 hy) _ (mem_closedBall_zero_iff.2 hy') w _ hw
    (by rwa [norm_sheetFlip]) (he.symm.trans hpl) with ⟨-, h2, h3⟩ | ⟨z, hz, h⟩
  · refine ⟨?_, h2⟩
    rw [h3, sheetFlip_sheetFlip, add_sub_cancel]
  exfalso
  have hr := D.radius_pos
  have hq' : ‖q + sheetFlip b v - q‖ < D.radius := by rw [add_sub_cancel_left, norm_sheetFlip]; exact hv
  have hclose : ∀ t : ((ι × ℂ) × (ι × ℂ)) × Bool, t.1 = z →
      (sideOf t).1 = (sideOf (s.1, !s.2)).1 → ∀ u : ℂ, ‖u - q‖ < D.radius →
      ‖u - (sideOf t).2‖ < D.radius → t = (s.1, !s.2) := fun t ht h1 u h2 h3 =>
    D.eq_of_sideOf_close (s' := (s.1, !s.2)) (by rw [ht]; exact hz) hs h1 (by
      have := norm_sub_le_norm_sub_add_norm_sub (sideOf t).2 u q
      linarith [norm_sub_rev (sideOf t).2 u])
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Bool.false_ne_true ((congrArg Prod.snd ((hclose (z, false) rfl h2 _ hq' h4).trans
      (hclose (z, true) rfl h1 _ hyq h3).symm)))
  · exact Bool.false_ne_true ((congrArg Prod.snd ((hclose (z, false) rfl h1 _ hyq h3).trans
      (hclose (z, true) rfl h2 _ hq' h4).symm)))

/-- A parallel meets at most one other at a point. -/
theorem parallel_unique {i j k : ι} {x y y' v w w' : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hy' : ‖y'‖ ≤ 1) (hv : ‖v‖ < D.radius) (hw : ‖w‖ < D.radius) (hw' : ‖w'‖ < D.radius)
    (he : D.toFun i (x, v) = D.toFun j (y, w)) (he' : D.toFun i (x, v) = D.toFun k (y', w'))
    (hne : ¬ (i = j ∧ x = y ∧ v = w)) (hne' : ¬ (i = k ∧ x = y' ∧ v = w')) :
    j = k ∧ y = y' ∧ w = w' := by
  obtain ⟨s, hs, h1, h2, h3, h4⟩ := D.parallel_coincidence hx hy hv hw he hne
  obtain ⟨s', hs', h1', h2', h3', h4'⟩ := D.parallel_coincidence hx hy' hv hw' he' hne'
  have hss : s = s' := by
    refine D.eq_of_sideOf_close hs hs' (h1.trans h1'.symm) ?_
    rw [show (sideOf s).2 - (sideOf s').2 = sheetFlip (D.sign s'.1) w' - sheetFlip (D.sign s.1) w by
      linear_combination h3' - h3]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_sheetFlip, norm_sheetFlip]
    linarith
  subst hss
  refine ⟨h2.symm.trans h2', h4.trans h4'.symm, ?_⟩
  have := congrArg (sheetFlip (D.sign s.1)) (add_left_cancel (h3.symm.trans h3'))
  rwa [sheetFlip_sheetFlip, sheetFlip_sheetFlip] at this

/-- Parallels at finitely many heights meet at finitely many points. -/
theorem finite_parallel_coincidences {V : Set ℂ} (hV : V.Finite)
    (hVr : ∀ v ∈ V, ‖v‖ < D.radius) :
    {m : M | ∃ i j x y, ∃ v ∈ V, ∃ w ∈ V, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ D.toFun i (x, v) = m ∧
      D.toFun j (y, w) = m ∧ ¬ (i = j ∧ x = y ∧ v = w)}.Finite := by
  refine (((D.pairs.finite_toSet.prod (Set.finite_univ (α := Bool))).prod (hV.prod hV)).image
    fun p : (((ι × ℂ) × (ι × ℂ)) × Bool) × ℂ × ℂ => D.toFun (sideOf p.1).1
      ((sideOf p.1).2 + sheetFlip (D.sign p.1.1) p.2.2, p.2.1)).subset ?_
  rintro m ⟨i, j, x, y, v, hv, w, hw, hx, hy, hxm, hym, hne⟩
  obtain ⟨s, hs, h1, -, h3, -⟩ := D.parallel_coincidence hx hy (hVr v hv) (hVr w hw)
    (hxm.trans hym.symm) hne
  exact ⟨(s, v, w), ⟨⟨hs, mem_univ _⟩, hv, hw⟩, by show D.toFun _ _ = m; rw [h1, ← h3]; exact hxm⟩

/-- Parallels meet in the open discs. -/
theorem parallel_norm_lt {i j : ι} {x y v w : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hv : ‖v‖ < D.radius) (hw : ‖w‖ < D.radius) (he : D.toFun i (x, v) = D.toFun j (y, w))
    (hne : ¬ (i = j ∧ x = y ∧ v = w)) : ‖x‖ < 1 := by
  obtain ⟨s, hs, -, -, rfl, -⟩ := D.parallel_coincidence hx hy hv hw he hne
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_sheetFlip]
  linarith [D.norm_sideOf hs]

/-- Parallels meet transversely. -/
theorem parallel_transverse {i j : ι} {x y v w : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hv : ‖v‖ < D.radius) (hw : ‖w‖ < D.radius) (he : D.toFun i (x, v) = D.toFun j (y, w))
    (hne : ¬ (i = j ∧ x = y ∧ v = w)) {u u' : ℂ}
    (hd : (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, v) (u, 0)) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun j) (y, w) (u', 0)) : u = 0 ∧ u' = 0 := by
  obtain ⟨s, hs, rfl, rfl, hxe, hye⟩ := D.parallel_coincidence hx hy hv hw he hne
  set b := D.sign s.1
  set p := (sideOf s).2
  set q := (sideOf (s.1, !s.2)).2
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, ∀ z, L z = sheetFlip b z := by
    cases b
    · exact ⟨Complex.conjCLE, fun z => by simp [sheetFlip]⟩
    · exact ⟨ContinuousLinearMap.id ℝ ℂ, fun z => by simp [sheetFlip]⟩
  set Φ : ℂ × ℂ → ℂ × ℂ := fun z => (p + L z.2, L (z.1 - q))
  have hΦd : HasFDerivAt Φ ((L.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
      (L.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) (y, w) :=
    ((L.hasFDerivAt.comp _ (hasFDerivAt_snd (𝕜 := ℝ))).const_add p).prodMk
      (L.hasFDerivAt.comp _ ((hasFDerivAt_fst (𝕜 := ℝ)).sub_const q))
  have hΦ0 : Φ (y, w) = (x, v) := by
    simp only [Φ, hL, hxe, hye, add_sub_cancel_left, sheetFlip_sheetFlip]
  have hdom : ((x, v) : ℂ × ℂ) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 hv⟩
  have hev : D.toFun (sideOf (s.1, !s.2)).1 =ᶠ[𝓝 (y, w)] D.toFun (sideOf s).1 ∘ Φ := by
    have hyq : ‖y - q‖ < D.radius := by rw [hye, add_sub_cancel_left, norm_sheetFlip]; exact hv
    filter_upwards [(continuous_fst.sub continuous_const).norm.continuousAt.eventually_lt
      continuousAt_const hyq, continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
        (show ‖((y, w) : ℂ × ℂ).2‖ < D.radius from hw)] with z hz hz'
    rw [comp_apply]
    show _ = D.toFun (sideOf s).1 (p + L z.2, L (z.1 - q))
    simp only [hL]
    rw [D.plumbed_sideOf hs (a := sheetFlip b z.2) (c := sheetFlip b (z.1 - q))
      (by rwa [norm_sheetFlip]) (by rwa [norm_sheetFlip]), sheetFlip_sheetFlip,
      sheetFlip_sheetFlip, add_sub_cancel]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (D.toFun (sideOf s).1) (Φ (y, w)) := by
    rw [hΦ0]
    exact ((D.contMDiffOn _).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hdom)).mdifferentiableAt (by simp)
  rw [hev.mfderiv_eq, mfderiv_comp (y, w) hmd hΦd.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, hΦd.fderiv] at hd
  have hd' : (show ℂ × ℂ →L[ℝ] EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun (sideOf s).1) (x, v))
      (u, 0) = (show ℂ × ℂ →L[ℝ] EM from
        mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun (sideOf s).1) (Φ (y, w))) (L 0, L u') := hd
  rw [hΦ0] at hd'
  have h0 := (D.bijective_mfderiv _ _ hdom).1 hd'
  rw [map_zero] at h0
  refine ⟨congrArg Prod.fst h0, ?_⟩
  have h2 : L u' = 0 := (congrArg Prod.snd h0).symm
  rw [hL] at h2
  have := congrArg (sheetFlip b) h2
  rw [sheetFlip_sheetFlip] at this
  rw [this]
  cases b <;> simp [sheetFlip]

end PlumbedDiscs

end DiscEmbedding
