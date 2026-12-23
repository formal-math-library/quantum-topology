/-
The motion which straightens the lines at the root of a node across the two layers.
-/
import Canon.Lemmas.Clasper.RootedSlab.BallChart
import Canon.Lemmas.Clasper.RootedSlab.ExchangeIsotopy
import Canon.Lemmas.Clasper.RootedSlab.NodeCaps
import Canon.Lemmas.Clasper.RootedSlab.PlanarLift
import Canon.Lemmas.Clasper.RootedSlab.PlanePoints
import Canon.Lemmas.Clasper.RootedSlab.SlotRegions

/-!
# The motion at a node

Lines through the hole of the root of a node are first moved to the feet of the loops, which
commutes with the motion into the layers after it is carried through the surgery of the edge.
Then the ring of slot `0` is given the height of the wave and the passes are straightened.  All
of this rests on what the slots `1` and `2` carry in their layers.

## Main results

* `Clasper.RootedSlab.exists_nodeMotion`: the motion.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.RootedSlab

open TreeSurgery

/-- The points of the plane of a node near the far end, from which the feet of the lines through
the hole of the root are moved. -/
def footRegion : Set ℂ := ball (21 / 5) 2 ∩ {z | 33 / 10 < z.re}

/-- The region of the feet is a connected open set. -/
theorem isOpen_isPreconnected_footRegion : IsOpen footRegion ∧ IsPreconnected footRegion :=
  ⟨isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re),
    ((convex_ball _ _).inter (convex_halfSpace_re_gt _)).isPreconnected⟩

/-- A point of the plane over the hole of the root lies in the region of the feet. -/
theorem mem_footRegion_of_hole {u : ℂ} (hu : 26 / 5 - u ∈ hole) : u ∈ footRegion := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, norm_sub_rev]
    rw [show (26 / 5 : ℂ) - u - 1 = 21 / 5 - u by ring] at h1
    linarith
  · show 33 / 10 < u.re
    simp at h2
    linarith

/-- The feet of the loops lie in the region of the feet. -/
theorem loopFoot_mem_footRegion {X : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2)) :
    loopFoot X ∈ footRegion := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, loopFoot, show (21 / 5 : ℂ) = ((21 / 5 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hX.1, hX.2]
  · show 33 / 10 < (loopFoot X).re
    rw [loopFoot, Complex.ofReal_re]
    linarith [hX.1]

/-- The cores of the edge do not lie over the region of the feet. -/
theorem notMem_claspCores_of_foot {p : ℝ × ℂ} (hp : p.2 ∈ footRegion) : p ∉ claspCores := by
  intro hc
  rw [claspCores, GraphClasper.tubeCores, mem_iUnion] at hc
  obtain ⟨x, t, rfl⟩ := hc
  obtain ⟨h1, h2⟩ := hp
  have hn : ‖(stdTube (t, 0)).2 - 1‖ = 2 := by
    norm_num [stdTube, Complex.norm_exp_ofReal_mul_I]
  by_cases hx : x.2
  · simp only [hx, if_true, comp_apply, stdFlip_false_apply] at h1
    rw [mem_ball, dist_eq_norm, show (26 / 5 : ℂ) - (stdTube (t, 0)).2 - 21 / 5 =
      -((stdTube (t, 0)).2 - 1) by ring, norm_neg, hn] at h1
    exact lt_irrefl _ h1
  · simp only [hx] at h2
    have h3 : (33 / 10 : ℝ) < (stdTube (t, 0)).2.re := h2
    have := Complex.re_le_norm ((stdTube (t, 0)).2 - 1)
    rw [hn, Complex.sub_re, Complex.one_re] at this
    linarith

/-- The support of the edge lies over the discs about `1` and about `21/5`, in the heights of
absolute value at most `1`. -/
theorem edgeSupport_bounds {q : ℝ × ℂ} (hq : q ∈ edgeSupport) :
    |q.1| ≤ 1 ∧ (‖q.2 - 1‖ ≤ 21 / 10 ∨ ‖21 / 5 - q.2‖ ≤ 206 / 100) := by
  rcases hq with hq | hq
  · obtain ⟨h1, -, h3⟩ := tubeRegion_bounds hq
    exact ⟨h1.trans (by norm_num), Or.inl (h3.trans (by norm_num))⟩
  · rw [mem_flip_image, stdFlip_false_apply] at hq
    refine ⟨hq.1.trans (by norm_num), Or.inr ?_⟩
    rw [show (21 / 5 : ℂ) - q.2 = 26 / 5 - q.2 - 1 by ring]
    exact hq.2

/-- The flipped tube lies in the support of the edge. -/
theorem flip_tubeRegion_subset : stdFlip false '' tubeRegion ⊆ edgeSupport := by
  refine (image_mono fun q hq => ?_).trans subset_union_right
  obtain ⟨h1, -, h3⟩ := tubeRegion_bounds hq
  exact ⟨h1.trans (by norm_num), h3.trans (by norm_num)⟩

/-- An isotopy of the plane performed in all heights up to a given bound. -/
theorem exists_tallLift (φ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ) {L : ℝ} (hL : 0 < L) :
    ∃ Φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      Φ.support ⊆ Icc (-(2 * L)) (2 * L) ×ˢ φ.support ∧ (∀ t p, (Φ.toFun t p).1 = p.1) ∧
      ∀ t h ζ, |h| ≤ L → Φ.toFun t (h, ζ) = (h, φ.toFun t ζ) := by
  obtain ⟨Φ₀, hs, h1, h2⟩ := exists_planarLift φ
  set c : ℝ := 100 / 96 * L with hc
  have hc0 : 0 < c := by positivity
  set j : ℝ × ℂ → ℝ × ℂ := Prod.map (fun r => c * r) id with hj
  have hji : Injective j := (mul_right_injective₀ hc0.ne').prodMap injective_id
  have hjs : ∀ q, SmoothPosAt j q := fun q => smoothPosAt_productMap
    (contDiff_const.mul contDiff_id) (by simp [hc0]) contDiff_id (by
      rw [fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      norm_num)
  obtain ⟨Φ, hΦs, hΦ, -⟩ := Φ₀.exists_push (I := 𝓘(ℝ, ℝ × ℂ)) (j := j) isOpen_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun q _ => (hjs q).1.contMDiffAt.contMDiffWithinAt) hji.injOn
    (fun q _ => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hjs q).preservesAt)
    (subset_univ _)
  have hsurj : ∀ p : ℝ × ℂ, j (p.1 / c, p.2) = p := fun p =>
    Prod.ext (mul_div_cancel₀ _ hc0.ne') rfl
  refine ⟨Φ, ?_, fun t p => ?_, fun t h ζ hh => ?_⟩
  · rw [hΦs, hs]
    rintro _ ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
    refine ⟨?_, hz⟩
    show c * r ∈ _
    rw [hc]
    constructor <;> nlinarith [hr.1, hr.2]
  · rw [← hsurj p, hΦ t _ (mem_univ _)]
    show c * _ = c * _
    rw [h1]
  · rw [← hsurj (h, ζ), hΦ t _ (mem_univ _)]
    have hb : |h / c| ≤ 96 / 100 := by
      rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0, hc]
      linarith
    rw [(h2 t _ _ hb).1]
    exact hsurj (h, φ.toFun t ζ)

/-- **The motion at a node.**  The motion `ψ` into the layers, and for every finite set of lines
through the hole of the root a motion `W` resting on what the slots carry in their layers.  After
the surgery of the edge and both motions the lines are vertical between the layers over the feet
of the passes, turn over the discs under the caps, and lines away from the node and the hole keep
their places in the plane. -/
theorem exists_nodeMotion :
    ∃ (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (D : ℝ), 12 ≤ D ∧
      (∀ t p, (ψ.toFun t p).2 = p.2) ∧ (∀ t p, |(ψ.toFun t p).1 - p.1| ≤ 4) ∧
      (∀ q, (q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
        ψ.toFun 1 (slotRot 1 q) = ((slotRot 1 q).1 + 2, (slotRot 1 q).2)) ∧
      (∀ q, (q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
        ψ.toFun 1 (slotRot 2 q) = ((slotRot 2 q).1 - 2, (slotRot 2 q).2)) ∧
      ψ.support ⊆ Icc (-D) D ×ˢ univ ∧
      ∀ H : Finset ℂ, (∀ u ∈ H, 26 / 5 - u ∈ hole) →
        ∃ (W : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (num : ℂ → ℝ),
          W.support ⊆ Icc (-D) D ×ˢ univ ∧
          (∀ q, ((∃ t, q = stdTube (t, 0)) ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
            ((slotRot 1 q).1 + 2, (slotRot 1 q).2) ∉ W.support ∧
              ((slotRot 2 q).1 - 2, (slotRot 2 q).2) ∉ W.support) ∧
          MapsTo num H (Icc (3 : ℝ) (7 / 2)) ∧ InjOn num H ∧
          (∀ u : ℂ, 21 / 10 < ‖u - 1‖ → 206 / 100 < ‖21 / 5 - u‖ → ∀ h : ℝ,
            claspSurgery (h, u) = (h, u) ∧ (W.toFun 1 (ψ.toFun 1 (h, u))).2 = u) ∧
          ∀ u ∈ H,
            (∀ h, (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2.re < 33 / 20 →
              |(W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).1| ≤ 7 / 2 →
              ∃ k, (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 = rootPass k (num u)) ∧
            (∀ k r, |r| ≤ 7 / 2 → ∃ h ∈ Icc (-D) D,
              W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u))) = (r, rootPass k (num u))) ∧
            (∀ h, (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).1 < -(7 / 2) →
              slotCoord 1 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 ∈ interior hole →
              slotCoord 1 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 ∈ capDisc) ∧
            (∀ h, 7 / 2 < (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).1 →
              slotCoord 2 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 ∈ interior hole →
              slotCoord 2 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 ∈ capDisc) := by
  obtain ⟨ψ, hψ2, hψd, -, hψ1', hψ2', hψt⟩ := exists_layerIsotopy
  obtain ⟨V, hV2, hVfar, hVclear, hVt⟩ :=
    exists_ringIsotopy (a := 1 / 10) (by norm_num) (by norm_num)
  obtain ⟨P, S, ⟨hP1, hP2, -⟩, hS, -, -, hlines⟩ := exists_rootLines
  -- a bound for the heights of the fixed motions
  obtain ⟨D₀, hD₀, hbd⟩ : ∃ D₀ : ℝ, 12 ≤ D₀ ∧
      ∀ x ∈ ψ.support ∪ V.support ∪ S.support, |x.1| ≤ D₀ := by
    obtain ⟨b, hb⟩ := ((ψ.isCompact_support.union V.isCompact_support).union
      S.isCompact_support).exists_bound_of_continuousOn continuous_fst.continuousOn
    exact ⟨max 12 b, le_max_left _ _, fun x hx => (hb x hx).trans (le_max_right _ _)⟩
  set L := D₀ + 1 with hL
  set D := 2 * L + 4 with hD
  refine ⟨ψ, D, by linarith, hψ2, hψd, hψ1', hψ2', fun x hx => ⟨abs_le.1
    ((hbd x (Or.inl (Or.inl hx))).trans (by linarith)), mem_univ _⟩, fun H hH => ?_⟩
  classical
  -- the numbers of the lines
  set num : ℂ → ℝ := fun u =>
    if h : u ∈ H then 3 + ((H.equivFin ⟨u, h⟩ : ℕ) : ℝ) / (2 * (H.card : ℝ)) else 3 with hnum
  have hnumI : MapsTo num H (Icc (3 : ℝ) (7 / 2)) := fun u hu => by
    simp only [hnum, dif_pos (show u ∈ H from hu)]
    have hlt : ((H.equivFin ⟨u, hu⟩ : ℕ) : ℝ) < (H.card : ℝ) :=
      Nat.cast_lt.2 (H.equivFin ⟨u, hu⟩).isLt
    have hcard : (0 : ℝ) < (H.card : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
    have h0 : (0 : ℝ) ≤ ((H.equivFin ⟨u, hu⟩ : ℕ) : ℝ) / (2 * (H.card : ℝ)) := by positivity
    refine ⟨by linarith, ?_⟩
    have : ((H.equivFin ⟨u, hu⟩ : ℕ) : ℝ) / (2 * (H.card : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hnumJ : InjOn num H := fun u hu v hv e => by
    simp only [hnum, dif_pos (show u ∈ H from hu), dif_pos (show v ∈ H from hv)] at e
    have hcard : (0 : ℝ) < 2 * (H.card : ℝ) :=
      mul_pos two_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨u, hu⟩))
    rw [add_right_inj, div_left_inj' hcard.ne', Nat.cast_inj, ← Fin.ext_iff] at e
    exact congrArg Subtype.val (H.equivFin.injective e)
  -- the lines brought to the feet of the loops
  obtain ⟨φ, hφs, hφ⟩ := exists_planeIsotopy_forall_apply_eq isOpen_isPreconnected_footRegion.1
    isOpen_isPreconnected_footRegion.2 (x := fun u : H => (u : ℂ))
    (y := fun u : H => loopFoot (num u)) Subtype.val_injective
    (fun u v e => Subtype.ext (hnumJ u.2 v.2 (by
      simpa [loopFoot] using congrArg Complex.re e)))
    (fun u => mem_footRegion_of_hole (hH _ u.2)) (fun u => loopFoot_mem_footRegion (hnumI u.2))
  obtain ⟨Φ, hΦs, hΦ1, hΦ⟩ := exists_tallLift φ (L := L) (by linarith)
  have hΦc : Disjoint Φ.support (GraphClasper.tubeCores edgeTubes) := by
    rw [tubeCores_edgeTubes, disjoint_left]
    exact fun p hp => notMem_claspCores_of_foot (hφs (hΦs hp).2)
  obtain ⟨A, hAs, hA⟩ := isSupportedExchange_edge.exists_isotopy Φ hΦc
  obtain ⟨B, hBs, hB⟩ := isSupportedExchange_edge.exists_isotopy P
    (by rwa [tubeCores_edgeTubes])
  -- where the carried motions are
  have hM : ∀ q ∈ (A.trans B).support,
      q ∈ edgeSupport ∨ q.2 ∈ footRegion ∧ |q.1| ≤ 2 * L := by
    rw [SupportedIsotopy.trans_support, hAs, hBs]
    rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · by_cases he : p ∈ edgeSupport
      · exact Or.inl (claspSurgery_mapsTo he (notMem_claspCores_of_foot (hφs (hΦs hp).2)))
      · rw [isSupportedExchange_edge.apply_of_notMem p he]
        exact Or.inr ⟨hφs (hΦs hp).2, abs_le.2 (hΦs hp).1⟩
    · exact Or.inl (claspSurgery_mapsTo (flip_tubeRegion_subset (hP1 hp))
        fun hc => disjoint_left.1 hP2 hp hc)
  obtain ⟨M, hMs, hMψ, -⟩ := (A.trans B).exists_push (I := 𝓘(ℝ, ℝ × ℂ)) (j := ψ.toFun 1)
    isOpen_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) (ψ.contMDiff 1).contMDiffOn
    (LeftInverse.injective (ψ.left_inv 1)).injOn (fun x _ => ψ.bijective_mfderiv 1 x)
    (subset_univ _)
  -- the points of a line after all the motions
  have hrun : ∀ (h : ℝ) (u : ℂ), u ∈ footRegion →
      ((M.trans V).trans S).toFun 1 (ψ.toFun 1 (claspSurgery (h, u))) =
        S.toFun 1 ((V.toFun 1 ∘ ψ.toFun 1)
          (claspSurgery (P.toFun 1 (Φ.toFun 1 (h, u))))) := by
    intro h u hu
    have hc : ((h, u) : ℝ × ℂ) ∉ claspCores := notMem_claspCores_of_foot hu
    have hc' : Φ.toFun 1 (h, u) ∉ claspCores := by
      by_cases hm : ((h, u) : ℝ × ℂ) ∈ Φ.support
      · exact notMem_claspCores_of_foot (hφs (hΦs (Φ.mapsTo_support 1 hm)).2)
      · rwa [Φ.fixed 1 _ hm]
    simp only [SupportedIsotopy.trans_toFun, comp_apply, hMψ 1 _ (mem_univ _)]
    rw [hA 1 _ (by rwa [tubeCores_edgeTubes]), hB 1 _ (by rwa [tubeCores_edgeTubes])]
  have hW : ((M.trans V).trans S).support ⊆ Icc (-D) D ×ˢ univ := by
    simp only [SupportedIsotopy.trans_support, hMs]
    rintro x ((⟨q, hq, rfl⟩ | hx) | hx) <;> refine ⟨abs_le.1 ?_, mem_univ _⟩
    · have h1 : |q.1| ≤ 2 * L := (hM q hq).elim
        (fun h => (edgeSupport_bounds h).1.trans (by linarith)) And.right
      have h2 := abs_le.1 (hψd 1 q)
      obtain ⟨h3, h4⟩ := abs_le.1 h1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact (hbd x (Or.inl (Or.inr hx))).trans (by linarith)
    · exact (hbd x (Or.inr hx)).trans (by linarith)
  have hclear : ∀ (k : Fin 3), k ≠ 0 → ∀ q : ℝ × ℂ,
      (q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
      ψ.toFun 1 (slotRot k q) ∉ M.support ∧ ψ.toFun 1 (slotRot k q) ∉ S.support := by
    intro k hk q hq
    have hq' : ‖q.2 - 1‖ ≤ 21 / 10 ∨ q.2 ∈ band :=
      hq.imp (fun h => (tubeRegion_bounds h).2.2.trans (by norm_num)) And.right
    refine ⟨fun hm => ?_, fun hm => notMem_windowRegion hk ?_ (hS hm)⟩
    · rw [hMs] at hm
      obtain ⟨x, hx, e⟩ := hm
      obtain rfl := LeftInverse.injective (ψ.left_inv 1) e
      rcases hM _ hx with h | ⟨h, -⟩
      · exact slotRot_notMem_edgeSupport hk hq h
      · have h' : (33 / 10 : ℝ) < (slotRot k q).2.re := h.2
        linarith [re_le_of_slotCoord hk (ζ := (slotRot k q).2) (by rwa [slotCoord_slotRot])]
    · rw [hψ2, slotCoord_slotRot]
      exact hq.imp (fun h => by rw [(tube_slot_spec h).2.2.1]; exact one_ne_zero) And.right
  refine ⟨(M.trans V).trans S, num, hW, fun q hq => ?_, hnumI, hnumJ,
    fun u h1 h2 h => ?_, fun u hu => ?_⟩
  · have hq' : q ∈ tubeRegion ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band :=
      hq.imp_left fun ⟨t, ht⟩ => ht ▸ stdTube_mem_tubeRegion t (by norm_num)
    simp only [SupportedIsotopy.trans_support, mem_union, not_or]
    refine ⟨⟨⟨?_, fun hm => ?_⟩, ?_⟩, ⟨?_, fun hm => ?_⟩, ?_⟩
    · exact hψ1' q hq' ▸ (hclear 1 (by decide) q hq').1
    · rcases hq with ⟨t, rfl⟩ | ⟨-, hb⟩
      · exact ((hVclear _ hm).2 t).1 rfl
      · exact (hVclear _ hm).1 1 (by decide) (by rwa [slotCoord_slotRot])
    · exact hψ1' q hq' ▸ (hclear 1 (by decide) q hq').2
    · exact hψ2' q hq' ▸ (hclear 2 (by decide) q hq').1
    · rcases hq with ⟨t, rfl⟩ | ⟨-, hb⟩
      · exact ((hVclear _ hm).2 t).2 rfl
      · exact (hVclear _ hm).1 2 (by decide) (by rwa [slotCoord_slotRot])
    · exact hψ2' q hq' ▸ (hclear 2 (by decide) q hq').2
  · have he : ((h, u) : ℝ × ℂ) ∉ edgeSupport := fun he => by
      rcases (edgeSupport_bounds he).2 with e | e
      · exact absurd e (not_le.2 h1)
      · exact absurd e (not_le.2 h2)
    refine ⟨isSupportedExchange_edge.apply_of_notMem _ he, ?_⟩
    have hfix : (A.trans B).toFun 1 (h, u) = (h, u) := (A.trans B).fixed 1 _ fun hm => by
      rcases hM _ hm with e | ⟨⟨e, -⟩, -⟩
      · exact he e
      · rw [mem_ball, dist_eq_norm, norm_sub_rev] at e
        linarith
    simp only [SupportedIsotopy.trans_toFun] at hfix ⊢
    rw [hMψ 1 _ (mem_univ _), SupportedIsotopy.trans_toFun, hfix]
    rw [S.fixed 1 _ fun hm => ?_, hV2, hψ2]
    obtain ⟨-, -, hw, -⟩ := hS hm
    rw [hV2, hψ2] at hw
    linarith
  · have hX := hnumI hu
    have huF := mem_footRegion_of_hole (hH u hu)
    obtain ⟨l1, l2, l3⟩ := hlines (V.toFun 1 ∘ ψ.toFun 1)
      (fun p => by rw [comp_apply, hV2, hψ2])
      (fun q hq => by rw [comp_apply, hψt q hq, hVt q hq]) (num u) hX
    -- either the line follows a loop or it stands still to the right of the passes
    have hcase : ∀ h, (|h| ≤ L ∧ Φ.toFun 1 (h, u) = (h, loopFoot (num u))) ∨
        33 / 20 < (((M.trans V).trans S).toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2.re := by
      intro h
      by_cases hh : |h| ≤ L
      · exact Or.inl ⟨hh, by rw [hΦ 1 h u hh]; exact congrArg _ (hφ ⟨u, hu⟩)⟩
      · refine Or.inr ?_
        rw [hrun h u huF]
        set q := Φ.toFun 1 (h, u) with hq
        have hq1 : ¬ |q.1| ≤ D₀ := by
          rw [hq, hΦ1]
          exact fun h' => hh (h'.trans (by linarith))
        have hq2 : q.2 ∈ footRegion := by
          by_cases hm : ((h, u) : ℝ × ℂ) ∈ Φ.support
          · exact hφs (hΦs (Φ.mapsTo_support 1 hm)).2
          · rw [hq, Φ.fixed 1 _ hm]
            exact huF
        have he : q ∉ edgeSupport := fun he =>
          hq1 ((edgeSupport_bounds he).1.trans (by linarith))
        rw [P.fixed 1 q fun hm => he (flip_tubeRegion_subset (hP1 hm)),
          isSupportedExchange_edge.apply_of_notMem q he, comp_apply,
          ψ.fixed 1 q fun hm => hq1 (hbd q (Or.inl (Or.inl hm))),
          V.fixed 1 q fun hm => hq1 (hbd q (Or.inl (Or.inr hm))),
          S.fixed 1 q fun hm => hq1 (hbd q (Or.inr hm))]
        have : (33 / 10 : ℝ) < q.2.re := hq2.2
        linarith
    refine ⟨fun h hc1 hc2 => ?_, fun k r hr => ?_, fun h hc1 hc2 => ?_, fun h hc1 hc2 => ?_⟩
    · rcases hcase h with ⟨-, e⟩ | e
      · rw [hrun h u huF, e] at hc1 hc2 ⊢
        obtain ⟨k, hk, -⟩ := l1 h hc1.le hc2
        exact ⟨k, hk⟩
      · linarith
    · have hh : |rootTime k (num u) r| ≤ 1 := by
        obtain ⟨r1, r2⟩ := loopRadius_bounds (X := num u)
          ⟨by linarith [hX.1], by linarith [hX.2]⟩
        rw [rootTime, abs_div, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < loopRadius (num u)),
          abs_of_pos (by norm_num : (0 : ℝ) < 100), div_le_one (by norm_num)]
        nlinarith [Real.abs_sin_le_one (passAngle k (passInverse r))]
      refine ⟨rootTime k (num u) r, abs_le.1 (hh.trans (by linarith)), ?_⟩
      rw [hrun _ u huF, hΦ 1 _ u (hh.trans (by linarith)), hφ ⟨u, hu⟩]
      exact l2 k r (hr.trans (by norm_num))
    · have hre := (re_le_of_slotCoord (k := 1) (by decide)
        (Or.inl ((interior_subset hc2).1.trans (by norm_num)))).trans
          (by norm_num : (8 / 5 : ℝ) ≤ 33 / 20)
      rcases hcase h with ⟨-, e⟩ | e
      · rw [hrun h u huF, e] at hc1 hc2 hre ⊢
        exact slotCoord_mem_capDisc_of_lt (l3 h hre) hc1 (interior_subset hc2)
      · linarith
    · have hre := (re_le_of_slotCoord (k := 2) (by decide)
        (Or.inl ((interior_subset hc2).1.trans (by norm_num)))).trans
          (by norm_num : (8 / 5 : ℝ) ≤ 33 / 20)
      rcases hcase h with ⟨-, e⟩ | e
      · rw [hrun h u huF, e] at hc1 hc2 hre ⊢
        exact slotCoord_mem_capDisc_of_gt (l3 h hre) hc1 (interior_subset hc2)
      · linarith

end Clasper.RootedSlab
