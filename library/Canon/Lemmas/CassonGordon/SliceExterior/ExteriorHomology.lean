/-
The homology of the exterior of a slice disc.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.ConicalPlane
import Canon.Lemmas.CassonGordon.SliceExterior.CutFunction
import Canon.Lemmas.SingularHomology.Basic

/-!
# The homology of the exterior of a slice disc

For a cut function `G` of a conical tube the complement of the plane deforms into the exterior of
the disc, keeping it: first squeeze radially, which keeps the values of `G`, then push the points
near the plane outwards in the fibres of the tube, which keeps the depth.  So the exterior is path
connected, the phase of `G` is bijective on its first homology and it has no homology above
degree one.

## Main results

* `Knot.ConicalTube.CutFunction.pathConnectedSpace_exterior`.
* `Knot.ConicalTube.CutFunction.bijective_map_phase`.
* `Knot.ConicalTube.CutFunction.subsingleton_homology_exterior`.
-/

open Set Metric Function Filter CategoryTheory AlgebraicTopology unitInterval
open SingularHomology (integralH1)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.ConicalTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

theorem depth_le_depth (E : ConicalTube K) {x y : EuclideanSpace ℝ (Fin 4)} (h : ‖x‖ ≤ ‖y‖) :
    E.depth y ≤ E.depth x :=
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (by nlinarith [norm_nonneg x]) E.depthDen_pos.le)

namespace CutFunction

variable {E : ConicalTube K} (G : CutFunction E)

/-- Near the plane the cut function is the fibre coordinate of the tube. -/
theorem tube_coord {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖G.toFun y‖ < 1 / 4) :
    y ∈ E.openPartialHomeomorph.target ∧ (E.openPartialHomeomorph.symm y).2 = G.toFun y ∧
      E.toFun (E.openPartialHomeomorph.symm y) = y := by
  obtain ⟨z, w, hw, rfl⟩ := G.mem_tube y hy
  have hs : (z, w) ∈ E.openPartialHomeomorph.source :=
    ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩
  have h := E.openPartialHomeomorph.left_inv hs
  refine ⟨E.openPartialHomeomorph.map_source hs, ?_, ?_⟩
  · rw [show E.toFun (z, w) = E.openPartialHomeomorph (z, w) from rfl, h,
      show E.openPartialHomeomorph (z, w) = E.toFun (z, w) from rfl,
      G.apply_tube z w (by linarith)]
  · rw [show E.toFun (z, w) = E.openPartialHomeomorph (z, w) from rfl, h]
    rfl

/-- A point of the tube lies in the ball exactly over the disc. -/
theorem norm_apply_le_one_iff (E : ConicalTube K) {z w : ℂ} (hw : ‖w‖ < 1) :
    ‖E.toFun (z, w)‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rcases le_or_gt (1 - E.δ) ‖z‖ with h | h
  · rw [E.norm_apply h hw]
  · exact iff_of_true ((E.norm_le z w h.le hw).trans (by linarith [E.δ_pos]))
      (by linarith [E.δ_pos])

/-- The plane is the zero set. -/
theorem apply_eq_zero_iff (y : EuclideanSpace ℝ (Fin 4)) :
    G.toFun y = 0 ↔ y ∈ range E.plane := by
  rw [E.mem_range_plane_iff]
  refine ⟨fun h => ?_, fun ⟨z, hz⟩ => by rw [← hz, G.apply_tube z 0 (by simp)]⟩
  obtain ⟨z, w, hw, rfl⟩ := G.mem_tube y (by rw [h]; simp)
  rw [G.apply_tube z w (by linarith)] at h
  exact ⟨z, by rw [h]⟩

theorem apply_ne_zero (y : ↥(range E.plane)ᶜ) : G.toFun y.1 ≠ 0 :=
  fun h => y.2 ((G.apply_eq_zero_iff _).1 h)

theorem norm_pos (y : ↥(range E.plane)ᶜ) : 0 < ‖G.toFun y.1‖ :=
  norm_pos_iff.2 (G.apply_ne_zero y)

/-- The radial squeeze of the complement of the plane. -/
theorem exists_squeeze :
    ∃ S : C(I × ↥(range E.plane)ᶜ, ↥(range E.plane)ᶜ), (∀ y, S (0, y) = y) ∧
      (∀ t y, G.toFun (S (t, y)).1 = G.toFun y.1) ∧
      (∀ t y, ‖(S (t, y)).1‖ ≤ ‖y.1‖) ∧ ∀ y, ‖(S (1, y)).1‖ ≤ 1 - E.δ / 2 := by
  set a := 1 - E.δ / 2 with ha
  have ha0 : 0 < a := by linarith [E.δ_lt_one]
  set c : I × EuclideanSpace ℝ (Fin 4) → ℝ := fun p =>
    ((1 - (p.1 : ℝ)) * max ‖p.2‖ a + (p.1 : ℝ) * a) / max ‖p.2‖ a with hcdef
  have hm : ∀ y : EuclideanSpace ℝ (Fin 4), 0 < max ‖y‖ a := fun y => lt_max_of_lt_right ha0
  have hc0 : ∀ p, 0 < c p := fun p => div_pos (by
    nlinarith [p.1.2.1, p.1.2.2, hm p.2, le_max_right ‖p.2‖ a]) (hm p.2)
  have hc1 : ∀ p, c p ≤ 1 := fun p => (div_le_one (hm p.2)).2 (by
    nlinarith [p.1.2.1, le_max_right ‖p.2‖ a])
  have hcG : ∀ p : I × EuclideanSpace ℝ (Fin 4), G.toFun (c p • p.2) = G.toFun p.2 := fun p => by
    rcases le_or_gt ‖p.2‖ a with h | h
    · have h1 : c p = 1 := by
        simp only [hcdef, max_eq_right h]
        field_simp
        ring
      rw [h1, one_smul]
    · have hn : ‖c p • p.2‖ = (1 - (p.1 : ℝ)) * ‖p.2‖ + (p.1 : ℝ) * a := by
        rw [norm_smul, Real.norm_of_nonneg (hc0 p).le]
        simp only [hcdef, max_eq_left h.le]
        field_simp [(ha0.trans h).ne']
      rw [← G.radial _ (show 1 - E.δ / 2 ≤ ‖c p • p.2‖ by
        rw [hn, ← ha]; nlinarith [p.1.2.1, p.1.2.2]), ← G.radial p.2 h.le, smul_smul]
      congr 2
      rw [norm_smul, Real.norm_of_nonneg (hc0 p).le, mul_inv, mul_comm (c p)⁻¹, mul_assoc,
        inv_mul_cancel₀ (hc0 p).ne', mul_one]
  have hcc : Continuous c := by
    refine Continuous.div ?_ (by fun_prop) fun p => (hm p.2).ne'
    fun_prop
  refine ⟨⟨fun p => ⟨c (p.1, p.2.1) • p.2.1, fun h => p.2.2 ((G.apply_eq_zero_iff _).1
    ((hcG (p.1, p.2.1)).symm.trans ((G.apply_eq_zero_iff _).2 h)))⟩, ?_⟩, fun y => ?_,
    fun t y => hcG (t, y.1), fun t y => ?_, fun y => ?_⟩
  · exact ((hcc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  · refine Subtype.ext ?_
    show c (0, y.1) • y.1 = y.1
    have h1 : c (0, y.1) = 1 := by
      simp only [hcdef, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero,
        div_self (hm y.1).ne']
    rw [h1, one_smul]
  · show ‖c (t, y.1) • y.1‖ ≤ ‖y.1‖
    rw [norm_smul, Real.norm_of_nonneg (hc0 _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc1 _)
  · show ‖c (1, y.1) • y.1‖ ≤ a
    rw [norm_smul, Real.norm_of_nonneg (hc0 _).le]
    simp only [hcdef, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, div_mul_eq_mul_div]
    rw [div_le_iff₀ (hm _)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) ha0.le

/-- The push in the fibres of the tube. -/
theorem exists_push :
    ∃ P : C(I × ↥(range E.plane)ᶜ, ↥(range E.plane)ᶜ), (∀ y, P (0, y) = y) ∧
      (∀ t y, E.depth (P (t, y)).1 = E.depth y.1) ∧
      (∀ t y, ‖G.toFun y.1‖ ≤ ‖G.toFun (P (t, y)).1‖) ∧
      (∀ t y, ‖G.toFun y.1‖ • G.toFun (P (t, y)).1 =
        ‖G.toFun (P (t, y)).1‖ • G.toFun y.1) ∧
      ∀ y, 1 / 8 ≤ ‖G.toFun (P (1, y)).1‖ := by
  classical
  let e := E.openPartialHomeomorph
  let μ : I × ↥(range E.plane)ᶜ → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * ‖G.toFun p.2.1‖ + (p.1 : ℝ) * max ‖G.toFun p.2.1‖ (1 / 8)
  have hμ0 : ∀ p, ‖G.toFun p.2.1‖ ≤ μ p := fun p => by
    have := le_max_left ‖G.toFun p.2.1‖ (1 / 8)
    simp only [μ]
    nlinarith [p.1.2.1]
  have hμ1 : ∀ p, μ p ≤ max ‖G.toFun p.2.1‖ (1 / 8) := fun p => by
    have := le_max_left ‖G.toFun p.2.1‖ (1 / 8)
    simp only [μ]
    nlinarith [p.1.2.2]
  let v : I × ↥(range E.plane)ᶜ → EuclideanSpace ℝ (Fin 4) := fun p =>
    E.toFun ((e.symm p.2.1).1, (μ p / ‖G.toFun p.2.1‖) • (e.symm p.2.1).2)
  have hw : ∀ p : I × ↥(range E.plane)ᶜ, ‖G.toFun p.2.1‖ < 1 / 4 →
      ‖(μ p / ‖G.toFun p.2.1‖) • (e.symm p.2.1).2‖ = μ p ∧ μ p < 1 / 4 := fun p hp => by
    have h0 := G.norm_pos p.2
    refine ⟨?_, (hμ1 p).trans_lt (max_lt hp (by norm_num))⟩
    rw [norm_smul, (G.tube_coord hp).2.1,
      Real.norm_of_nonneg (div_nonneg (h0.le.trans (hμ0 p)) h0.le), div_mul_cancel₀ _ h0.ne']
  have hv : ∀ p : I × ↥(range E.plane)ᶜ, ‖G.toFun p.2.1‖ < 1 / 4 →
      E.depth (v p) = E.depth p.2.1 ∧ ‖G.toFun (v p)‖ = μ p ∧ (μ p = ‖G.toFun p.2.1‖ →
        v p = p.2.1) := fun p hp => by
    obtain ⟨hw1, hw2⟩ := hw p hp
    obtain ⟨-, h2, h3⟩ := G.tube_coord hp
    refine ⟨?_, ?_, fun h => ?_⟩
    · conv_rhs => rw [← h3]
      exact (E.depth_apply (by rw [hw1]; linarith)).trans
        (E.depth_apply (z := (e.symm p.2.1).1) (w := (e.symm p.2.1).2)
          (by rw [h2]; linarith)).symm
    · simp only [v]
      rw [G.apply_tube _ _ (by rw [hw1]; linarith), hw1]
    · simp only [v]
      rw [h, div_self (G.norm_pos p.2).ne', one_smul]
      exact h3
  let Q : I × ↥(range E.plane)ᶜ → EuclideanSpace ℝ (Fin 4) := fun p =>
    if ‖G.toFun p.2.1‖ < 1 / 4 then v p else p.2.1
  have hQv : ∀ p, ‖G.toFun p.2.1‖ < 1 / 4 → Q p = v p := fun p hp => if_pos hp
  have hQid : ∀ p, 1 / 8 ≤ ‖G.toFun p.2.1‖ → Q p = p.2.1 := fun p hp => by
    by_cases h : ‖G.toFun p.2.1‖ < 1 / 4
    · rw [hQv p h]
      refine (hv p h).2.2 ?_
      simp only [μ, max_eq_left hp]
      ring
    · exact if_neg h
  have hQ : ∀ p, E.depth (Q p) = E.depth p.2.1 ∧ ‖G.toFun p.2.1‖ ≤ ‖G.toFun (Q p)‖ := fun p => by
    by_cases h : ‖G.toFun p.2.1‖ < 1 / 4
    · rw [hQv p h, (hv p h).2.1]
      exact ⟨(hv p h).1, hμ0 p⟩
    · rw [hQid p (by linarith)]
      exact ⟨rfl, le_rfl⟩
  have hmem : ∀ p, Q p ∈ (range E.plane)ᶜ := fun p h => by
    have h1 := (hQ p).2
    rw [(G.apply_eq_zero_iff _).2 h, norm_zero] at h1
    linarith [G.norm_pos p.2]
  have hn : Continuous fun p : I × ↥(range E.plane)ᶜ => ‖G.toFun p.2.1‖ :=
    (G.contDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)).norm
  have hμc : Continuous μ := by
    simp only [μ]
    fun_prop
  have hQc : Continuous Q := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    rcases lt_or_ge ‖G.toFun p.2.1‖ (1 / 4) with h | h
    · have hO : {q : I × ↥(range E.plane)ᶜ | ‖G.toFun q.2.1‖ < 1 / 4} ∈ 𝓝 p :=
        (isOpen_lt hn continuous_const).mem_nhds h
      refine ContinuousAt.congr ?_ (eventually_of_mem hO fun q hq => (hQv q hq).symm)
      have hsym : ContinuousAt (fun q : I × ↥(range E.plane)ᶜ => e.symm q.2.1) p :=
        (e.continuousAt_symm (G.tube_coord h).1).comp
          (f := fun q : I × ↥(range E.plane)ᶜ => q.2.1)
          (continuous_subtype_val.comp continuous_snd).continuousAt
      have hT : ContinuousAt E.toFun
          ((e.symm p.2.1).1, (μ p / ‖G.toFun p.2.1‖) • (e.symm p.2.1).2) :=
        E.contDiffOn.continuousOn.continuousAt ((isOpen_univ.prod isOpen_ball).mem_nhds
          ⟨mem_univ _, mem_ball_zero_iff.2 (by rw [(hw p h).1]; linarith [(hw p h).2])⟩)
      exact hT.comp (f := fun q : I × ↥(range E.plane)ᶜ =>
        ((e.symm q.2.1).1, (μ q / ‖G.toFun q.2.1‖) • (e.symm q.2.1).2)) (hsym.fst.prodMk
          ((hμc.continuousAt.div hn.continuousAt (G.norm_pos p.2).ne').smul hsym.snd))
    · have hO : {q : I × ↥(range E.plane)ᶜ | 1 / 8 < ‖G.toFun q.2.1‖} ∈ 𝓝 p :=
        (isOpen_lt continuous_const hn).mem_nhds (show 1 / 8 < ‖G.toFun p.2.1‖ by linarith)
      exact (continuous_subtype_val.comp continuous_snd).continuousAt.congr
        (eventually_of_mem hO fun q hq => (hQid q (le_of_lt hq)).symm)
  refine ⟨⟨fun p => ⟨Q p, hmem p⟩, hQc.subtype_mk _⟩, fun y => Subtype.ext ?_,
    fun t y => (hQ (t, y)).1, fun t y => (hQ (t, y)).2, fun t y => ?_, fun y => ?_⟩
  · show Q (0, y) = y.1
    by_cases h : ‖G.toFun y.1‖ < 1 / 4
    · rw [hQv (0, y) h]
      exact (hv (0, y) h).2.2 (by simp [μ])
    · exact hQid (0, y) (by show (1 : ℝ) / 8 ≤ ‖G.toFun y.1‖; linarith)
  · show ‖G.toFun y.1‖ • G.toFun (Q (t, y)) = ‖G.toFun (Q (t, y))‖ • G.toFun y.1
    by_cases h : ‖G.toFun y.1‖ < 1 / 4
    · rw [hQv (t, y) h, (hv (t, y) h).2.1]
      simp only [v]
      rw [G.apply_tube _ _ (by rw [(hw (t, y) h).1]; linarith [(hw (t, y) h).2]),
        (G.tube_coord h).2.1, smul_smul, mul_div_cancel₀ _ (G.norm_pos y).ne']
    · rw [hQid (t, y) (by show (1 : ℝ) / 8 ≤ ‖G.toFun y.1‖; linarith)]
  · show (1 : ℝ) / 8 ≤ ‖G.toFun (Q (1, y))‖
    by_cases h : ‖G.toFun y.1‖ < 1 / 4
    · rw [hQv (1, y) h, (hv (1, y) h).2.1]
      simp [μ]
    · rw [hQid (1, y) (by show (1 : ℝ) / 8 ≤ ‖G.toFun y.1‖; linarith)]
      show (1 : ℝ) / 8 ≤ ‖G.toFun y.1‖
      linarith

theorem mem_compl_range_plane {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ G.exterior) :
    y ∈ (range E.plane)ᶜ :=
  fun h => G.apply_ne_zero_of_mem_exterior hy ((G.apply_eq_zero_iff _).2 h)

/-- The exterior in the complement of the plane. -/
def exteriorIncl : C(↥G.exterior, ↥(range E.plane)ᶜ) :=
  ⟨inclusion fun _ => G.mem_compl_range_plane, continuous_inclusion _⟩

/-- **The complement of the plane deforms into the exterior.** -/
theorem exists_exteriorHomotopyEquiv :
    ∃ e : ContinuousMap.HomotopyEquiv ↥G.exterior ↥(range E.plane)ᶜ, e.toFun = G.exteriorIncl := by
  obtain ⟨S, hS0, hSG, hSn, hS1⟩ := G.exists_squeeze
  obtain ⟨P, hP0, hPd, hPG, -, hP1⟩ := G.exists_push
  let H : C(I × ↥(range E.plane)ᶜ, ↥(range E.plane)ᶜ) :=
    P.comp (ContinuousMap.fst.prodMk S)
  have hH0 : ∀ y, H (0, y) = y := fun y => (congrArg (fun z => P (0, z)) (hS0 y)).trans (hP0 y)
  have hH1 : ∀ y, (H (1, y)).1 ∈ G.exterior := fun y => by
    show (1 : ℝ) / 2 ≤ G.level (P (1, S (1, y))).1
    rw [level, hPd, depth, E.depthProfile_of_le (norm_nonneg _) (hS1 y), one_mul,
      Real.smoothTransition.one_of_one_le (by nlinarith [hP1 (S (1, y))])]
    norm_num
  have hstay : ∀ t, ∀ x ∈ G.exterior, ∀ (hx : x ∈ (range E.plane)ᶜ),
      (H (t, ⟨x, hx⟩)).1 ∈ G.exterior := fun t x hxe hx => by
    refine le_trans (show (1 : ℝ) / 2 ≤ G.level x from hxe) ?_
    show G.level x ≤ G.level (P (t, S (t, ⟨x, hx⟩))).1
    rw [level, level, hPd]
    refine mul_le_mul (E.depth_le_depth (hSn t _)) (Real.smoothTransition.monotone ?_)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h1 := hPG t (S (t, ⟨x, hx⟩))
    rw [hSG] at h1
    nlinarith [norm_nonneg (G.toFun x)]
  let r : C(↥(range E.plane)ᶜ, ↥G.exterior) := ⟨fun y => ⟨(H (1, y)).1, hH1 y⟩,
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine ⟨⟨G.exteriorIncl, r, ContinuousMap.Homotopic.symm ?_,
    ContinuousMap.Homotopic.symm ?_⟩, rfl⟩
  · exact ⟨{ toFun := fun p => ⟨(H (p.1, G.exteriorIncl p.2)).1, hstay p.1 _ p.2.2 _⟩
             continuous_toFun := (continuous_subtype_val.comp (H.continuous.comp
               (continuous_fst.prodMk (G.exteriorIncl.continuous.comp
                 continuous_snd)))).subtype_mk _
             map_zero_left := fun x => Subtype.ext (congrArg Subtype.val (hH0 _) :)
             map_one_left := fun _ => rfl }⟩
  · exact ⟨{ toFun := H
             map_zero_left := hH0
             map_one_left := fun _ => rfl }⟩

/-- The exterior is path connected. -/
theorem pathConnectedSpace_exterior : PathConnectedSpace ↥G.exterior := by
  obtain ⟨e, -⟩ := G.exists_exteriorHomotopyEquiv
  have : PathConnectedSpace ↥(range E.plane)ᶜ := isPathConnected_iff_pathConnectedSpace.1
    (_root_.CassonGordon.isPathConnected_compl_range_plane E.isClosedEmbedding_plane
      E.hasFlatChartAt_plane _root_.CassonGordon.isAcyclic_univ_of_contractibleSpace)
  refine ⟨(inferInstance : Nonempty ↥(range E.plane)ᶜ).map e.invFun, fun x y => ?_⟩
  obtain ⟨F⟩ := e.left_inv
  exact ⟨(F.evalAt x).symm.trans (((PathConnectedSpace.somePath (e.toFun x) (e.toFun y)).map
    e.invFun.continuous).trans (F.evalAt y))⟩

/-- The phase of the cut function off the plane. -/
def planePhase : C(↥(range E.plane)ᶜ, Circle) :=
  ⟨fun y => ⟨‖G.toFun y.1‖⁻¹ • G.toFun y.1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (G.norm_pos y).ne'])⟩,
    (((G.contDiff.continuous.comp continuous_subtype_val).norm.inv₀ fun y =>
      (G.norm_pos y).ne').smul (G.contDiff.continuous.comp continuous_subtype_val)).subtype_mk _⟩

/-- The phase of the cut function on the exterior. -/
def phase : C(↥G.exterior, Circle) := G.planePhase.comp G.exteriorIncl

theorem planePhase_meridian (a : Circle) : G.planePhase (E.meridian a) = a := by
  refine Subtype.ext ?_
  show ‖G.toFun (E.toFun (0, (a : ℂ) / 4))‖⁻¹ • G.toFun (E.toFun (0, (a : ℂ) / 4)) = (a : ℂ)
  rw [G.apply_tube _ _ (by rw [norm_div, Circle.norm_coe]; norm_num), norm_div, Circle.norm_coe,
    Complex.norm_ofNat, one_div, inv_inv, Complex.real_smul]
  push_cast
  ring

/-- **The phase is bijective on the first homology of the exterior.** -/
theorem bijective_map_phase : Bijective (integralH1.map G.phase) := by
  obtain ⟨e, he⟩ := G.exists_exteriorHomotopyEquiv
  have hi : Bijective (integralH1.map G.exteriorIncl) := by
    have h := (singularHomologyLinearEquivOfHomotopyEquiv
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).bijective
    rw [← he]
    exact h
  have h2 : ⇑(integralH1.map G.phase) =
      integralH1.map G.planePhase ∘ integralH1.map G.exteriorIncl :=
    funext fun c => SingularHomology.integralH1.map_comp_apply _ _ c
  rw [h2]
  exact (E.bijective_map_phase _ G.planePhase_meridian).comp hi

/-- **The exterior has no homology above degree one.** -/
theorem subsingleton_homology_exterior {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥G.exterior)) := by
  obtain ⟨e, -⟩ := G.exists_exteriorHomotopyEquiv
  have := E.subsingleton_homology_compl_plane hk
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) k e).toEquiv.subsingleton

end CutFunction

end Knot.ConicalTube

end
