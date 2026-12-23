/-
The roots over the ball off the disc deform into those over the exterior.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.ExteriorHomology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The roots over the punctured ball deform into those over the exterior

The deformation of the complement of the plane into the exterior of the disc, first squeezing and
then pushing, keeps the closed ball and multiplies the cut function by positive numbers, so it lifts
to the roots by multiplying them with the roots of these numbers.

## Main results

* `Knot.ConicalTube.CutFunction.exists_rootExteriorHomotopyEquiv`.
* `Knot.ConicalTube.CutFunction.bijective_map_rootExteriorIncl`.
-/

open Set Metric Function Filter CategoryTheory AlgebraicTopology unitInterval
open SingularHomology (integralH1)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.ConicalTube.CutFunction

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}
  (G : CutFunction E)

/-- A point inside the unit ball is one of positive depth. -/
theorem norm_lt_one_of_depth_eq {y : EuclideanSpace ℝ (Fin 4)} (h : E.depth y = 1) : ‖y‖ < 1 := by
  by_contra h'
  rw [depth, E.depthProfile_of_one_le (not_lt.1 h')] at h
  norm_num at h

/-- The deformation of the complement of the plane into the exterior, inside the ball. -/
theorem exists_ball_deformation :
    ∃ H : C(I × ↥(range E.plane)ᶜ, ↥(range E.plane)ᶜ), (∀ y, H (0, y) = y) ∧
      (∀ y, (H (1, y)).1 ∈ G.exterior) ∧ (∀ t y, y.1 ∈ G.exterior → (H (t, y)).1 ∈ G.exterior) ∧
      (∀ t y, ‖y.1‖ ≤ 1 → ‖(H (t, y)).1‖ ≤ 1) ∧
      ∀ t y, ‖G.toFun y.1‖ • G.toFun (H (t, y)).1 =
        ‖G.toFun (H (t, y)).1‖ • G.toFun y.1 := by
  obtain ⟨S, hS0, hSG, hSn, hS1⟩ := G.exists_squeeze
  obtain ⟨P, hP0, hPd, hPG, hPp, hP1⟩ := G.exists_push
  let sq : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let pu : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hsq : Continuous sq := continuous_projIcc.comp (by fun_prop)
  have hpu : Continuous pu := continuous_projIcc.comp (by fun_prop)
  let H : C(I × ↥(range E.plane)ᶜ, ↥(range E.plane)ᶜ) :=
    ⟨fun p => P (pu p.1, S (sq p.1, p.2)), P.continuous.comp ((hpu.comp continuous_fst).prodMk
      (S.continuous.comp ((hsq.comp continuous_fst).prodMk continuous_snd)))⟩
  have hsq1 : ∀ t : I, (1 : ℝ) / 2 ≤ t → sq t = 1 := fun t ht =>
    projIcc_of_right_le _ (by linarith)
  have hpu0 : ∀ t : I, (t : ℝ) ≤ 1 / 2 → pu t = 0 := fun t ht =>
    projIcc_of_le_left _ (by linarith)
  refine ⟨H, fun y => ?_, fun y => ?_, fun t y hy => ?_, fun t y hy => ?_, fun t y => ?_⟩
  · show P (pu 0, S (sq 0, y)) = y
    rw [hpu0 0 (by norm_num), hP0,
      show sq 0 = 0 from projIcc_of_le_left _ (by norm_num), hS0]
  · show (1 : ℝ) / 2 ≤ G.level (P (pu 1, S (sq 1, y))).1
    rw [hsq1 1 (by norm_num), show pu 1 = 1 from projIcc_of_right_le _ (by norm_num), level, hPd,
      depth, E.depthProfile_of_le (norm_nonneg _) (hS1 y), one_mul,
      Real.smoothTransition.one_of_one_le (by nlinarith [hP1 (S (1, y))])]
    norm_num
  · refine le_trans (show (1 : ℝ) / 2 ≤ G.level y.1 from hy) ?_
    show G.level y.1 ≤ G.level (P (pu t, S (sq t, y))).1
    rw [level, level, hPd]
    refine mul_le_mul (E.depth_le_depth (hSn (sq t) y)) (Real.smoothTransition.monotone ?_)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h1 := hPG (pu t) (S (sq t, y))
    rw [hSG] at h1
    nlinarith [norm_nonneg (G.toFun y.1)]
  · show ‖(P (pu t, S (sq t, y))).1‖ ≤ 1
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · rw [hpu0 t ht, hP0]
      exact (hSn _ y).trans hy
    · refine (norm_lt_one_of_depth_eq (E := E) ?_).le
      rw [hPd, hsq1 t ht.le, depth, E.depthProfile_of_le (norm_nonneg _) (hS1 y)]
  · show ‖G.toFun y.1‖ • G.toFun (P (pu t, S (sq t, y))).1 =
      ‖G.toFun (P (pu t, S (sq t, y))).1‖ • G.toFun y.1
    have h := hPp (pu t) (S (sq t, y))
    rwa [hSG] at h

variable (n : ℕ)

/-- The base point of a root off the disc. -/
def rootPuncturedBase : C(↥(G.rootPunctured n), ↥(range E.plane)ᶜ) :=
  ⟨fun q => ⟨q.1.1, fun h => q.2.2 (eq_zero_of_pow_eq_zero
    (q.2.1.2.trans ((G.apply_eq_zero_iff _).2 h)))⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

/-- The roots over the exterior among those off the disc. -/
def rootExteriorIncl (hn : n ≠ 0) : C(↥(G.rootExterior n), ↥(G.rootPunctured n)) :=
  ⟨inclusion (G.rootExterior_subset_punctured n hn), continuous_inclusion _⟩

/-- **The roots off the disc deform into those over the exterior.** -/
theorem exists_rootExteriorHomotopyEquiv (hn : n ≠ 0) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(G.rootExterior n) ↥(G.rootPunctured n),
      e.toFun = G.rootExteriorIncl n hn := by
  obtain ⟨H, hH0, hH1, hHe, hHb, hHp⟩ := G.exists_ball_deformation
  set b := G.rootPuncturedBase n
  let c : I × ↥(G.rootPunctured n) → ℝ := fun p =>
    (‖G.toFun (H (p.1, b p.2)).1‖ / ‖G.toFun p.2.1.1‖) ^ ((n : ℝ)⁻¹)
  have hpos : ∀ p : I × ↥(G.rootPunctured n),
      0 < ‖G.toFun (H (p.1, b p.2)).1‖ / ‖G.toFun p.2.1.1‖ :=
    fun p => div_pos (G.norm_pos _) (G.norm_pos (b p.2))
  have hcpow : ∀ p : I × ↥(G.rootPunctured n),
      (c p • p.2.1.2) ^ n = G.toFun (H (p.1, b p.2)).1 := fun p => by
    have hne : ‖G.toFun p.2.1.1‖ ≠ 0 := (G.norm_pos (b p.2)).ne'
    rw [smul_pow, Real.rpow_inv_natCast_pow (hpos p).le hn, p.2.2.1.2, div_eq_inv_mul,
      ← smul_smul]
    exact (congrArg (‖G.toFun p.2.1.1‖⁻¹ • ·) (hHp p.1 (b p.2)).symm).trans
      (inv_smul_smul₀ hne _)
  have hG : Continuous fun p : I × ↥(G.rootPunctured n) => ‖G.toFun (H (p.1, b p.2)).1‖ :=
    (G.contDiff.continuous.comp (continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (b.continuous.comp continuous_snd))))).norm
  have hcc : Continuous c :=
    (hG.div ((G.contDiff.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp
      continuous_snd))).norm) fun p => (G.norm_pos (b p.2)).ne').rpow_const
      fun p => Or.inl (hpos p).ne'
  let L : C(I × ↥(G.rootPunctured n), ↥(G.rootPunctured n)) :=
    ⟨fun p => ⟨((H (p.1, b p.2)).1, c p • p.2.1.2), ⟨hHb _ _ p.2.2.1.1, hcpow p⟩,
      smul_ne_zero (Real.rpow_pos_of_pos (hpos p) _).ne' p.2.2.2⟩,
      ((continuous_subtype_val.comp (H.continuous.comp
        (continuous_fst.prodMk (b.continuous.comp continuous_snd)))).prodMk
        (hcc.smul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩
  have hL0 : ∀ q, L (0, q) = q := fun q => by
    refine Subtype.ext (Prod.ext (congrArg Subtype.val (hH0 (b q))) ?_)
    show c (0, q) • q.1.2 = q.1.2
    simp only [c]
    rw [show (H (0, b q)).1 = q.1.1 from congrArg Subtype.val (hH0 (b q)),
      div_self (show ‖G.toFun q.1.1‖ ≠ 0 from (G.norm_pos (b q)).ne'), Real.one_rpow, one_smul]
  let r : C(↥(G.rootPunctured n), ↥(G.rootExterior n)) :=
    ⟨fun q => ⟨(L (1, q)).1, hH1 (b q), (L (1, q)).2.1.2⟩,
      (continuous_subtype_val.comp (L.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine ⟨⟨G.rootExteriorIncl n hn, r, ContinuousMap.Homotopic.symm ?_,
    ContinuousMap.Homotopic.symm ?_⟩, rfl⟩
  · exact ⟨{ toFun := fun p => ⟨(L (p.1, G.rootExteriorIncl n hn p.2)).1,
               hHe p.1 (b (G.rootExteriorIncl n hn p.2)) p.2.2.1,
               (L (p.1, G.rootExteriorIncl n hn p.2)).2.1.2⟩
             continuous_toFun := (continuous_subtype_val.comp (L.continuous.comp
               (continuous_fst.prodMk ((G.rootExteriorIncl n hn).continuous.comp
                 continuous_snd)))).subtype_mk _
             map_zero_left := fun x => Subtype.ext (congrArg Subtype.val (hL0 _) :)
             map_one_left := fun _ => rfl }⟩
  · exact ⟨{ toFun := L
             map_zero_left := hL0
             map_one_left := fun _ => rfl }⟩

/-- The roots over the exterior carry the first homology of those off the disc. -/
theorem bijective_map_rootExteriorIncl (hn : n ≠ 0) :
    Bijective (integralH1.map (G.rootExteriorIncl n hn)) := by
  obtain ⟨e, he⟩ := G.exists_rootExteriorHomotopyEquiv n hn
  rw [← he]
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).bijective

end Knot.ConicalTube.CutFunction
