/-
Moving the points of a level onto the line of the diagram without crossing a circle.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.ImageFamily
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.MovePoints
import Canon.Lemmas.Tangle.LevelStraighten
import Canon.Lemmas.Tangle.VerticalWindow

/-!
# The points of a level on the line of the diagram

The points of a regular level of a tangle that stays away from the circle about `(x₀, 0)` of
radius `r` near the level are moved onto the line `y = 0`, none to the left of the disc of the
circle, by an isotopy that stays away from the circle.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.OffRing`
* `FiniteTypeFoundations.RelativeKirby.exists_onLine_family`
-/

open Set Filter Topology Function Real Module
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

open StatementNotions.BlowDown

/-- The coordinate space of three real numbers. -/
private abbrev P3 : Type := ℝ × ℝ × ℝ

variable {a k : ℕ} {x₀ r z₁ d : ℝ}

/-- At the heights within `d` of `z₁` the tangle stays off the circle about `(x₀, 0)` of radius
`r`. -/
def OffRing (R : TangleB a k) (x₀ r z₁ d : ℝ) : Prop :=
  ∀ p ∈ R.carrier, |p.2.2 - z₁| ≤ d → (p.1 - x₀) ^ 2 + p.2.1 ^ 2 ≠ r ^ 2

/-- A map of the plane at every height. -/
def planeLift (G : ℝ → ℝ × ℝ → ℝ × ℝ) (q : P3) : P3 :=
  ((G q.2.2 (q.1, q.2.1)).1, (G q.2.2 (q.1, q.2.1)).2, q.2.2)

/-- The plane without the closed disc, inside the rectangle, is connected. -/
theorem isPreconnected_rectangle_diff_disc {w : ℝ} (hr : 0 < r) (hr1 : r < 1) (hrx : r < x₀)
    (hxw : x₀ + r < w) :
    IsPreconnected {q : ℝ × ℝ | (0 < q.1 ∧ q.1 < w ∧ -1 < q.2 ∧ q.2 < 1) ∧
      r ^ 2 < (q.1 - x₀) ^ 2 + q.2 ^ 2} := by
  set O := {q : ℝ × ℝ | (0 < q.1 ∧ q.1 < w ∧ -1 < q.2 ∧ q.2 < 1) ∧
    r ^ 2 < (q.1 - x₀) ^ 2 + q.2 ^ 2}
  obtain ⟨ρ, hρr, hρ⟩ := exists_between (lt_min hr1 (lt_min hrx (lt_sub_iff_add_lt'.2 hxw)))
  rw [lt_min_iff, lt_min_iff] at hρ
  obtain ⟨hρ1, hρx, hρw⟩ := hρ
  let γ : ℝ → ℝ × ℝ := fun t => (x₀ + ρ * cos t, ρ * sin t)
  have hin : ∀ t, γ t ∈ O := fun t => by
    have hc := abs_le.1 (abs_cos_le_one t)
    have hs := abs_le.1 (abs_sin_le_one t)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [γ]
    iterate 4 nlinarith
    rw [show (x₀ + ρ * cos t - x₀) ^ 2 + (ρ * sin t) ^ 2 = ρ ^ 2 by
      linear_combination ρ ^ 2 * sin_sq_add_cos_sq t]
    exact pow_lt_pow_left₀ hρr hr.le two_ne_zero
  refine isPreconnected_of_forall (γ 0) fun q hq => ?_
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hq
  -- the point in the plane of complex numbers
  set w' : ℂ := ⟨q.1 - x₀, q.2⟩
  have hn : ‖w'‖ ^ 2 = (q.1 - x₀) ^ 2 + q.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  have hwr : r < ‖w'‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hn ▸ h5)
  have hwpos : (0 : ℝ) < ‖w'‖ := hr.trans hwr
  have hre : ‖w'‖ * cos w'.arg = q.1 - x₀ := Complex.norm_mul_cos_arg w'
  have him : ‖w'‖ * sin w'.arg = q.2 := Complex.norm_mul_sin_arg w'
  refine ⟨segment ℝ q (γ w'.arg) ∪ range γ, union_subset ?_ (range_subset_iff.2 hin),
    Or.inr ⟨0, rfl⟩, Or.inl (left_mem_segment ℝ _ _), ?_⟩
  · rintro p ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨?_, ?_⟩
    · refine (((convex_Ioo (0 : ℝ) w).prod (convex_Ioo (-1 : ℝ) 1)) (x := q) ⟨⟨h1, h2⟩, h3, h4⟩
        (y := γ w'.arg) ?_ hu hv huv).elim fun e1 e2 => ⟨e1.1, e1.2, e2.1, e2.2⟩
      obtain ⟨⟨g1, g2, g3, g4⟩, -⟩ := hin w'.arg
      exact ⟨⟨g1, g2⟩, g3, g4⟩
    · simp only [γ, Prod.smul_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      rw [show u * q.1 + v * (x₀ + ρ * cos w'.arg) - x₀ =
          (u * ‖w'‖ + v * ρ) * cos w'.arg by
        linear_combination (-u) * hre + x₀ * huv,
        show u * q.2 + v * (ρ * sin w'.arg) = (u * ‖w'‖ + v * ρ) * sin w'.arg by
        linear_combination (-u) * him,
        show ((u * ‖w'‖ + v * ρ) * cos w'.arg) ^ 2 + ((u * ‖w'‖ + v * ρ) * sin w'.arg) ^ 2 =
          (u * ‖w'‖ + v * ρ) ^ 2 by
        linear_combination (u * ‖w'‖ + v * ρ) ^ 2 * sin_sq_add_cos_sq w'.arg]
      refine pow_lt_pow_left₀ ?_ hr.le two_ne_zero
      rcases hu.eq_or_lt with rfl | hu'
      · rw [zero_add] at huv
        subst huv
        linarith
      · nlinarith
  · have hγ : Continuous γ := by fun_prop
    exact (convex_segment q _).isPreconnected.union (γ w'.arg) (right_mem_segment ℝ _ _)
      ⟨w'.arg, rfl⟩ (isPreconnected_range hγ)

/-- **The points of a regular level on the line.**  A tangle that stays off the circle near a
regular level moves, staying off it, to one whose points at the level lie on the line `y = 0`,
to the right of the left end of the disc. -/
theorem exists_onLine_family (R : FramedTangleB a k) (hr : 0 < r) (hr1 : r < 1) (hrx : r < x₀)
    (hxw : x₀ + r < R.width) (hd : 0 < d) (hdz : d < z₁) (hzH : z₁ + d < R.height)
    (hoff : OffRing R.toTangleB x₀ r z₁ d)
    (hreg : ∀ j ∈ R.jets, j.1.2.2 = z₁ → j.2.2.2 ≠ 0) :
    ∃ F : ℝ → FramedTangleB a k, FramedTangleB.IsSmoothFamily F ∧
      TangleB.HasFixedEnds (fun s => (F s).toTangleB) ∧ IsImageUnder id R (F 0) ∧
      (∀ u, OffRing (F u).toTangleB x₀ r z₁ d) ∧
      ∀ j ∈ (F 1).jets, j.1.2.2 = z₁ → j.2.2.2 ≠ 0 ∧ j.1.2.1 = 0 ∧ x₀ - r < j.1.1 := by
  classical
  -- the points of the level
  have hlev : (R.toTangleB.levelJets 0 R.width z₁).Finite :=
    TangleB.finite_levelJets_of_snd_ne_zero (R.toTangleB.isClearLevel_zero_width z₁)
      fun j hj => hreg j hj.1 hj.2.1
  let P : Set (ℝ × ℝ) := (fun p : P3 => (p.1, p.2.1)) '' {p ∈ R.carrier | p.2.2 = z₁}
  have hP : P.Finite := by
    refine ((hlev.image Prod.fst).subset ?_).image _
    rintro p ⟨hp, hz⟩
    rw [R.toTangleB.carrier_eq_image_jets] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact ⟨j, ⟨hj, hz, R.toTangleB.fst_mem_Ioo_of_mem_jets hj⟩, rfl⟩
  have hPbox : ∀ q ∈ P, 0 < q.1 ∧ q.1 < R.width ∧ -1 < q.2 ∧ q.2 < 1 := by
    rintro _ ⟨p, ⟨hp, hz⟩, rfl⟩
    rcases R.toTangleB.mem_openBox_or_eq_endPoint hp with hb | ⟨e, he⟩
    · exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    · obtain ⟨h1, h2, h3, -⟩ := he ▸ R.toTangleB.endPoint_mem_endLines e
      exact ⟨h1, h2, show -1 < p.2.1 by rw [h3]; norm_num, show p.2.1 < 1 by rw [h3]; norm_num⟩
  have hPr : ∀ q ∈ P, (q.1 - x₀) ^ 2 + q.2 ^ 2 ≠ r ^ 2 := by
    rintro _ ⟨p, ⟨hp, hz⟩, rfl⟩
    exact hoff p hp (by rw [hz, sub_self, abs_zero]; exact hd.le)
  -- the two regions
  let Win : Set (ℝ × ℝ) := {q | (q.1 - x₀) ^ 2 + q.2 ^ 2 < r ^ 2}
  let Wout : Set (ℝ × ℝ) := {q | (0 < q.1 ∧ q.1 < R.width ∧ -1 < q.2 ∧ q.2 < 1) ∧
    r ^ 2 < (q.1 - x₀) ^ 2 + q.2 ^ 2}
  let W : Set (ℝ × ℝ) := {q | (0 < q.1 ∧ q.1 < R.width ∧ -1 < q.2 ∧ q.2 < 1) ∧
    (q.1 - x₀) ^ 2 + q.2 ^ 2 ≠ r ^ 2}
  have hWinW : Win ⊆ W := by
    intro q (hq : (q.1 - x₀) ^ 2 + q.2 ^ 2 < r ^ 2)
    have h1 : |q.1 - x₀| < r := abs_lt_of_sq_lt_sq (by nlinarith) hr.le
    have h2 : |q.2| < r := abs_lt_of_sq_lt_sq (by nlinarith) hr.le
    rw [abs_lt] at h1 h2
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, hq.ne⟩
  have hinconn : IsPreconnected Win := by
    refine Convex.isPreconnected fun p hp q hq u v hu hv huv => ?_
    have h1 : (p.1 - x₀) ^ 2 + p.2 ^ 2 < r ^ 2 := hp
    have h2 : (q.1 - x₀) ^ 2 + q.2 ^ 2 < r ^ 2 := hq
    show ((u • p + v • q).1 - x₀) ^ 2 + (u • p + v • q).2 ^ 2 < r ^ 2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    obtain rfl : v = 1 - u := by linarith
    rcases hu.eq_or_lt with rfl | hu'
    · simpa using h2
    nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (p.1 - q.1)),
      mul_nonneg (mul_nonneg hu hv) (sq_nonneg (p.2 - q.2))]
  have hoin : IsOpen Win := isOpen_lt (by fun_prop) continuous_const
  have hoout : IsOpen Wout := by
    refine IsOpen.inter ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))) (isOpen_lt continuous_const
          ((by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 - x₀) ^ 2 + q.2 ^ 2)))
  -- the two families
  have : Finite P := hP.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  let θ : P → ℝ := fun q => ((e q : ℕ) + 1 : ℝ) / (n + 1)
  have hθ0 : ∀ q, 0 < θ q ∧ θ q < 1 := fun q => by
    have h : ((e q : ℕ) : ℝ) < n := by exact_mod_cast (e q).2
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hθinj : Injective θ := fun q q' h => by
    simp only [θ, div_left_inj' (show (n : ℝ) + 1 ≠ 0 by positivity), add_left_inj,
      Nat.cast_inj] at h
    exact e.injective (Fin.ext h)
  have hsplit : ∀ q : P, ¬ ((q : ℝ × ℝ).1 - x₀) ^ 2 + (q : ℝ × ℝ).2 ^ 2 < r ^ 2 →
      (q : ℝ × ℝ) ∈ Wout := fun q hq =>
    ⟨hPbox q q.2, lt_of_le_of_ne (not_lt.1 hq) (Ne.symm (hPr q q.2))⟩
  have hE : 1 < finrank ℝ (ℝ × ℝ) := by simp
  obtain ⟨A, hA, hA1⟩ := exists_supportedFamily_forall_apply_eq hE hoin hinconn
    (ι := {q : P // (q : ℝ × ℝ) ∈ Win}) (x := fun q => ((q : P) : ℝ × ℝ))
    (y := fun q => (x₀ - r + 2 * r * θ q, 0))
    (fun q q' h => Subtype.ext (Subtype.ext h))
    (fun q q' h => by
      simp only [Prod.mk.injEq, and_true, add_right_inj] at h
      exact Subtype.ext (hθinj (mul_left_cancel₀ (by positivity) h)))
    (fun q => q.2) (fun q => by
      obtain ⟨h1, h2⟩ := hθ0 q
      show (x₀ - r + 2 * r * θ q - x₀) ^ 2 + (0 : ℝ) ^ 2 < r ^ 2
      nlinarith [mul_pos (mul_pos hr hr) h1, mul_pos (mul_pos hr hr) (sub_pos.2 h2),
        mul_pos (mul_pos hr hr) (mul_pos h1 (sub_pos.2 h2))])
  obtain ⟨B, hB, hB1⟩ := exists_supportedFamily_forall_apply_eq hE hoout
    (isPreconnected_rectangle_diff_disc hr hr1 hrx hxw)
    (ι := {q : P // (q : ℝ × ℝ) ∈ Wout}) (x := fun q => ((q : P) : ℝ × ℝ))
    (y := fun q => (x₀ + r + (R.width - x₀ - r) * θ q, 0))
    (fun q q' h => Subtype.ext (Subtype.ext h))
    (fun q q' h => by
      simp only [Prod.mk.injEq, and_true, add_right_inj] at h
      exact Subtype.ext (hθinj (mul_left_cancel₀ (by linarith) h)))
    (fun q => q.2) (fun q => by
      obtain ⟨h1, h2⟩ := hθ0 q
      have h3 : 0 < (R.width - x₀ - r) * θ q := mul_pos (by linarith) h1
      have h4 : (R.width - x₀ - r) * θ q < (R.width - x₀ - r) := mul_lt_of_lt_one_right
        (by linarith) h2
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only <;> nlinarith)
  have hWoutW : Wout ⊆ W := fun q hq => ⟨hq.1, hq.2.ne'⟩
  let Θ : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q => B t (A t q)
  have hΘ : Manifold.IsSupportedFamily W Θ := (hB.mono hWoutW).comp (hA.mono hWinW)
  have hΘ1 : ∀ q ∈ P, (Θ 1 q).2 = 0 ∧ x₀ - r < (Θ 1 q).1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := hθ0 ⟨q, hq⟩
    by_cases hin : q ∈ Win
    · have e1 : A 1 q = (x₀ - r + 2 * r * θ ⟨q, hq⟩, 0) := hA1 ⟨⟨q, hq⟩, hin⟩
      have e2 : Θ 1 q = A 1 q := hB.eq_of_notMem 1 fun h => by
        have h' : (A 1 q) ∈ Win := hA.mapsTo 1 hin
        exact lt_asymm h.2 h'
      rw [e2, e1]
      exact ⟨rfl, by simp only; nlinarith⟩
    · have e1 : B 1 q = (x₀ + r + (R.width - x₀ - r) * θ ⟨q, hq⟩, 0) :=
        hB1 ⟨⟨q, hq⟩, hsplit ⟨q, hq⟩ hin⟩
      have e2 : Θ 1 q = B 1 q := congrArg (B 1) (hA.eq_of_notMem 1 hin)
      rw [e2, e1]
      exact ⟨rfl, by simp only; nlinarith⟩
  -- the maps of the box
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let b : ℝ → ℝ := TangleB.levelBump z₁ d
  have hb : ContDiff ℝ ∞ b := TangleB.contDiff_levelBump z₁ d
  let H : ℝ → P3 → P3 := fun u => planeLift fun z => Θ (u * b z)
  let H' : ℝ → P3 → P3 := fun u => planeLift fun z => Θ' (u * b z)
  have hsm : ∀ Ψ : ℝ → ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ (uncurry Ψ) →
      ContDiff ℝ ∞ fun q : ℝ × P3 => planeLift (fun z => Ψ (q.1 * b z)) q.2 := by
    intro Ψ hΨ
    have h : ContDiff ℝ ∞ fun q : ℝ × P3 => Ψ (q.1 * b q.2.2.2) (q.2.1, q.2.2.1) :=
      hΨ.comp ((contDiff_fst.mul (hb.comp contDiff_snd.snd.snd)).prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))
    exact h.fst.prodMk (h.snd.prodMk contDiff_snd.snd.snd)
  have hH := hsm Θ hΘ.1
  have hH' := hsm Θ' hΘ'.1
  have hHH : ∀ u q, H' u (H u q) = q := fun u q => by
    simp only [H, H', planeLift, Prod.mk.eta, (hinv _ _).1]
  have hHu : ∀ u, ContDiff ℝ ∞ (H u) := fun u => hH.comp (contDiff_const.prodMk contDiff_id)
  have hH'u : ∀ u, ContDiff ℝ ∞ (H' u) := fun u => hH'.comp (contDiff_const.prodMk contDiff_id)
  have hHd : ∀ u q, Injective (fderiv ℝ (H u) q) := fun u q =>
    fderiv_injective_of_eventually_leftInverse ((hHu u).differentiable (by simp) q)
      ((hH'u u).differentiable (by simp) _) (Eventually.of_forall (hHH u))
  have hH0 : ∀ u q, b q.2.2 = 0 → H u q = q := fun u q hq => by
    simp only [H, planeLift, hq, mul_zero, hΘ.2.1]
  have hHid : ∀ u, ∀ q ∈ TangleB.endLines R.width R.height, H u =ᶠ[𝓝 q] id := by
    intro u q hq
    have hz : d < |q.2.2 - z₁| := by
      rcases hq.2.2.2 with e | e <;> rw [e]
      · rw [zero_sub, abs_neg]
        exact hdz.trans_le (le_abs_self _)
      · exact (lt_sub_iff_add_lt'.2 hzH).trans_le (le_abs_self _)
    filter_upwards [(isOpen_lt continuous_const
      (continuous_snd.snd.sub continuous_const).abs).mem_nhds hz] with p hp
    exact hH0 u p (TangleB.levelBump_eq_zero hd (by linarith [show d < |p.2.2 - z₁| from hp]))
  have hDsm : ContDiff ℝ ∞ fun q : ℝ × P3 × P3 => fderiv ℝ (H q.1) q.2.1 q.2.2 := by
    have h : ContDiff ℝ ∞ fun q : ℝ × P3 => fderiv ℝ (H q.1) q.2 :=
      ContDiff.fderiv (f := fun q : ℝ × P3 => H q.1) (g := fun q : ℝ × P3 => q.2)
        (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd le_rfl
    exact (h.comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply contDiff_snd.snd
  have hc : ∀ u, R.IsCarriedBy (H u) fun q => fderiv ℝ (H u) q.1 q.2 := by
    intro u
    refine ⟨⟨hHu u, (LeftInverse.injective (hHH u)).injOn, fun q hq h => ?_, fun p _ hpb => ?_,
      fun i => (hHid u _ (R.arc_zero_mem i)).self_of_nhds,
      fun i => (hHid u _ (R.arc_one_mem i)).self_of_nhds⟩, ?_, fun p ν v hν hv c h => ?_,
      fun i => ?_, fun i => ?_⟩
    · have hq2 : q.2 ≠ 0 := by
        rcases hq with ⟨i, t, ht, c, hc, rfl⟩ | ⟨j, t, c, hc, rfl⟩
        · exact smul_ne_zero hc.ne' (R.arc_deriv_ne_zero i t ht)
        · exact smul_ne_zero hc.ne' (R.circle_deriv_ne_zero j t)
      exact hq2 (hHd u q.1 (h.trans (map_zero _).symm))
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpb
      by_cases hm : (p.1, p.2.1) ∈ W
      · obtain ⟨⟨g1, g2, g3, g4⟩, -⟩ := hΘ.mapsTo (u * b p.2.2) hm
        exact ⟨g1, g2, g3, g4, h5, h6⟩
      · have : H u p = p := by simp only [H, planeLift, hΘ.eq_of_notMem _ hm]
        rw [this]
        exact ⟨h1, h2, h3, h4, h5, h6⟩
    · exact hDsm.comp (contDiff_const.prodMk contDiff_id)
    · exact R.ne_smul_of_mem_framing hν hv c (hHd u p (h.trans (map_smul _ c v).symm))
    · rw [(hHid u _ (R.arc_zero_mem i)).fderiv_eq, fderiv_id]
      rfl
    · rw [(hHid u _ (R.arc_one_mem i)).fderiv_eq, fderiv_id]
      rfl
  have hσs : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  refine ⟨fun s => (hc (smoothTransition s)).image,
    ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_) (fun j => ?_),
      fun i => ?_, fun j => ?_⟩,
    TangleB.HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), ⟨⟨rfl, rfl⟩, fun i t _ => ?_,
      fun j t => ?_⟩, fun s p hp hz he => ?_, fun j hj hz => ?_⟩
  · exact hH.comp (hσs.prodMk ((R.arc_contDiff i).comp contDiff_snd))
  · exact hH.comp (hσs.prodMk ((R.circle_contDiff j).comp contDiff_snd))
  · exact hDsm.comp (hσs.prodMk (((R.arc_contDiff i).comp contDiff_snd).prodMk
      ((R.arcFrame_contDiff i).comp contDiff_snd)))
  · exact hDsm.comp (hσs.prodMk (((R.circle_contDiff j).comp contDiff_snd).prodMk
      ((R.circleFrame_contDiff j).comp contDiff_snd)))
  · exact ((hc _).toTangleB.arc_zero i).trans ((hc _).toTangleB.arc_zero i).symm
  · exact ((hc _).toTangleB.arc_one i).trans ((hc _).toTangleB.arc_one i).symm
  · have e : H 0 = id := funext fun q => by simp [H, planeLift, hΘ.2.1]
    exact ⟨show H (smoothTransition 0) (R.arc i t) = _ by rw [smoothTransition.zero, e],
      show fderiv ℝ (H (smoothTransition 0)) _ _ = _ by rw [smoothTransition.zero, e]⟩
  · have e : H 0 = id := funext fun q => by simp [H, planeLift, hΘ.2.1]
    exact ⟨show H (smoothTransition 0) (R.circle j t) = _ by rw [smoothTransition.zero, e],
      show fderiv ℝ (H (smoothTransition 0)) _ _ = _ by rw [smoothTransition.zero, e]⟩
  · have hp' : ∃ p₀ ∈ R.carrier, H (smoothTransition s) p₀ = p := by
      rcases hp with hp | hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, R.toTangleB.arc_mem_carrier i ht, rfl⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, R.toTangleB.circle_mem_carrier j t, rfl⟩
    obtain ⟨p₀, hp₀, rfl⟩ := hp'
    by_cases hm : (p₀.1, p₀.2.1) ∈ W
    · exact (hΘ.mapsTo (smoothTransition s * b p₀.2.2) hm).2 he
    · have : H (smoothTransition s) p₀ = p₀ := by
        simp only [H, planeLift, hΘ.eq_of_notMem _ hm]
      rw [this] at hz he
      exact hoff p₀ hp₀ hz he
  · obtain ⟨j₀, hj₀, rfl⟩ : ∃ j₀ ∈ R.jets,
        (H (smoothTransition 1) j₀.1, fderiv ℝ (H (smoothTransition 1)) j₀.1 j₀.2) = j := by
      rcases hj with ⟨i, t, ht, rfl⟩ | ⟨l, t, rfl⟩
      · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩,
          Prod.ext rfl ((hc _).toTangleB.deriv_comp (R.arc_contDiff i) t).symm⟩
      · exact ⟨_, Or.inr ⟨l, t, rfl⟩,
          Prod.ext rfl ((hc _).toTangleB.deriv_comp (R.circle_contDiff l) t).symm⟩
    rw [smoothTransition.one]
    have hz' : j₀.1.2.2 = z₁ := hz
    have hb1 : b j₀.1.2.2 = 1 :=
      TangleB.levelBump_eq_one hd (by rw [hz', sub_self, abs_zero]; positivity)
    refine ⟨?_, ?_⟩
    · show (fderiv ℝ (H 1) j₀.1 j₀.2).2.2 ≠ 0
      have e : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (fderiv ℝ (H 1) j₀.1) =
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
        set L := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        rw [← L.fderiv (x := H 1 j₀.1),
          ← fderiv_comp _ L.differentiableAt ((hHu 1).differentiable (by simp) _)]
        rw [show L ∘ H 1 = L from funext fun q => rfl, L.fderiv, L.fderiv]
      exact (DFunLike.congr_fun e j₀.2).trans_ne (hreg j₀ hj₀ hz')
    · have hq : (j₀.1.1, j₀.1.2.1) ∈ P := by
        refine ⟨j₀.1, ⟨?_, hz'⟩, rfl⟩
        rw [R.toTangleB.carrier_eq_image_jets]
        exact ⟨j₀, hj₀, rfl⟩
      simpa [H, planeLift, hb1] using hΘ1 _ hq

end FiniteTypeFoundations.RelativeKirby

end
