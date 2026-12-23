/-
Round discs on the straight lines across a band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandArc
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence

/-!
# A site on a line across a band

Where a set is one straight line `φ = φ₀` across a piece of a band, a round disc of the band
coordinates at a point of the line sees it as two straight rays, towards growing and towards
decreasing height.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.exists_lineSite`: the disc with its rays.
-/

open CategoryTheory Set Metric Real
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc IsStar)

/-- Two angles less than a turn apart which give one direction are equal. -/
theorem angle_eq_of_cos_sin {x y : ℝ} (h : |x - y| < 2 * π) (hc : cos x = cos y)
    (hs : sin x = sin y) : x = y := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  rw [hn, abs_mul, abs_of_pos two_pi_pos, mul_lt_iff_lt_one_right two_pi_pos] at h
  obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  simpa [sub_eq_zero] using hn

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r : ℝ}

namespace IsCircleCollar

/-- **The disc at a point of a line across the band**: the first ray runs to growing height. -/
theorem exists_lineSite (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {G : Set X.carrier} {φ₀ a₀ R : ℝ} (ha₀ : |a₀| ≤ 2) (hR : R ∈ Ioc 0 (1 / 8))
    (hG : ∀ q : ℝ × ℝ, |q.2 - a₀| ≤ R →
      (bandMap f r q ∈ G ↔ cos q.1 = cos φ₀ ∧ sin q.1 = sin φ₀)) :
    ∃ (W : Disc X.carrier) (θ : Fin 2 → ℝ → ℝ), W.radius = R ∧
      W.centrePt = bandMap f r (φ₀, a₀) ∧ IsStar G W θ ∧
      W.carrier ⊆ bandMap f r '' {q | |q.1 - φ₀| ≤ R ∧ |q.2 - a₀| ≤ R} ∧
      (∀ ρ ∈ Icc 0 R, W.rayCurve θ 0 ρ = bandMap f r (φ₀, a₀ + ρ)) ∧
      ∀ ρ ∈ Icc 0 R, W.rayCurve θ 1 ρ = bandMap f r (φ₀, a₀ - ρ) := by
  set g : Plane → X.carrier := fun w => bandMap f r (φ₀ + w 1, a₀ + w 0) with hg
  have hco : ∀ {w : Plane}, w ∈ ball (0 : Plane) (1 / 4) → |w 0| < 1 / 4 ∧ |w 1| < 1 / 4 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    exact ⟨(PiLp.norm_apply_le (p := 2) w 0).trans_lt hw,
      (PiLp.norm_apply_le (p := 2) w 1).trans_lt hw⟩
  have ha : ∀ {w : Plane}, w ∈ ball (0 : Plane) (1 / 4) → r * |a₀ + w 0| < 2 * ε := fun hw =>
    mul_abs_lt hr hr3 ((abs_add_le _ _).trans (by linarith [(hco hw).1]))
  let S : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    { toFun := fun w => (φ₀ + w 1, a₀ + w 0)
      invFun := fun q => !₂[q.2 - a₀, q.1 - φ₀]
      left_inv := fun w => by ext i; fin_cases i <;> simp
      right_inv := fun q => by simp
      contMDiff_toFun :=
        (by fun_prop : ContDiff ℝ ∞ fun w : Plane => (φ₀ + w 1, a₀ + w 0)).contMDiff
      contMDiff_invFun := by
        refine ((contDiff_piLp 2).2 fun i => ?_).contMDiff
        fin_cases i <;> simp <;> fun_prop }
  have hloc : ∀ w ∈ ball (0 : Plane) (1 / 4),
      IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ g w := fun w hw =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 2) X.carrier (S.isLocalDiffeomorph w)
      (hf.isLocalDiffeomorphAt_bandMap hr (q := S w) (ha hw))
  have hinj : InjOn g (ball (0 : Plane) (1 / 4)) := by
    intro w hw w' hw' e
    obtain ⟨h1, h2, h3⟩ := (hf.bandMap_eq_iff hr (ha hw) (ha hw')).1 e
    have hw1 := abs_lt.1 (hco hw).2
    have hw1' := abs_lt.1 (hco hw').2
    have h := angle_eq_of_cos_sin (x := φ₀ + w 1) (y := φ₀ + w' 1)
      (abs_lt.2 ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩) h2 h3
    ext i
    fin_cases i
    · exact add_left_cancel h1
    · exact add_left_cancel h
  obtain ⟨e, he, hsrc, hcoord⟩ := DefectTQFT.exists_planeChart (G := g)
    (show (1 / 4 : ℝ) ≤ 1 by norm_num) hloc hinj
  set cc : Plane := EuclideanSpace.single 0 2 with hcc
  have hcb : ∀ {z : Plane}, dist z cc ≤ R → z - cc ∈ ball (0 : Plane) (1 / 4) := fun {z} hz => by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    linarith [hR.2]
  let W : Disc X.carrier :=
    { chart := e
      chart_mem := he
      centre := cc
      centre_mem := by simp [hcc]
      radius := R
      radius_pos := hR.1
      subset_target := fun z hz => by
        have hw := hcb (mem_closedBall.1 hz.1)
        have h := (e.extend (𝓡∂ 2)).map_source (x := g (z - cc)) (by
          rw [e.extend_source, hsrc]
          exact mem_image_of_mem g hw)
        rwa [hcoord _ hw, sub_add_cancel] at h
      centred := Or.inr (by simp [hcc]; linarith [hR.2]) }
  have hsymm : ∀ {z : Plane}, dist z cc ≤ R → W.coord.symm z = g (z - cc) := fun {z} hz => by
    have hw := hcb hz
    have h : W.coord (g (z - cc)) = z := by
      show e.extend (𝓡∂ 2) _ = _
      rw [hcoord _ hw, sub_add_cancel]
    conv_lhs => rw [← h]
    refine W.coord.left_inv ?_
    rw [W.coord_source]
    exact hsrc ▸ mem_image_of_mem g hw
  set θ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => π] with hθ
  have hray : ∀ (j : Fin 2) ρ, ρ ∈ Icc 0 R → W.rayCurve θ j ρ =
      bandMap f r (φ₀, a₀ + (if j = 0 then 1 else -1) * ρ) := fun j ρ hρ => by
    refine (hsymm (z := Net.polar cc ρ (θ j ρ)) ?_).trans ?_
    · rw [Net.dist_polar, abs_of_nonneg hρ.1]
      exact hρ.2
    · fin_cases j <;> simp [hg, hθ, Net.polar]
  have hcar : W.carrier ⊆ bandMap f r '' {q | |q.1 - φ₀| ≤ R ∧ |q.2 - a₀| ≤ R} := by
    rw [W.carrier_eq_image]
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    refine ⟨(φ₀ + (z - cc) 1, a₀ + (z - cc) 0), ?_, (hsymm (mem_closedBall.1 hz)).symm⟩
    show |φ₀ + (z - cc) 1 - φ₀| ≤ R ∧ |a₀ + (z - cc) 0 - a₀| ≤ R
    have hn := (dist_eq_norm z cc).symm.le.trans (mem_closedBall.1 hz)
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact ⟨(PiLp.norm_apply_le (p := 2) (z - cc) 1).trans hn,
      (PiLp.norm_apply_le (p := 2) (z - cc) 0).trans hn⟩
  refine ⟨W, θ, rfl, ?_, ⟨two_pos, fun j => ?_, fun j => ?_, ?_, ?_⟩, hcar,
    fun ρ hρ => by simpa using hray 0 ρ hρ,
    fun ρ hρ => by simpa [sub_eq_add_neg] using hray 1 ρ hρ⟩
  · rw [show W.centrePt = _ from hsymm (z := cc) (by simp [hR.1.le])]
    simp [hg]
  · fin_cases j <;> simp [hθ] <;> exact continuous_const
  · fin_cases j <;> simp [hθ] <;> exact contDiffOn_const
  · intro ρ _ j j' h
    have h0 := congrArg (fun v : Plane => v 0) h
    fin_cases j <;> fin_cases j' <;> simp [hθ] at h0 ⊢ <;> linarith
  · ext z
    constructor
    · rintro ⟨y, ⟨hyG, hy⟩, rfl⟩
      have hz : dist (W.coord y) cc ≤ R := mem_closedBall.1 hy.2
      have hy' := hsymm hz
      rw [W.coord.left_inv (by rw [W.coord_source]; exact hy.1)] at hy'
      set w := W.coord y - cc with hw
      have hwn : |w 0| ≤ R := (PiLp.norm_apply_le (p := 2) w 0).trans
        ((dist_eq_norm _ cc).symm.le.trans hz)
      rw [hy'] at hyG
      obtain ⟨h2, h3⟩ := (hG (φ₀ + w 1, a₀ + w 0) (by simpa using hwn)).1 hyG
      have hw1 := abs_lt.1 (hco (hcb hz)).2
      have hw10 : w 1 = 0 := by
        have h := angle_eq_of_cos_sin (x := φ₀ + w 1) (y := φ₀)
          (abs_lt.2 ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩) h2 h3
        linarith
      refine mem_insert_of_mem _ (mem_iUnion.2 ?_)
      have hz' : W.coord y = cc + w := by rw [hw, add_sub_cancel]
      rcases le_total 0 (w 0) with h0 | h0
      · refine ⟨0, w 0, ⟨h0, (le_abs_self _).trans hwn⟩, ?_⟩
        rw [hz']
        ext i
        fin_cases i <;> simp [Net.polar, hθ, hw10, W]
      · refine ⟨1, -w 0, ⟨neg_nonneg.2 h0, (neg_le_abs _).trans hwn⟩, ?_⟩
        rw [hz']
        ext i
        fin_cases i <;> simp [Net.polar, hθ, hw10, W]
    · intro hz
      have hd : dist z cc ≤ R := mem_closedBall.1 (Net.rays_subset_closedBall _ _ hR.1.le hz)
      have hz0 : z ∈ Net.upper := by
        have h0 := abs_le.1 ((PiLp.dist_apply_le (p := 2) z cc 0).trans hd)
        simp [hcc] at h0
        show 0 ≤ z 0
        linarith [hR.2]
      have ht := W.mem_target (mem_closedBall.2 hd) hz0
      have hs : W.coord.symm z ∈ W.carrier :=
        W.carrier_eq_image ▸ mem_image_of_mem _ ⟨mem_closedBall.2 hd, hz0⟩
      refine ⟨W.coord.symm z, ⟨?_, hs⟩, W.coord.right_inv ht⟩
      rcases hz with rfl | hz
      · rw [hsymm hd]
        refine (hG _ ?_).2 ?_ <;> simp [W, hR.1.le]
      · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
        show W.rayCurve θ j ρ ∈ G
        rw [hray j ρ hρ]
        refine (hG (φ₀, a₀ + (if j = 0 then 1 else -1) * ρ) ?_).2 ⟨rfl, rfl⟩
        have h2 : ρ ≤ R := hρ.2
        fin_cases j <;> simp [abs_of_nonneg hρ.1, h2]

end IsCircleCollar

end DefectTQFT.FRS

end
