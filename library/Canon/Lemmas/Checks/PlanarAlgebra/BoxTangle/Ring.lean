/-
What a diffeomorphism does on the boundary of a box is undone in a ring inside the box.
-/
import Canon.Lemmas.Braid.DiscTurn
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Round
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.CircleOrderIso

/-!
# A ring inside a standard box

A diffeomorphism of the plane that preserves a standard box and its marked points is made the
identity inside the box, without a change on the boundary: in a ring along the boundary the angles
are turned back.  The rays to the marked points do not move.

## Main results

* `Checks.BoxTangle.exists_ring`.
-/

open Set Metric Filter Topology PlanarAlgebra
open scoped unitInterval Real

namespace Checks.BoxTangle

/-! ### Turning the circle in a ring -/

/-- A homeomorphism of the circle that is homotopic to the identity is covered by an increasing
bijection of the line that fixes the angles of all fixed points. -/
theorem exists_orderIso_fixed {s : Circle ≃ₜ Circle}
    (hs : (s : C(Circle, Circle)).Homotopic (.id Circle)) :
    ∃ φ : ℝ ≃o ℝ, (∀ x, φ (x + 2 * π) = φ x + 2 * π) ∧ (∀ x, s (Circle.exp x) = Circle.exp (φ x)) ∧
      ∀ x, s (Circle.exp x) = Circle.exp x → φ x = x := by
  obtain ⟨φ, h₁, h₂⟩ := Circle.exists_orderIso_of_homotopic_id s hs
  by_cases h : ∃ a, s (Circle.exp a) = Circle.exp a
  swap
  · exact ⟨φ, h₁, h₂, fun x hx => (h ⟨x, hx⟩).elim⟩
  obtain ⟨a, ha⟩ := h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((h₂ a).symm.trans ha)
  refine ⟨φ.trans (OrderIso.addRight (-(k * (2 * π)))), fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · simp only [OrderIso.trans_apply, OrderIso.addRight_apply, h₁]
    ring
  · rw [h₂, OrderIso.trans_apply, OrderIso.addRight_apply, Circle.exp_eq_exp]
    exact ⟨k, by ring⟩
  · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((h₂ x).symm.trans hx)
    have h2 := Real.two_pi_pos
    have h3 := Int.floor_le ((x - a) / (2 * π))
    have h4 := Int.lt_floor_add_one ((x - a) / (2 * π))
    set j := ⌊(x - a) / (2 * π)⌋
    rw [le_div_iff₀ h2] at h3
    rw [div_lt_iff₀ h2] at h4
    have h5 := φ.monotone (show a + j * (2 * π) ≤ x by linarith)
    have h6 := φ.strictMono (show x < a + (j + 1 : ℤ) * (2 * π) by push_cast; linarith)
    rw [Circle.map_add_intCast_mul h₁, hk, hn] at h5 h6
    push_cast at h6
    have h7 : ((k - n : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by push_cast; linarith
    have h8 : ((n - k : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by push_cast; linarith
    have h9 : k - n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h7 h2.le
    have h10 : n - k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h8 h2.le
    rw [OrderIso.trans_apply, OrderIso.addRight_apply, hn, show n = k by omega]
    ring

/-- A homeomorphism of the circle that is homotopic to the identity extends to the plane such that
the disc of radius one half and the rays through all fixed points do not move. -/
theorem exists_circleRing {s : Circle ≃ₜ Circle}
    (hs : (s : C(Circle, Circle)).Homotopic (.id Circle)) :
    ∃ K : ℂ ≃ₜ ℂ, (∀ z, ‖K z‖ = ‖z‖) ∧ (∀ z, ‖z‖ ≤ 1 / 2 → K z = z) ∧ (∀ t : Circle, K t = s t) ∧
      ∀ t : Circle, s t = t → ∀ ρ : ℝ, 0 ≤ ρ → K (ρ * t) = ρ * t := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_orderIso_fixed hs
  obtain ⟨H, -, -, hH⟩ := Planar.exists_isotopy_of_orderIso φ h₁
  replace hH : ∀ ρ x : ℝ, 0 ≤ ρ → H 1 (ρ * Circle.exp x) =
      ρ * Circle.exp (x + max 0 (min 1 (2 - 2 * ρ)) * (φ x - x)) := fun ρ x hρ => by
    rw [Circle.coe_exp, hH 1 ρ x hρ, Circle.coe_exp, Icc.coe_one, one_mul]
  obtain ⟨A, hA⟩ : ∃ A : ℂ ≃ₜ ℂ, ∀ z, A z = 2 * z :=
    ⟨Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero, fun _ => rfl⟩
  have hK : ∀ ρ x : ℝ, 0 ≤ ρ → A (H 1 (A.symm (ρ * Circle.exp x))) =
      ρ * Circle.exp (x + max 0 (min 1 (2 - ρ)) * (φ x - x)) := fun ρ x hρ => by
    have h4 : A.symm (ρ * Circle.exp x) = ((ρ / 2 : ℝ) : ℂ) * Circle.exp x := by
      rw [A.symm_apply_eq, hA]
      push_cast
      ring
    rw [h4, hH _ x (by positivity), mul_div_cancel₀ _ two_ne_zero, hA]
    push_cast
    ring
  have hpol : ∀ z : ℂ, z = ‖z‖ * Circle.exp z.arg := fun z => by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hn : ∀ z, ‖H 1 z‖ = ‖z‖ := fun z => by
    conv_lhs => rw [hpol z]
    rw [hH _ _ (norm_nonneg z), norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  refine ⟨(H 1).symm.trans (A.symm.trans ((H 1).trans A)), fun z => ?_, fun z hz => ?_, fun t => ?_,
    fun t ht ρ hρ => ?_⟩
  · obtain ⟨w, rfl⟩ := (H 1).surjective z
    change ‖A (H 1 (A.symm ((H 1).symm (H 1 w))))‖ = _
    rw [(H 1).symm_apply_apply, hn]
    conv_lhs => rw [hpol w]
    rw [hK _ _ (norm_nonneg w), norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  · obtain ⟨w, rfl⟩ := (H 1).surjective z
    rw [hn] at hz
    change A (H 1 (A.symm ((H 1).symm (H 1 w)))) = _
    rw [(H 1).symm_apply_apply, hpol w, hK _ _ (norm_nonneg w), hH _ _ (norm_nonneg w),
      min_eq_left (by linarith), min_eq_left (by linarith)]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective t
    have h4 := hH 1 x zero_le_one
    have h5 := hK 1 x zero_le_one
    rw [show max 0 (min 1 (2 - 2 * 1)) = (0 : ℝ) by norm_num, zero_mul, add_zero,
      Complex.ofReal_one, one_mul] at h4
    rw [show max 0 (min 1 (2 - 1)) = (1 : ℝ) by norm_num, one_mul, add_sub_cancel,
      Complex.ofReal_one, one_mul, one_mul] at h5
    change A (H 1 (A.symm ((H 1).symm (Circle.exp x)))) = _
    rw [(H 1).symm_apply_eq.2 h4.symm, h5, h₂]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective t
    have h4 := hH ρ x hρ
    have h5 := hK ρ x hρ
    rw [h₃ x ht, sub_self, mul_zero, add_zero] at h4 h5
    change A (H 1 (A.symm ((H 1).symm (ρ * Circle.exp x)))) = _
    rw [(H 1).symm_apply_eq.2 h4.symm, h5]

/-! ### Diffeomorphisms of a round box -/

/-- Let `P` make the set `B` round along the rays from a point.  A diffeomorphism of the plane that
preserves `B` acts on the circle by a homeomorphism that is homotopic to the identity. -/
theorem homotopic_id_of_round {B : Set ℂ} {c : ℂ} {α P : ℂ ≃ₜ ℂ} (hα : IsOrientedDiffeo α)
    (hB : α '' B = B) (hP : P '' B = closedBall 0 1)
    (hPc : ∀ z, ∃ r : ℝ, 0 < r ∧ P z = r * (z - c)) {s : Circle ≃ₜ Circle}
    (hs : ∀ t : Circle, P (α (P.symm t)) = s t) :
    (s : C(Circle, Circle)).Homotopic (.id Circle) := by
  have hO : P '' interior B = ball 0 1 := by
    rw [P.image_interior, hP, interior_closedBall _ one_ne_zero]
  have hαO : α '' interior B = interior B := by rw [α.image_interior, hB]
  have hmem : ∀ z, z ∈ interior B ↔ ‖P z‖ < 1 := fun z => by
    rw [← P.injective.mem_set_image, hO, mem_ball_zero_iff]
  have hc : c ∈ interior B := by
    obtain ⟨r, -, hr⟩ := hPc c
    rw [hmem, hr, sub_self, mul_zero, norm_zero]
    exact one_pos
  have hpre : IsPreconnected (interior B) := by
    have h := (convex_ball (0 : ℂ) 1).isPreconnected.image P.symm P.symm.continuous.continuousOn
    rwa [← hO, ← image_comp, P.symm_comp_self, image_id] at h
  -- near the centre the diffeomorphism is made the identity
  obtain ⟨R, hR, hRe⟩ := FloerAnalysis.MOV.exists_supportedFamily_translationGerm isOpen_interior
    hpre (ψ := fun v => α (c + v))
    (Eventually.of_forall fun v => (hα.1.comp (contDiff_const.add contDiff_id)).contDiffAt)
    (by
      rw [fderiv_comp_add_left]
      exact hα.2.2 _)
    (by
      rw [add_zero, ← hαO]
      exact mem_image_of_mem α hc) hc
  obtain ⟨δ, hδ, hδR⟩ := Metric.eventually_nhds_iff.1 hRe
  have hRc : Continuous (R 1) := (hR.contDiff 1).continuous
  have hR0 : R 1 (α c) = c := by simpa using hδR (y := 0) (by simpa using hδ)
  have hdir : ∀ (z : ℂ) (t : Circle), P z = t → 0 < ‖z - c‖ ∧ z = c + ‖z - c‖ * t := fun z t h => by
    obtain ⟨r, hr, hrz⟩ := hPc z
    have h1 : z - c = (r⁻¹ : ℝ) * t := by
      rw [← h, hrz, Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
    have h2 : ‖z - c‖ = r⁻¹ := by
      rw [h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.2 hr).le]
    exact ⟨h2 ▸ inv_pos.2 hr, by rw [h2, ← h1, add_sub_cancel]⟩
  have hsymm : Continuous fun t : Circle => ‖P.symm t - c‖ := by fun_prop
  have hpos : ∀ p : I × Circle, 0 < (1 - (p.1 : ℝ)) * ‖P.symm p.2 - c‖ + p.1 * (δ / 2) := by
    rintro ⟨u, t⟩
    have h1 := (hdir (P.symm t) t (P.apply_symm_apply _)).1
    rcases u.2.1.eq_or_lt with h | h
    · simpa [← h] using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 u.2.2) h1.le) (by positivity)
  refine ⟨⟨⟨fun p => Jordan.dir (R 1 (α (c + ((1 - (p.1 : ℝ)) * ‖P.symm p.2 - c‖ + p.1 * (δ / 2) :
    ℝ) * p.2)) - c), Jordan.continuousOn_dir.comp_continuous ?_ fun p h => ?_⟩, fun t => ?_,
    fun t => ?_⟩⟩
  · fun_prop
  · have h1 := α.injective ((hR.bijective 1).1 ((sub_eq_zero.1 h).trans hR0.symm))
    rw [add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at h1
    exact h1.elim (hpos p).ne' (Circle.coe_ne_zero _)
  · have h1 := (hdir (P.symm t) t (P.apply_symm_apply _)).2
    have h2 := hdir _ _ (hs t)
    have h3 : R 1 (α (P.symm t)) = α (P.symm t) := by
      obtain ⟨-, -, -, C, -, hC, hid⟩ := hR
      refine hid 1 _ fun h => ?_
      have h4 := (hmem _).1 (hC h)
      rw [hs, Circle.norm_coe] at h4
      exact h4.false
    simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, ← h1, h3]
    conv_lhs => rw [h2.2, add_sub_cancel_left]
    exact Jordan.dir_ofReal_mul h2.1 _
  · have h1 := hδR (y := (δ / 2 : ℝ) * (t : ℂ)) (by
      rw [dist_zero_right, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith)
    simp only [Icc.coe_one, sub_self, one_mul, zero_mul, zero_add, h1, add_sub_cancel_left]
    exact Jordan.dir_ofReal_mul (by positivity) _

/-! ### The ring in the box -/

variable {m : ℕ} {C : Set ℂ}

/-- The standard box is made round along the rays from its centre, such that a given compact part of
the open box comes to lie in the disc of radius one half. -/
theorem exists_roundBox (hC : IsCompact C) (hCm : C ⊆ interior (standardBox m)) :
    ∃ P : ℂ ≃ₜ ℂ, P '' standardBox m = closedBall 0 1 ∧ (∀ z ∈ C, ‖P z‖ ≤ 1 / 2) ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ P z = r * (z - centre m) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = m + 2 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hm : (0 : ℝ) < (m + 1) / 2 := by positivity
  have hN : ∀ u, 2 * ‖u‖ ≤ boxNorm m R u := fun u => by
    have h1 := (div_le_iff₀ hm).1 (le_max_left (|u.re| / ((m + 1) / 2)) (|u.im| / (1 / 2)))
    have h2 := (div_le_iff₀ (by norm_num)).1
      (le_max_right (|u.re| / (((m : ℝ) + 1) / 2)) (|u.im| / (1 / 2)))
    rw [boxNorm, hR]
    linarith [Complex.norm_le_abs_re_add_abs_im u]
  have hN0 : boxNorm m R 0 = 0 := by simp [boxNorm]
  -- the size of the compact part
  obtain ⟨z₀, hz₀, hmax⟩ := (hC.insert (centre m)).exists_isMaxOn (insert_nonempty _ _)
    (f := fun z => boxNorm m R (z - centre m))
    ((continuous_boxNorm m R).comp (continuous_id.sub continuous_const)).continuousOn
  rw [isMaxOn_iff] at hmax
  set a := boxNorm m R (z₀ - centre m) with ha
  have ha0 : 0 ≤ a := by
    have h1 := hmax _ (mem_insert (centre m) C)
    rwa [sub_self, hN0] at h1
  have haR : a < R := by
    rcases hz₀ with rfl | hz₀
    · rwa [ha, sub_self, hN0]
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_interior_standardBox.1 (hCm hz₀)
      rw [ha, boxNorm, mul_lt_iff_lt_one_right hR0, max_lt_iff, div_lt_one hm,
        div_lt_one (by norm_num), abs_lt, abs_lt]
      simp only [centre, Complex.sub_re, Complex.sub_im]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set b := R / (R - a) with hb
  have hb0 : 0 < b := div_pos hR0 (sub_pos.2 haR)
  have hb1 : 1 ≤ b := (one_le_div (sub_pos.2 haR)).2 (by linarith)
  have hba : b * (R - a) = R := div_mul_cancel₀ _ (sub_pos.2 haR).ne'
  obtain ⟨G, hG, -⟩ := exists_stretch (d := R - b * R) (continuous_boxNorm m R)
    (fun t ht u => boxNorm_mul ht u) (fun u hu => boxNorm_pos hR0 hu) hb0
  have hpos : ∀ u, ∃ r : ℝ, 0 < r ∧ G u = r * u ∧
      r * ‖u‖ = max ‖u‖ (min (boxNorm m R u) (R - b * R + b * boxNorm m R u)) := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · refine ⟨1, one_pos, by rw [hG, mul_zero, mul_zero], ?_⟩
      rw [norm_zero, hN0, mul_zero, mul_zero, max_eq_left (min_le_left _ _)]
    · have h1 := norm_pos_iff.2 hu
      exact ⟨_, div_pos (h1.trans_le (le_max_left _ _)) h1, hG u, div_mul_cancel₀ _ h1.ne'⟩
  obtain ⟨P, hP⟩ : ∃ P : ℂ ≃ₜ ℂ, ∀ z, P z = (R⁻¹ : ℝ) * G (z - centre m) :=
    ⟨(Homeomorph.subRight (centre m)).trans (G.trans (Homeomorph.mulLeft₀ ((R⁻¹ : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.2 (inv_pos.2 hR0).ne'))), fun _ => rfl⟩
  have hPn : ∀ z, ‖P z‖ = R⁻¹ * max ‖z - centre m‖ (min (boxNorm m R (z - centre m))
      (R - b * R + b * boxNorm m R (z - centre m))) := fun z => by
    obtain ⟨r, hr, h1, h2⟩ := hpos (z - centre m)
    rw [← h2, hP, h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (inv_pos.2 hR0).le]
  refine ⟨P, ?_, fun z hz => ?_, fun z => ?_⟩
  · ext w
    obtain ⟨z, rfl⟩ := P.surjective w
    have h1 := hN (z - centre m)
    have h2 := norm_nonneg (z - centre m)
    rw [P.injective.mem_set_image, mem_closedBall_zero_iff, hPn, inv_mul_le_iff₀ hR0, mul_one,
      mem_standardBox_iff hR0, max_le_iff]
    constructor
    · exact fun h => ⟨by linarith, (min_le_left _ _).trans h⟩
    · rintro ⟨-, h⟩
      rcases min_le_iff.1 h with h | h
      · exact h
      · exact le_of_mul_le_mul_left (by linarith) hb0
  · have h1 := hN (z - centre m)
    have h2 : boxNorm m R (z - centre m) ≤ a := hmax z (mem_insert_of_mem _ hz)
    rw [hPn, inv_mul_le_iff₀ hR0]
    refine max_le (by linarith) ((min_le_right _ _).trans ?_)
    linarith [mul_le_mul_of_nonneg_left h2 hb0.le]
  · obtain ⟨r, hr, h1, -⟩ := hpos (z - centre m)
    exact ⟨R⁻¹ * r, mul_pos (inv_pos.2 hR0) hr, by rw [hP, h1, Complex.ofReal_mul, mul_assoc]⟩

/-- **A diffeomorphism that preserves a standard box and its marked points is made the identity
inside the box**, by turning back the angles in a ring along the boundary.  The rays to the marked
points do not move. -/
theorem exists_ring {α : ℂ ≃ₜ ℂ} (hα : IsOrientedDiffeo α) (hQ : α '' standardBox m = standardBox m)
    (hm : ∀ j, α (standardBoxMark m j) = standardBoxMark m j) (hC : IsCompact C)
    (hCm : C ⊆ interior (standardBox m)) :
    ∃ κ : ℂ ≃ₜ ℂ, κ '' standardBox m = standardBox m ∧ (∀ z ∈ frontier (standardBox m), κ z = α z) ∧
      (∀ z ∈ C, κ z = z) ∧ ∀ z ∈ standardBox m, κ z ∈ spokes m ↔ z ∈ spokes m := by
  obtain ⟨P, hP, hPC, hPr⟩ := exists_roundBox hC hCm
  have hPf : ∀ z, z ∈ frontier (standardBox m) ↔ ‖P z‖ = 1 := fun z => by
    rw [← P.injective.mem_set_image, P.image_frontier, hP, frontier_closedBall _ one_ne_zero,
      mem_sphere_zero_iff_norm]
  have hαf : ∀ z, α z ∈ frontier (standardBox m) ↔ z ∈ frontier (standardBox m) := fun z => by
    conv_lhs => rw [← hQ, ← α.image_frontier, α.injective.mem_set_image]
  -- the diffeomorphism on the circle
  have hs₁ : ∀ t : Circle, ‖P (α (P.symm t))‖ = 1 := fun t => by
    rw [← hPf, hαf, hPf, P.apply_symm_apply, Circle.norm_coe]
  have hs₂ : ∀ t : Circle, ‖P (α.symm (P.symm t))‖ = 1 := fun t => by
    rw [← hPf, ← hαf, α.apply_symm_apply, hPf, P.apply_symm_apply, Circle.norm_coe]
  obtain ⟨s, hs⟩ : ∃ s : Circle ≃ₜ Circle, ∀ t : Circle, P (α (P.symm t)) = s t := by
    have hemb : IsEmbedding (fun t : Circle => (t : ℂ)) := IsEmbedding.subtypeVal
    refine ⟨⟨⟨fun t => ⟨_, mem_sphere_zero_iff_norm.2 (hs₁ t)⟩,
      fun t => ⟨_, mem_sphere_zero_iff_norm.2 (hs₂ t)⟩, fun t => Circle.ext ?_,
      fun t => Circle.ext ?_⟩, hemb.continuous_iff.2 ?_, hemb.continuous_iff.2 ?_⟩, fun t => rfl⟩
    · change P (α.symm (P.symm (P (α (P.symm t))))) = t
      simp only [P.symm_apply_apply, α.symm_apply_apply, P.apply_symm_apply]
    · change P (α (P.symm (P (α.symm (P.symm t))))) = t
      simp only [P.symm_apply_apply, α.apply_symm_apply, P.apply_symm_apply]
    · change Continuous fun t : Circle => P (α (P.symm t))
      fun_prop
    · change Continuous fun t : Circle => P (α.symm (P.symm t))
      fun_prop
  obtain ⟨K, hKn, hKid, hKs, hKf⟩ := exists_circleRing (homotopic_id_of_round hα hQ hP hPr hs)
  have hcircle : ∀ z ∈ frontier (standardBox m), ∃ t : Circle, (t : ℂ) = P z := fun z hz =>
    ⟨⟨_, mem_sphere_zero_iff_norm.2 ((hPf z).1 hz)⟩, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ ≃ₜ ℂ, ∀ z, κ z = P.symm (K (P z)) :=
    ⟨P.trans (K.trans P.symm), fun _ => rfl⟩
  have hspoke : ∀ z ∈ spokes m, κ z = z := fun z hz => by
    obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨t, ht⟩ := hcircle _ (standardBoxMark_mem_frontier m j)
    obtain ⟨r₁, hr₁, h₁⟩ := hPr (centre m + r * (standardBoxMark m j - centre m))
    obtain ⟨r₂, hr₂, h₂⟩ := hPr (standardBoxMark m j)
    have h₃ : P (centre m + r * (standardBoxMark m j - centre m)) = (r₁ * r / r₂ : ℝ) * t := by
      have := Complex.ofReal_ne_zero.2 hr₂.ne'
      rw [h₁, ht, h₂, add_sub_cancel_left]
      push_cast
      field_simp
    have h₄ : s t = t := Circle.ext (by rw [← hs, ht, P.symm_apply_apply, hm])
    rw [hκ, h₃, hKf t h₄ _ (by positivity), ← h₃, P.symm_apply_apply]
  refine ⟨κ, ?_, fun z hz => ?_, fun z hz => ?_, fun z _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · ext w
    obtain ⟨z, rfl⟩ := κ.surjective w
    have hPb : ∀ z, z ∈ standardBox m ↔ ‖P z‖ ≤ 1 := fun z => by
      rw [← P.injective.mem_set_image, hP, mem_closedBall_zero_iff]
    rw [κ.injective.mem_set_image, hPb, hPb, hκ, P.apply_symm_apply, hKn]
  · obtain ⟨t, ht⟩ := hcircle z hz
    rw [hκ, ← ht, hKs, ← hs, ht, P.symm_apply_apply, P.symm_apply_apply]
  · rw [hκ, hKid _ (hPC z hz), P.symm_apply_apply]
  · rwa [← κ.injective (hspoke _ h)]
  · rwa [hspoke z h]

end Checks.BoxTangle
