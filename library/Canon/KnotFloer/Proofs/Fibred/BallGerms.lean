/-
The germs of the two sides of a ball with one suture.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Descent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm

/-!
# The germs of a ball with one suture

In a ball whose suture is one circle the points of the open side near the edge at which the sign
is below a small bound form a connected set, for the sign and for its negative, and the open side
is simply connected.  So both germs are onto on fundamental groupoids: the base of the induction
along the hierarchy.

## Main results

* `FarFloer.FibredDetection.isGermOnto_of_ball`
-/

noncomputable section

open Set Metric Filter Topology Function Module
open Canon Canon.Sutured
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

open private exists_chart_equator chart_data from Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball

namespace FarFloer.FibredDetection

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A function falls along a ray in the shell in which its radial derivative is negative. -/
private theorem apply_smul_le {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) {q : E3} {t t' : ℝ} (ht : 0 < t)
    (htt : t ≤ t') (hneg : ∀ r ∈ Icc t t', fderiv ℝ g (r • q) (r • q) < 0) :
    g (t' • q) ≤ g (t • q) := by
  have hd : ∀ r, HasDerivAt (fun r : ℝ => g (r • q)) (fderiv ℝ g (r • q) q) r := fun r =>
    ((hg.differentiable (by simp)) (r • q)).hasFDerivAt.comp_hasDerivAt r
      (by simpa using (hasDerivAt_id r).smul_const q)
  refine (antitoneOn_of_deriv_nonpos (convex_Icc t t')
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).differentiableAt.differentiableWithinAt) fun r hr => ?_)
    (left_mem_Icc.2 htt) (right_mem_Icc.2 htt) htt
  rw [interior_Icc] at hr
  rw [(hd r).deriv]
  have h := hneg r (Ioo_subset_Icc_self hr)
  rw [map_smul, smul_eq_mul] at h
  exact (neg_of_mul_neg_right h (ht.trans hr.1).le).le

/-- **The germ of a hemisphere is path connected.**  Let `g` have the closed unit ball as the set
where it is not negative and the sphere as its zeros, falling outwards there, and let `S` be
negative on one hemisphere of the sphere, with differential not zero along the sphere on the
equator.  Then for small `η` the set where `0 < g < η` and `S < η` is path connected. -/
theorem eventually_isPathConnected_germ {g S : E3 → ℝ} (hgc : ContDiff ℝ ∞ g)
    (hSc : ContDiff ℝ ∞ S) (hg1 : ∀ y, 0 ≤ g y ↔ ‖y‖ ≤ 1) (hg0 : ∀ y, g y = 0 ↔ ‖y‖ = 1)
    (hrad : ∀ y, ‖y‖ = 1 →
      (∀ v, fderiv ℝ g y v = ⟪y, v⟫ * fderiv ℝ g y y) ∧ fderiv ℝ g y y < 0)
    (htr : ∀ y, ‖y‖ = 1 → S y = 0 → ∃ v, ⟪y, v⟫ = 0 ∧ fderiv ℝ S y v ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) (hS : ∀ y, ‖y‖ = 1 → (S y < 0 ↔ κ * y 2 < 0)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsPathConnected {y | 0 < g y ∧ g y < η ∧ S y < η} := by
  have hK : IsCompact (closedBall (0 : E3) 1) := isCompact_closedBall _ _
  have hgd := hgc.continuous_fderiv (by simp)
  -- the differentials are independent near the equator
  let D : E3 → Prop := fun y =>
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (g z, S z)) y)
  have hD : IsOpen {y | D y} := isOpen_iff_mem_nhds.2 fun y hy =>
    eventually_surjective_mfderiv_prod hgc.contMDiff hSc.contMDiff hy
  have hDeq : ∀ y, ‖y‖ = 1 → S y = 0 → D y := fun y hy hy0 => by
    show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (g z, S z)) y)
    rw [mfderiv_eq_fderiv, DifferentiableAt.fderiv_prodMk
      (hgc.differentiable (by simp) y) (hSc.differentiable (by simp) y)]
    obtain ⟨v, hv, hne⟩ := htr y hy hy0
    obtain ⟨hlin, hn⟩ := hrad y hy
    intro p
    refine ⟨(p.1 / fderiv ℝ g y y) • y +
      ((p.2 - p.1 / fderiv ℝ g y y * fderiv ℝ S y y) / fderiv ℝ S y v) • v, Prod.ext ?_ ?_⟩
    · show fderiv ℝ g y (_ • y + _ • v) = p.1
      simp [hlin v, hv, hn.ne]
    · show fderiv ℝ S y (_ • y + _ • v) = p.2
      simp
      field_simp
      ring
  obtain ⟨m, hm, hnear⟩ : ∃ m > 0, ∀ y ∈ closedBall (0 : E3) 1,
      g y < m → |S y| < m → D y := by
    rcases (closedBall (0 : E3) 1 \ {y | D y}).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy _ _ => by_contra fun hn => h.le ⟨hy, hn⟩⟩
    obtain ⟨z, hz, hmin⟩ := (hK.diff hD).exists_isMinOn h
      ((hgc.continuous.max hSc.continuous.abs).continuousOn)
    refine ⟨max (g z) |S z|, lt_of_not_ge fun hle => ?_, fun y hy h1 h2 =>
      by_contra fun hn => (hmin ⟨hy, hn⟩).not_gt (max_lt h1 h2)⟩
    obtain ⟨h1, h2⟩ := max_le_iff.1 hle
    exact hz.2 (hDeq z ((hg0 z).1 (h1.antisymm ((hg1 z).2 (mem_closedBall_zero_iff.1 hz.1))))
      (abs_nonpos_iff.1 h2))
  -- a shell in which `g` falls outwards and `S` moves less than `m`
  obtain ⟨a₁, ha₁, ha₁m⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hSc.continuous.continuousOn) m hm
  obtain ⟨a₂, ha₂, hfall⟩ : ∃ a > 0, ∀ y : E3, 1 - a ≤ ‖y‖ → ‖y‖ ≤ 1 → fderiv ℝ g y y < 0 := by
    set B := closedBall (0 : E3) 1 ∩ {y | 0 ≤ fderiv ℝ g y y}
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y _ hy => lt_of_not_ge fun hn =>
        h.le ⟨mem_closedBall_zero_iff.2 hy, hn⟩⟩
    obtain ⟨z, hz, hmax⟩ := (hK.inter_right (isClosed_le continuous_const
      (hgd.clm_apply continuous_id))).exists_isMaxOn h continuous_norm.continuousOn
    have hz1 : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1) fun h1 =>
      (hrad z h1).2.not_ge hz.2
    refine ⟨(1 - ‖z‖) / 2, by linarith, fun y hy hy1 => lt_of_not_ge fun hn => ?_⟩
    have := hmax ⟨mem_closedBall_zero_iff.2 hy1, hn⟩
    simp only [mem_ofPred_eq] at this
    linarith
  set a := min (min a₁ a₂) (1 / 2) with ha_def
  have ha : 0 < a := lt_min (lt_min ha₁ ha₂) (by norm_num)
  have haa : a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ 1 / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hinner : (closedBall (0 : E3) (1 - a)).Nonempty := ⟨0, by simp; linarith [haa.2.2]⟩
  obtain ⟨z, hz, hzmin⟩ := (isCompact_closedBall (0 : E3) (1 - a)).exists_isMinOn hinner
    hgc.continuous.continuousOn
  have hgz : 0 < g z := by
    have hz' := mem_closedBall_zero_iff.1 hz
    exact lt_of_le_of_ne ((hg1 z).2 (by linarith)) fun h => by linarith [(hg0 z).1 h.symm]
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hm hgz) one_pos)] with η hη
  obtain ⟨hη0, hη1⟩ := hη
  simp only [lt_min_iff] at hη1
  set V := {y | 0 < g y ∧ g y < η ∧ S y < η}
  have hV : IsOpen V := (isOpen_lt continuous_const hgc.continuous).inter
    ((isOpen_lt hgc.continuous continuous_const).inter (isOpen_lt hSc.continuous continuous_const))
  have hnorm : ∀ {y}, y ∈ V → ‖y‖ < 1 ∧ 1 - a < ‖y‖ := fun {y} hy =>
    ⟨lt_of_le_of_ne ((hg1 y).1 hy.1.le) fun h => hy.1.ne' ((hg0 y).2 h),
      lt_of_not_ge fun h => ((hy.2.1.trans hη1.1.2).trans_le
        (hzmin (mem_closedBall_zero_iff.2 h))).false⟩
  -- every point is joined to one with sign at most `-m` on its level
  have hlow : ∀ y ∈ V, ∃ q, JoinedIn V y q ∧ S q ≤ -m := fun y hy => by
    set L := closedBall (0 : E3) 1 ∩ {q | g q = g y ∧ S q ≤ S y}
    have hL : IsCompact L := hK.inter_right ((isClosed_eq hgc.continuous continuous_const).inter
      (isClosed_le hSc.continuous continuous_const))
    have hLV : L ⊆ V := fun q hq =>
      ⟨hq.2.1.symm ▸ hy.1, hq.2.1.symm ▸ hy.2.1, hq.2.2.trans_lt hy.2.2⟩
    obtain ⟨q, hqC, hq, hqE⟩ := exists_mem_closure_component_of_descent (E := {q | S q ≤ -m})
      hV hL hSc.continuous.continuousOn
      (fun q hq => or_iff_not_imp_left.2 fun hn => ⟨hLV hq, by
        have hs : D q := hnear q hq.1 ((hLV hq).2.1.trans hη1.1.1)
          (abs_lt.2 ⟨not_le.1 hn, (hLV hq).2.2.trans hη1.1.1⟩)
        refine (frequently_lt_on_level (N := E3) hV (hLV hq) hgc.contMDiff.contMDiffOn
          hSc.contMDiff.contMDiffOn hs).mono fun w ⟨hw1, hw2⟩ => ⟨⟨?_, hw1.trans hq.2.1,
            hw2.le.trans hq.2.2⟩, hw2⟩
        exact mem_closedBall_zero_iff.2 ((hg1 w).1 (hw1 ▸ (hLV hq).1.le))⟩)
      hy ⟨mem_closedBall_zero_iff.2 (hnorm hy).1.le, rfl, le_rfl⟩
    refine ⟨q, ?_, hqE⟩
    have hC : IsOpen (connectedComponentIn V q) := hV.connectedComponentIn
    obtain ⟨w, hwq, hwy⟩ := mem_closure_iff.1 hqC _ hC (mem_connectedComponentIn (hLV hq))
    have hmem : q ∈ connectedComponentIn V y := by
      rw [connectedComponentIn_eq hwy, ← connectedComponentIn_eq hwq]
      exact mem_connectedComponentIn (hLV hq)
    exact ((hV.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hy)).joinedIn y (mem_connectedComponentIn hy) q hmem
      |>.mono (connectedComponentIn_subset _ _)
  -- outwards along the ray such a point stays in the germ
  have hray : ∀ q ∈ V, S q ≤ -m → ∀ t, 1 ≤ t → t * ‖q‖ < 1 → t • q ∈ V ∧ S (t • q) < 0 := by
    intro q hq hqm t ht htq
    have hn : ∀ r, 1 ≤ r → r ≤ t → 1 - a₂ ≤ ‖r • q‖ ∧ ‖r • q‖ ≤ 1 := fun r h1 h2 => by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact ⟨by nlinarith [(hnorm hq).2, haa.2.1, norm_nonneg q],
        by nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg q)]⟩
    have hle : g (t • q) ≤ g q := by
      simpa using apply_smul_le hgc one_pos ht fun r hr =>
        hfall _ (hn r hr.1 hr.2).1 (hn r hr.1 hr.2).2
    have htn : ‖t • q‖ < 1 := by rwa [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hdist : dist (t • q) q < a₁ := by
      have : t • q - q = (t - 1) • q := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [(hnorm hq).2, haa.1]
    have hSt := ha₁m (t • q) (mem_closedBall_zero_iff.2 htn.le) q
      (mem_closedBall_zero_iff.2 (hnorm hq).1.le) hdist
    rw [Real.dist_eq] at hSt
    have h0 : S (t • q) < 0 := by linarith [(abs_lt.1 hSt).2]
    exact ⟨⟨lt_of_le_of_ne ((hg1 _).2 htn.le) fun h => htn.ne ((hg0 _).1 h.symm),
      hle.trans_lt hq.2.1, h0.trans hη0⟩, h0⟩
  -- near a compact part of the hemisphere the cone over it lies in the germ
  have hcone : ∀ P : Set E3, IsCompact P → (∀ y ∈ P, ‖y‖ = 1 ∧ S y < 0) →
      ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico t₀ 1, ∀ y ∈ P, t • y ∈ V := by
    intro P hP hPy
    have hev : ∀ y ∈ P, ∀ᶠ p in 𝓝 (1 : ℝ) ×ˢ 𝓝 y, g (p.1 • p.2) < η ∧ S (p.1 • p.2) < η := by
      intro y hy
      rw [← nhds_prod_eq]
      have hc : Continuous fun p : ℝ × E3 => p.1 • p.2 := continuous_fst.smul continuous_snd
      exact ((hgc.continuous.comp hc).continuousAt.eventually (gt_mem_nhds (by
          simp [(hg0 y).2 (hPy y hy).1, hη0]))).and
        ((hSc.continuous.comp hc).continuousAt.eventually (gt_mem_nhds (by
          simpa using (hPy y hy).2.trans hη0)))
    have h := hP.eventually_forall_of_forall_eventually (x₀ := (1 : ℝ))
      (P := fun t y => g (t • y) < η ∧ S (t • y) < η) fun y hy => by
        rw [nhds_prod_eq]; exact hev y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨max (1 - δ / 2) (1 / 2), ⟨by positivity, max_lt (by linarith) (by norm_num)⟩,
      fun t ht y hy => ?_⟩
    have h1 : 1 - δ / 2 ≤ t := (le_max_left _ _).trans ht.1
    have h2 : 1 / 2 ≤ t := (le_max_right _ _).trans ht.1
    have h3 := hball (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]) y hy
    have hn : ‖t • y‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), (hPy y hy).1, mul_one]; exact ht.2
    exact ⟨lt_of_le_of_ne ((hg1 _).2 hn.le) fun h => hn.ne ((hg0 _).1 h.symm), h3⟩
  -- the pole
  set p : E3 := EuclideanSpace.single 2 (-κ / |κ|) with hp
  have hp1 : ‖p‖ = 1 := by
    simp [hp, PiLp.norm_single, abs_ne_zero.2 hκ]
  have hpS : S p < 0 := (hS p hp1).2 (by
    have : κ * (-κ / |κ|) = -|κ| := by
      field_simp
      rw [sq_abs]
    simp [hp, this, abs_pos.2 hκ])
  obtain ⟨t₁, ht₁, hpole⟩ := hcone {p} isCompact_singleton (by simp [hp1, hpS])
  refine ⟨t₁ • p, hpole t₁ ⟨le_rfl, ht₁.2⟩ p rfl, fun {y} hy => (JoinedIn.symm ?_)⟩
  obtain ⟨q, hyq, hqm⟩ := hlow y hy
  refine hyq.trans ?_
  have hq := hyq.target_mem
  have hqn : 0 < ‖q‖ := by linarith [(hnorm hq).2, haa.2.2]
  set u := ‖q‖⁻¹ • q with hu_def
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hqn)
  have hu : S u < 0 := by
    have hd : dist u q < a₁ := by
      rw [dist_eq_norm, show u - q = (‖q‖⁻¹ - 1) • q by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact (one_le_inv₀ hqn).2 (hnorm hq).1.le),
        sub_mul, inv_mul_cancel₀ hqn.ne', one_mul]
      linarith [(hnorm hq).2, haa.1]
    have := ha₁m u (mem_closedBall_zero_iff.2 hu1.le) q
      (mem_closedBall_zero_iff.2 (hnorm hq).1.le) hd
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  -- a path in the hemisphere from the direction to the pole
  let w : ℝ → E3 := fun r => (1 - r) • u + r • p
  have hw2 : ∀ r ∈ Icc (0 : ℝ) 1, κ * w r 2 < 0 := fun r hr => by
    have h1 := (hS u hu1).1 hu
    have h2 := (hS p hp1).1 hpS
    have : κ * w r 2 = (1 - r) * (κ * u 2) + r * (κ * p 2) := by simp [w]; ring
    rw [this]
    rcases hr.1.eq_or_lt with rfl | h
    · simpa using h1
    · nlinarith [hr.2, mul_neg_of_pos_of_neg h h2, mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 hr.2) h1.le]
  have hw0 : ∀ r ∈ Icc (0 : ℝ) 1, w r ≠ 0 := fun r hr h => by simpa [h] using hw2 r hr
  have hwc : Continuous w := by fun_prop
  have hγc : ContinuousOn (fun r => ‖w r‖⁻¹ • w r) (Icc 0 1) := fun r hr =>
    (((continuous_norm.comp hwc).continuousAt.inv₀ (norm_ne_zero_iff.2 (hw0 r hr))).smul
      hwc.continuousAt).continuousWithinAt
  obtain ⟨t₂, ht₂, hpath⟩ := hcone _ (isCompact_Icc.image_of_continuousOn hγc) (by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨norm_smul_inv_norm (hw0 r hr), (hS _ (norm_smul_inv_norm (hw0 r hr))).2 ?_⟩
    rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 (hw0 r hr))) (hw2 r hr))
  set t := max (max t₁ t₂) ‖q‖
  have ht : t < 1 := max_lt (max_lt ht₁.2 ht₂.2) (hnorm hq).1
  have ht0 : ‖q‖ ≤ t := le_max_right _ _
  have htu : t • u ∈ V ∧ JoinedIn V q (t • u) := by
    have hsub : ∀ r ∈ Icc ‖q‖ t, r • u ∈ V := fun r hr => by
      rw [hu_def, smul_smul]
      refine (hray q hq hqm _ ?_ ?_).1
      · rw [← div_eq_mul_inv, one_le_div hqn]; exact hr.1
      · rw [mul_assoc, inv_mul_cancel₀ hqn.ne', mul_one]; linarith [hr.2]
    refine ⟨hsub t (right_mem_Icc.2 ht0), ?_⟩
    have hpc : IsPathConnected ((fun r : ℝ => r • u) '' Icc ‖q‖ t) :=
      ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 ht0)).image (by fun_prop)
    have hq' : ‖q‖ • u = q := by rw [hu_def, smul_smul, mul_inv_cancel₀ hqn.ne', one_smul]
    have := hpc.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.2 ht0)) _
      (mem_image_of_mem _ (right_mem_Icc.2 ht0))
    rw [hq'] at this
    exact this.mono (by rintro _ ⟨r, hr, rfl⟩; exact hsub r hr)
  refine htu.2.trans ?_
  have hsphere : IsPathConnected ((fun r => t • ‖w r‖⁻¹ • w r) '' Icc (0 : ℝ) 1) :=
    ((convex_Icc _ _).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩).image'
      (hγc.const_smul t)
  have hto : JoinedIn V (t • u) (t • p) := by
    have := hsphere.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)) _
      (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
    simp only [w, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, hu1, hp1, inv_one]
      at this
    exact this.mono (by
      rintro _ ⟨r, hr, rfl⟩
      exact hpath t ⟨(le_max_right _ _).trans (le_max_left _ _), ht⟩ _ ⟨r, hr, rfl⟩)
  refine hto.trans ?_
  have hpc : IsPathConnected ((fun r : ℝ => r • p) '' Icc t₁ t) :=
    ((convex_Icc _ _).isPathConnected
      (nonempty_Icc.2 ((le_max_left _ _).trans (le_max_left _ _)))).image (by fun_prop)
  exact (hpc.joinedIn _ (mem_image_of_mem _ (right_mem_Icc.2
    ((le_max_left _ _).trans (le_max_left _ _)))) _ (mem_image_of_mem _ (left_mem_Icc.2
      ((le_max_left _ _).trans (le_max_left _ _))))).mono (by
    rintro _ ⟨r, hr, rfl⟩
    exact hpole r ⟨hr.1, hr.2.trans_lt ht⟩ p rfl)

/-- **The germs of a ball are onto.**  For a taut piece whose edge is a sphere and whose sutures
are connected the germs along both parts of the edge are onto in the open side. -/
theorem isGermOnto_of_ball (P : Piece SphereThree) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : E3) 1)) (hs : IsConnected P.sutures) :
    IsGermOnto P.height P.sign := by
  obtain ⟨φ, hφ, hφ', htg, hside, hedge, hsign⟩ := exists_chart_equator P ht he hs
  obtain ⟨g, S, hg, hS, hgc, hSc, hg1, hg0, hrad, htr⟩ := chart_data hφ hφ' htg hside hedge
  simp only [← hS] at hsign
  have hminus := eventually_isPathConnected_germ hgc hSc hg1 hg0 hrad htr one_ne_zero fun y hy => by
    rw [one_mul, lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, (hsign y hy).1, not_lt, ne_eq,
      (hsign y hy).2]
  have hplus := eventually_isPathConnected_germ hgc hSc.neg hg1 hg0 hrad
    (fun y hy h0 => by
      obtain ⟨v, hv, hne⟩ := htr y hy (neg_eq_zero.1 h0)
      exact ⟨v, hv, by simpa [fderiv_neg] using hne⟩)
    (κ := -1) (by norm_num) fun y hy => by
      show -S y < 0 ↔ _
      rw [neg_one_mul, neg_lt_zero, neg_lt_zero, (hsign y hy).1]
  filter_upwards [hminus, hplus] with η h₁ h₂
  have hsrc : ∀ {x}, 0 ≤ P.height x → x ∈ φ.source ∧ φ.symm (φ x) = x := fun {x} hx => by
    obtain ⟨y, -, rfl⟩ := hside.le (show x ∈ P.side from hx)
    exact ⟨φ.map_target (htg ▸ mem_univ y), by rw [φ.right_inv (htg ▸ mem_univ y)]⟩
  have hc : Continuous φ.symm := continuousOn_univ.1 (htg ▸ φ.continuousOn_symm)
  have key : ∀ {T : E3 → ℝ} {u : SphereThree → ℝ}, (∀ y, T y = u (φ.symm y)) →
      IsPathConnected {y | 0 < g y ∧ g y < η ∧ T y < η} →
      IsGroupoidOnto (sideGerm P.height u η) {x | 0 < P.height x} := by
    intro T u hT hV
    set U := sideGerm P.height u η
    set B := {x | 0 < P.height x}
    have hU : IsPathConnected U := by
      convert hV.image hc using 1
      ext x
      constructor
      · intro hx
        exact ⟨φ x, by simpa [U, sideGerm, hg, hT, (hsrc hx.1.le).2] using hx, (hsrc hx.1.le).2⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [U, sideGerm, hg, hT] using hy
    have hB : Convex ℝ {y | 0 < g y} := by
      have h : {y | 0 < g y} = ball (0 : E3) 1 := by
        ext y
        rw [mem_ofPred_eq, mem_ball_zero_iff, lt_iff_le_and_ne, lt_iff_le_and_ne, hg1, ne_eq,
          eq_comm, hg0]
      rw [h]
      exact convex_ball (0 : E3) 1
    obtain ⟨c, hc₀, -⟩ := id hU
    refine ⟨fun x hx => hx.1, fun b hb => ?_, fun {a a'} ha ha' p hp => ?_⟩
    · have hJ : JoinedIn B b c := by
        have hBp : IsPathConnected B := by
          convert (hB.isPathConnected ⟨φ c, by
            simpa [hg, (hsrc hc₀.1.le).2] using hc₀.1⟩).image hc using 1
          ext x
          constructor
          · exact fun hx => ⟨φ x, by simpa [B, hg, (hsrc (le_of_lt hx)).2] using hx,
              (hsrc (le_of_lt hx)).2⟩
          · rintro ⟨y, hy, rfl⟩
            simpa [B, hg] using hy
        exact hBp.joinedIn b hb c hc₀.1
      exact ⟨c, hc₀, hJ.somePath, hJ.somePath_mem⟩
    · have hJ := hU.joinedIn a ha a' ha'
      have hq : ∀ t, hJ.somePath t ∈ B := fun t => (hJ.somePath_mem t).1
      refine ⟨hJ.somePath, hJ.somePath_mem, ?_⟩
      have hin : ∀ {x}, x ∈ B → φ x ∈ {y | 0 < g y} := fun {x} hx => by
        simpa [B, hg, (hsrc (le_of_lt hx)).2] using hx
      have hcont : ContinuousOn φ B := φ.continuousOn.mono fun x hx => (hsrc (le_of_lt hx)).1
      let L : I × I → E3 := fun r => (1 - (r.1 : ℝ)) • φ (p r.2) + (r.1 : ℝ) • φ (hJ.somePath r.2)
      have hL : ∀ r, L r ∈ {y | 0 < g y} := fun r => hB (hin (hp r.2)) (hin (hq r.2))
        (sub_nonneg.2 r.1.2.2) r.1.2.1 (sub_add_cancel _ _)
      have hLc : Continuous L :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hcont.comp_continuous (p.continuous.comp continuous_snd) fun r => hp r.2)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (hcont.comp_continuous (hJ.somePath.continuous.comp continuous_snd) fun r => hq r.2))
      refine Path.HomotopicIn.of_homotopy
        { toFun := fun r => φ.symm (L r)
          continuous_toFun := hc.comp hLc
          map_zero_left := fun t => by simp [L, (hsrc (le_of_lt (hp t))).2]
          map_one_left := fun t => by simp [L, (hsrc (le_of_lt (hq t))).2]
          prop' := fun t r hr => ?_ } fun r => show 0 < P.height (φ.symm (L r)) from hg (L r) ▸ hL r
      rcases hr with rfl | rfl
      · simp [L, ← add_smul, (hsrc (le_of_lt (ha.1 : 0 < P.height a))).2]
      · simp [L, ← add_smul, (hsrc (le_of_lt (ha'.1 : 0 < P.height a'))).2]
  exact ⟨key hS h₁, key (fun y => by rw [Pi.neg_apply, hS]) h₂⟩

end FarFloer.FibredDetection
