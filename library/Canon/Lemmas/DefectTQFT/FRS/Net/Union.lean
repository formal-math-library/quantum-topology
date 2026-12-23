/-
Unions of nets: circles and stubs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Crossing
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Unions of nets

* `DefectTQFT.Net.IsNet.union`, `DefectTQFT.Net.IsStar.exists_union`: unions of nets and of stars
  with distinct directions.
* `DefectTQFT.Net.exists_star_rim`: the circle of a disc is a star at each of its points, tangent
  to the circle.
* `DefectTQFT.Net.IsNet.union_rim`: a net with a circle that cuts it cleanly is a net.
* `DefectTQFT.Net.exists_star_inward`, `DefectTQFT.Net.exists_star_outward`: the parts of a net
  inside and outside a circle that it crosses are single rays at the crossing.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Stars in one disc with distinct directions at the apex form a star in small discs. -/
theorem IsStar.exists_union {n m : ℕ} {G H : Set X} {E : Disc X} {θ : Fin n → ℝ → ℝ}
    {η : Fin m → ℝ → ℝ} (hG : IsStar G E θ) (hH : IsStar H E η)
    (hne : ∀ i j, dir (θ i 0) ≠ dir (η j 0)) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ E.radius ∧ ∀ r (hr : 0 < r) (hle : r ≤ E.radius), r ≤ r₀ →
      IsStar (G ∪ H) (E.shrink r hr hle) (Fin.append θ η) := by
  have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ i j, dir (θ i ρ) ≠ dir (η j ρ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    refine (((continuous_dir.comp (hG.continuous i)).sub
      (continuous_dir.comp (hH.continuous j))).continuousAt.eventually_ne (y := 0)
      (sub_ne_zero.2 (hne i j))).mono fun ρ h => sub_ne_zero.1 h
  obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min E.radius (e / 2), lt_min E.radius_pos (by linarith), min_le_left _ _,
    fun r hr hle hrr => ?_⟩
  have hrays : ∀ R, rays E.centre (Fin.append θ η) R =
      rays E.centre θ R ∪ rays E.centre η R := by
    intro R
    ext z
    simp only [rays, mem_union, mem_insert_iff, mem_iUnion]
    constructor
    · rintro (rfl | ⟨k, hk⟩)
      · exact Or.inl (Or.inl rfl)
      · induction k using Fin.addCases with
        | left i => exact Or.inl (Or.inr ⟨i, by simpa using hk⟩)
        | right j => exact Or.inr (Or.inr ⟨j, by simpa using hk⟩)
    · rintro ((rfl | ⟨i, hi⟩) | (rfl | ⟨j, hj⟩))
      exacts [Or.inl rfl, Or.inr ⟨Fin.castAdd m i, by simpa using hi⟩, Or.inl rfl,
        Or.inr ⟨Fin.natAdd n j, by simpa using hj⟩]
  refine ⟨Nat.add_pos_left hG.pos m, fun k => ?_, fun k => ?_, fun ρ hρ => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left i => simpa using hG.continuous i
    | right j => simpa using hH.continuous j
  · induction k using Fin.addCases with
    | left i => simpa using (hG.shrink hr hle).smooth i
    | right j => simpa using (hH.shrink hr hle).smooth j
  · have hnear := hesub (y := ρ) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
      have : r ≤ e / 2 := hrr.trans (min_le_right _ _)
      have : ρ ≤ r := hρ.2
      linarith)
    intro k k' h
    induction k using Fin.addCases with
    | left i =>
      induction k' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left] at h
        rw [(hG.shrink hr hle).separated ρ hρ h]
      | right j' =>
        simp only [Fin.append_left, Fin.append_right] at h
        exact absurd h (hnear i j')
    | right j =>
      induction k' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left, Fin.append_right] at h
        exact absurd h.symm (hnear i' j)
      | right j' =>
        simp only [Fin.append_right] at h
        rw [(hH.shrink hr hle).separated ρ hρ h]
  · show E.coord '' ((G ∪ H) ∩ (E.shrink r hr hle).carrier) = rays E.centre (Fin.append θ η) r
    rw [union_inter_distrib_right, image_union, hrays]
    exact congrArg₂ (· ∪ ·) (hG.shrink hr hle).image_eq (hH.shrink hr hle).image_eq

/-- A set agreeing with a star near its apex has a star there. -/
theorem IsStar.hasStar_congr {n : ℕ} {G G' : Set X} {E : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G E θ) {U : Set X} (hU : U ∈ 𝓝 E.centrePt) (hGG' : G ∩ U = G' ∩ U) :
    HasStar G' E.centrePt := by
  obtain ⟨r₀, hr₀, hr₀E, hs⟩ := h.congr_nhds hU hGG'
  exact ⟨E.shrink r₀ hr₀ hr₀E, n, θ, rfl, hs r₀ hr₀ hr₀E le_rfl⟩

/-- A set agreeing with a net near one of its points has a star there. -/
theorem HasStar.congr {G G' : Set X} {x : X} (h : HasStar G x) {U : Set X} (hU : U ∈ 𝓝 x)
    (hGG' : G ∩ U = G' ∩ U) : HasStar G' x := by
  obtain ⟨E, n, θ, rfl, hs⟩ := h
  exact hs.hasStar_congr hU hGG'

/-- A net with a closed set is a net as soon as there are stars on the new set. -/
theorem IsNet.union {G H : Set X} (hG : IsNet G) (hH : IsClosed H)
    (hstar : ∀ x ∈ H, HasStar (G ∪ H) x) : IsNet (G ∪ H) where
  isClosed := hG.isClosed.union hH
  boundary_subset := hG.boundary_subset.trans subset_union_left
  hasStar x hx := by
    by_cases hxH : x ∈ H
    · exact hstar x hxH
    · exact (hG.hasStar x (hx.resolve_right hxH)).congr (hH.isOpen_compl.mem_nhds hxH)
        (by rw [union_inter_distrib_right, inter_compl_self, union_empty])

/-- The halves of a circle at one of its points that stay in the half plane: the signs, and a
range of angles. -/
theorem exists_halves (D E : Disc X) {a : ℝ}
    (hcen : E.centre = polar D.centre D.radius a) :
    ∃ (σ : Finset ℝ) (w : ℝ), 0 < w ∧ w < Real.pi / 2 ∧
      (σ.card = (if E.centre 0 = 0 then 1 else 2) ∧ ∀ ε ∈ σ, ε = 1 ∨ ε = -1) ∧
      (∀ ε ∈ σ, ∀ s ∈ Icc 0 w, polar D.centre D.radius (a + ε * s) ∈ upper) ∧
      ∀ δ : ℝ, |δ| ≤ w → polar D.centre D.radius (a + δ) ∈ upper →
        ∃ ε ∈ σ, ∃ s ∈ Icc 0 w, δ = ε * s := by
  have hR := D.radius_pos
  rcases (show 0 ≤ E.centre 0 from E.centre_mem).eq_or_lt with h0 | h0
  · have hc0 : D.centre 0 = 0 := D.centred.resolve_right fun hlt => by
      have := PiLp.dist_apply_le (p := 2) E.centre D.centre 0
      rw [← h0, Real.dist_eq, zero_sub, abs_neg] at this
      rw [hcen, dist_polar, abs_of_pos hR] at this
      linarith [le_abs_self (D.centre 0)]
    have hcos : Real.cos a = 0 := by
      have := congrArg (fun v : Plane => v 0) hcen
      simp [polar, hc0, ← h0, hR.ne'] at this
      linarith [this]
    have hsin : Real.sin a = 1 ∨ Real.sin a = -1 := by
      have := Real.sin_sq_add_cos_sq a
      rw [hcos] at this
      have : (Real.sin a - 1) * (Real.sin a + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hval : ∀ δ : ℝ, polar D.centre D.radius (a + δ) 0 =
        D.radius * (-(Real.sin a) * Real.sin δ) := fun δ => by
      simp [polar, hc0, Real.cos_add, hcos]
    refine ⟨{-(Real.sin a)}, 1, one_pos, by linarith [Real.pi_gt_three],
      ⟨by rw [Finset.card_singleton, if_pos h0.symm],
        by simpa [neg_eq_iff_eq_neg, or_comm] using hsin⟩,
      fun ε hε s hs => ?_, fun δ hδ hu => ?_⟩
    · rw [Finset.mem_singleton] at hε
      show 0 ≤ polar D.centre D.radius (a + ε * s) 0
      rw [hval, hε]
      rcases hsin with h | h <;> rw [h] <;>
        simp only [neg_mul, one_mul, Real.sin_neg, neg_neg] <;>
        exact mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi hs.1
          (by linarith [hs.2, Real.pi_gt_three]))
    · refine ⟨_, Finset.mem_singleton_self _, -(Real.sin a) * δ, ⟨?_, ?_⟩, ?_⟩
      · have hu' : 0 ≤ -(Real.sin a) * Real.sin δ :=
          nonneg_of_mul_nonneg_right (hval δ ▸ hu) hR
        by_contra hneg
        push Not at hneg
        rcases hsin with h | h <;> rw [h] at hu' hneg
        · have := Real.sin_pos_of_pos_of_lt_pi (x := δ) (by linarith)
            (by linarith [(abs_le.1 hδ).2, Real.pi_gt_three])
          linarith
        · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := δ) (by linarith)
            (by linarith [(abs_le.1 hδ).1, Real.pi_gt_three])
          linarith
      · rcases hsin with h | h <;> rw [h] <;> linarith [(abs_le.1 hδ).1, (abs_le.1 hδ).2]
      · rcases hsin with h | h <;> rw [h] <;> ring
  · have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < polar D.centre D.radius (a + δ) 0 := by
      refine Filter.Tendsto.eventually_const_lt ?_ (Continuous.tendsto ?_ 0)
      · simpa [← hcen] using h0
      · exact (PiLp.continuous_apply 2 _ 0).comp
          (continuous_polar _ continuous_const (continuous_const.add continuous_id))
    obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨{1, -1}, min (e / 2) 1, lt_min (by linarith) one_pos,
      (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]),
      ⟨by rw [Finset.card_pair (by norm_num), if_neg h0.ne'], by simp⟩,
      fun ε hε s hs => ?_, fun δ hδ _ => ?_⟩
    · have hε1 : |ε| = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hε
        rcases hε with h | h <;> simp [h]
      exact (hesub (y := ε * s) (by
        rw [Real.dist_eq, sub_zero, abs_mul, hε1, one_mul, abs_of_nonneg hs.1]
        linarith [hs.2.trans (min_le_left (e / 2) 1)])).le
    · rcases le_total 0 δ with h | h
      · exact ⟨1, by simp, δ, ⟨h, (le_abs_self δ).trans hδ⟩, by ring⟩
      · exact ⟨-1, by simp, -δ, ⟨by linarith, (neg_le_abs δ).trans hδ⟩, by ring⟩

/-- The velocity of a half of a circle. -/
theorem derivWithin_half (c : Plane) (R a ε : ℝ) {w : ℝ} (hw : 0 < w) :
    derivWithin (fun s => polar c R (a + ε * s)) (Icc 0 w) 0 =
      (R * ε) • dir (a + Real.pi / 2) := by
  have h1 : HasDerivAt (fun s => a + ε * s) (ε * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul _).const_add a
  have h2 : HasDerivAt (fun s => polar c R (a + ε * s))
      (R • ((ε * 1) • dir (a + ε * 0 + Real.pi / 2))) 0 :=
    ((hasDerivAt_dir_comp h1).const_smul R).const_add c
  rw [h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hw 0 (left_mem_Icc.2 hw.le))]
  simp [smul_smul]

/-- A half of a circle does not come back to its start within less than half a turn. -/
theorem half_ne_start {c : Plane} {R a ε w t : ℝ} (hR : R ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (hwπ : w < Real.pi / 2) (ht : t ∈ Ioc 0 w) :
    polar c R (a + ε * t) ≠ polar c R a := by
  intro h
  have h' : dir (a + ε * t) = dir a := smul_right_injective _ hR (add_left_cancel h)
  obtain ⟨k, hk⟩ := dir_eq_dir_iff.1 h'.symm
  have hε' : |ε| = 1 := by rcases hε with h | h <;> simp [h]
  have habs : |ε * t| = |(k : ℝ)| * (2 * Real.pi) := by
    rw [show ε * t = k * (2 * Real.pi) by linarith, abs_mul,
      abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
  rw [abs_mul, hε', one_mul, abs_of_pos ht.1] at habs
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at habs
    linarith [ht.1]
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    nlinarith [ht.2, Real.pi_gt_three]

/-- **The circle of a disc is a star at each of its points**, of one or two rays tangent to the
circle, in the discs around the point in the chart of the disc. -/
theorem exists_star_rim (D E : Disc X) (hEc : E.chart = D.chart) (hp : E.centrePt ∈ D.rim) :
    ∃ (m : ℕ) (η : Fin m → ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ r₀ ≤ E.radius ∧
      m = (if E.centre 0 = 0 then 1 else 2) ∧
      (∀ j, ⟪dir (η j 0), D.coord E.centrePt - D.centre⟫ = 0) ∧
      ∀ r (hr : 0 < r) (hle : r ≤ E.radius), r ≤ r₀ → IsStar D.rim (E.shrink r hr hle) η := by
  classical
  have hR := D.radius_pos
  have hcd : ∀ y, E.coord y = D.coord y := fun y => by rw [Disc.coord, hEc]; rfl
  have hd : dist (D.coord E.centrePt) D.centre = D.radius := mem_sphere.1 hp.2
  obtain ⟨a, ha⟩ := exists_polar_eq D.centre (D.coord E.centrePt)
  rw [hd] at ha
  have hcen : E.centre = polar D.centre D.radius a := by rw [← E.coord_centrePt, hcd, ha]
  set γ : ℝ → ℝ → Plane := fun ε s => polar D.centre D.radius (a + ε * s) with hγ
  obtain ⟨σ, w, hw, hwπ, hσ, hup, hcover⟩ := exists_halves D E hcen
  obtain ⟨hσcard, hσ1⟩ := hσ
  have hσne : σ.Nonempty := Finset.card_pos.1 (hσcard ▸ by split_ifs <;> norm_num)
  set e := σ.equivFin.symm with he
  set v : Plane := dir (a + Real.pi / 2) with hv
  have hv0 : v ≠ 0 := fun h => by
    have := norm_dir (a + Real.pi / 2)
    rw [← hv, h, norm_zero] at this
    exact zero_ne_one this
  have hder : ∀ j, derivWithin (γ (e j)) (Icc 0 w) 0 = (D.radius * (e j : ℝ)) • v := fun j =>
    derivWithin_half D.centre D.radius a _ hw
  have hcoef : ∀ j, D.radius * (e j : ℝ) ≠ 0 := fun j => by
    rcases hσ1 _ (e j).2 with h | h <;> simp [h, hR.ne']
  obtain ⟨α, hαc, hαa, hαev⟩ := exists_angle_near (c := D.centre) (t := a) hR
  have hev' : ∀ᶠ z in 𝓝 (polar D.centre D.radius a),
      polar D.centre (dist z D.centre) (α z) = z ∧ dist (α z) a < w :=
    hαev.and ((hαc.tendsto.eventually (Metric.ball_mem_nhds _ hw)).mono fun z hz => by
      exact hαa ▸ mem_ball.1 hz)
  set U : Set X := E.chart.source ∩
    E.coord ⁻¹' {z | polar D.centre (dist z D.centre) (α z) = z ∧ dist (α z) a < w} with hU
  have hUn : U ∈ 𝓝 E.centrePt := inter_mem (E.chart.open_source.mem_nhds E.centrePt_mem_source)
    ((E.continuousOn_coord.continuousAt (mem_of_superset
      (E.isOpen_openPart.mem_nhds E.centrePt_mem_openPart) E.openPart_subset_carrier)).preimage_mem_nhds
        (by rwa [E.coord_centrePt, hcen]))
  obtain ⟨η, r₀, hr₀, hr₀E, hdir, hstar⟩ := exists_star_of_curves E (Finset.card_pos.2 hσne) hw
    (γ := fun j => γ (e j))
    (fun j => by simp [hγ, hcen])
    (fun j => by
      show ContDiffOn ℝ ∞ (fun s => D.centre + D.radius • dir (a + (e j : ℝ) * s)) (Icc 0 w)
      exact (contDiff_const.add ((contDiff_dir.comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))).const_smul D.radius)).contDiffOn)
    (fun j => by rw [hder j]; exact smul_ne_zero (hcoef j) hv0)
    (fun j i c hc h => e.injective <| Subtype.ext <| by
      rw [hder j, hder i, smul_smul] at h
      have h' := smul_left_injective ℝ hv0 h
      rcases hσ1 _ (e j).2 with hj | hj <;> rcases hσ1 _ (e i).2 with hi | hi <;>
        rw [hj, hi] at h' ⊢ <;> nlinarith)
    (fun j t ht => by rw [hcen]; exact half_ne_start hR.ne' (hσ1 _ (e j).2) hwπ ht)
    (fun j t ht => hup _ (e j).2 t ht)
    (G := D.rim) hUn
    (fun y hy => by
      obtain ⟨⟨⟨hys, hyp, hyd⟩, hyc⟩, hyD⟩ := And.intro hy (hEc ▸ hy.2.1 : y ∈ D.chart.source)
      constructor
      · rintro ⟨-, hyr⟩
        have hrad : dist (E.coord y) D.centre = D.radius := hcd y ▸ mem_sphere.1 hyr
        rw [hrad] at hyp
        have hab : |α (E.coord y) - a| ≤ w := (Real.dist_eq _ _ ▸ hyd).le
        obtain ⟨ε, hε, s, hs, hδ⟩ := hcover (α (E.coord y) - a) hab (by
          rw [add_sub_cancel, hyp]
          exact E.coord_nonneg hys)
        obtain ⟨j, hj⟩ := e.surjective ⟨ε, hε⟩
        refine ⟨j, s, hs, ?_⟩
        show E.coord y = polar _ _ (a + (e j : ℝ) * s)
        rw [hj, ← hδ, add_sub_cancel, hyp]
      · rintro ⟨j, s, hs, he'⟩
        refine ⟨hyD, ?_⟩
        show dist (D.coord y) D.centre = D.radius
        rw [← hcd, he', dist_polar, abs_of_pos hR])
  refine ⟨σ.card, η, r₀, hr₀, hr₀E, hσcard, fun j => ?_, hstar⟩
  have hu : D.coord E.centrePt - D.centre = D.radius • dir a := by
    rw [← ha, polar, add_sub_cancel_left]
  have h := hdir j
  rw [hder j] at h
  have h0 := congrArg (fun z : Plane => ⟪z, D.coord E.centrePt - D.centre⟫) h
  simp only [real_inner_smul_left, hu, real_inner_smul_right] at h0
  have hperp : ⟪v, dir a⟫ = 0 := by
    simp [hv, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    ring
  rw [hperp, mul_zero, mul_zero] at h0
  rw [hu, real_inner_smul_right]
  rcases mul_eq_zero.1 h0 with h' | h'
  · exact absurd h' hR.ne'
  · rw [(mul_eq_zero.1 h').resolve_left (norm_ne_zero_iff.2 (smul_ne_zero (hcoef j) hv0)),
      mul_zero]

/-- A closed set cleanly cut by a circle is a star, with the circle, at each point of the
circle. -/
theorem CutsCleanly.hasStar_union_rim {M G : Set X} {D : Disc X}
    (h : CutsCleanly M G D) (hG : IsClosed G) {p : X} (hp : p ∈ D.rim) :
    HasStar (G ∪ D.rim) p := by
  by_cases hpG : p ∈ G
  · obtain ⟨E, θ, hEc, hEp, hs, hout, hin⟩ := h.crossing p ⟨hpG, hp⟩
    obtain ⟨m, η, r₁, hr₁, hr₁E, -, hperp, hη⟩ := exists_star_rim D E hEc (hEp ▸ hp)
    obtain ⟨r₂, hr₂, hr₂E, hu⟩ := (hs.shrink hr₁ hr₁E).exists_union (hη r₁ hr₁ hr₁E le_rfl)
      fun i j he => by
        have hz : ⟪dir (θ i 0), D.coord p - D.centre⟫ = 0 := by rw [he, ← hEp]; exact hperp j
        fin_cases i
        exacts [hout.ne' hz, hin.ne hz]
    exact ⟨(E.shrink r₁ hr₁ hr₁E).shrink r₂ hr₂ hr₂E, _, _, hEp, hu r₂ hr₂ hr₂E le_rfl⟩
  · obtain ⟨E, hEc, -, hEp⟩ := Disc.exists_centred D.chart_mem hp.1
    obtain ⟨m, η, r₁, hr₁, hr₁E, -, -, hη⟩ := exists_star_rim D E hEc (hEp ▸ hp)
    rw [← hEp] at hpG ⊢
    exact ((hη r₁ hr₁ hr₁E le_rfl).hasStar_congr (G' := G ∪ D.rim)
      (hG.isOpen_compl.mem_nhds hpG)
      (by rw [union_inter_distrib_right, inter_compl_self, empty_union]) :
        HasStar _ E.centrePt)

/-- **Adding a circle.** A net with a circle cutting it cleanly is a net. -/
theorem IsNet.union_rim [T2Space X] {M G : Set X} {D : Disc X} (hG : IsNet G)
    (h : CutsCleanly M G D) : IsNet (G ∪ D.rim) :=
  hG.union D.isClosed_rim fun _ hp => h.hasStar_union_rim hG.isClosed hp

/-- A ray of a star is the star of the points of the net on it. -/
theorem IsStar.single {n : ℕ} {G H : Set X} {E : Disc X} {θ : Fin n → ℝ → ℝ} (h : IsStar G E θ)
    (k : Fin n) (hsub : H ∩ E.carrier ⊆ G)
    (hH : ∀ y ∈ G ∩ E.carrier, ∀ j, ∀ ρ ∈ Icc 0 E.radius,
      E.coord y = polar E.centre ρ (θ j ρ) → (y ∈ H ↔ ρ = 0 ∨ j = k)) :
    IsStar H E fun _ : Fin 1 => θ k := by
  refine ⟨one_pos, fun _ => h.continuous k, fun _ => h.smooth k,
    fun ρ _ i j _ => Subsingleton.elim i j, ?_⟩
  ext z
  constructor
  · rintro ⟨y, ⟨hyH, hy⟩, rfl⟩
    have hyG : y ∈ G := hsub ⟨hyH, hy⟩
    rcases mem_insert_iff.1 ((h.mem_iff hy).1 hyG) with hm | hm
    · exact mem_insert_iff.2 (Or.inl hm)
    · obtain ⟨j, ρ, hρ, heq⟩ := mem_iUnion.1 hm
      rcases (hH y ⟨hyG, hy⟩ j ρ hρ heq.symm).1 hyH with h0 | rfl
      · refine mem_insert_iff.2 (Or.inl ?_)
        rw [← heq, h0]
        exact polar_zero _ _
      · exact mem_insert_of_mem _ (mem_iUnion.2 ⟨0, ρ, hρ, heq⟩)
  · intro hz
    obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ ∈ Icc 0 E.radius, polar E.centre ρ (θ k ρ) = z := by
      rcases mem_insert_iff.1 hz with rfl | hz
      · exact ⟨0, left_mem_Icc.2 E.radius_pos.le, polar_zero _ _⟩
      · obtain ⟨_, ρ, hρ, h'⟩ := mem_iUnion.1 hz
        exact ⟨ρ, hρ, ‹_›⟩
    obtain ⟨y, ⟨hyG, hy⟩, hye⟩ : polar E.centre ρ (θ k ρ) ∈ E.coord '' (G ∩ E.carrier) := by
      rw [h.image_eq]
      exact mem_insert_of_mem _ (mem_iUnion.2 ⟨k, ρ, hρ, rfl⟩)
    exact ⟨y, ⟨(hH y ⟨hyG, hy⟩ k ρ hρ hye).2 (Or.inr rfl), hy⟩, hye⟩

/-- **The sides of a crossing.** Near a crossing one ray is inside the circle and one outside. -/
theorem exists_sides {D E : Disc X} {θ : Fin 2 → ℝ → ℝ}
    (hEc : E.chart = D.chart) (hp : E.centrePt ∈ D.rim) (hθ : ∀ j, Continuous (θ j))
    (hout : 0 < ⟪dir (θ 0 0), D.coord E.centrePt - D.centre⟫)
    (hin : ⟪dir (θ 1 0), D.coord E.centrePt - D.centre⟫ < 0) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ E.radius ∧ ∀ y, ∀ ρ ∈ Icc 0 r₀, ∀ j,
      E.coord y = polar E.centre ρ (θ j ρ) →
      (dist (D.coord y) D.centre ≤ D.radius ↔ ρ = 0 ∨ j = 1) ∧
      (D.radius ≤ dist (D.coord y) D.centre ↔ ρ = 0 ∨ j = 0) := by
  set u := D.coord E.centrePt - D.centre with hu
  have hcd : ∀ y, E.coord y = D.coord y := fun y => by rw [Disc.coord, hEc]; rfl
  have hc : ∀ j, Continuous fun ρ : ℝ => ρ + 2 * ⟪dir (θ j ρ), u⟫ := fun j =>
    continuous_id.add (continuous_const.mul
      ((continuous_dir.comp (hθ j)).inner continuous_const))
  obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1
    ((((hc 1).tendsto 0).eventually_lt_const (u := 0)
        (show (0 : ℝ) + 2 * ⟪dir (θ 1 0), u⟫ < 0 by linarith)).and
      (((hc 0).tendsto 0).eventually_const_lt (u := 0)
        (show (0 : ℝ) < 0 + 2 * ⟪dir (θ 0 0), u⟫ by linarith)))
  refine ⟨min E.radius (e / 2), lt_min E.radius_pos (by linarith), min_le_left _ _,
    fun y ρ hρ j heq => ?_⟩
  have hun : ‖u‖ = D.radius := by
    rw [hu, ← dist_eq_norm]
    exact mem_sphere.1 hp.2
  have hsq : dist (D.coord y) D.centre ^ 2 =
      D.radius ^ 2 + ρ * (ρ + 2 * ⟪dir (θ j ρ), u⟫) := by
    have hcen : E.centre = D.centre + u := by
      rw [hu, ← hcd, E.coord_centrePt, add_sub_cancel]
    rw [dist_eq_norm, ← hcd, heq, polar, hcen, add_assoc, add_sub_cancel_left, norm_add_sq_real,
      hun, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
      real_inner_comm]
    ring
  obtain ⟨h1, h0⟩ := hesub (y := ρ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
    linarith [hρ.2, min_le_right E.radius (e / 2)])
  rw [← sq_le_sq₀ dist_nonneg D.radius_pos.le, ← sq_le_sq₀ D.radius_pos.le dist_nonneg, hsq]
  rcases hρ.1.eq_or_lt with rfl | hpos
  · simp
  obtain rfl | rfl := (by omega : j = 0 ∨ j = 1)
  · have : 0 < ρ * (ρ + 2 * ⟪dir (θ 0 ρ), u⟫) := mul_pos hpos h0
    exact ⟨⟨fun h => absurd h (by linarith), by simp [hpos.ne']⟩, by simpa using this.le⟩
  · have : ρ * (ρ + 2 * ⟪dir (θ 1 ρ), u⟫) < 0 := mul_neg_of_pos_of_neg hpos h1
    exact ⟨by simpa using this.le, ⟨fun h => absurd h (by linarith), by simp [hpos.ne']⟩⟩

/-- **The inward ray of a crossing.** Inside the disc a clean crossing is one ray. -/
theorem exists_star_inward {G : Set X} {D E : Disc X} {θ : Fin 2 → ℝ → ℝ}
    (hEc : E.chart = D.chart) (hp : E.centrePt ∈ D.rim) (hs : IsStar G E θ)
    (hout : 0 < ⟪dir (θ 0 0), D.coord E.centrePt - D.centre⟫)
    (hin : ⟪dir (θ 1 0), D.coord E.centrePt - D.centre⟫ < 0) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ E.radius ∧ ∀ r (hr : 0 < r) (hle : r ≤ E.radius), r ≤ r₀ →
      IsStar (G ∩ D.carrier) (E.shrink r hr hle) fun _ : Fin 1 => θ 1 := by
  obtain ⟨r₀, hr₀, hr₀E, hside⟩ := exists_sides hEc hp hs.continuous hout hin
  refine ⟨r₀, hr₀, hr₀E, fun r hr hle hrr => (hs.shrink hr hle).single 1 (fun y hy => hy.1.1)
    fun y hy j ρ hρ heq => ⟨fun h => ?_, fun h => ⟨hy.1, hEc ▸ hy.2.1, ?_⟩⟩⟩
  · exact (hside y ρ ⟨hρ.1, hρ.2.trans hrr⟩ j heq).1.1 (mem_closedBall.1 h.2.2)
  · exact mem_closedBall.2 ((hside y ρ ⟨hρ.1, hρ.2.trans hrr⟩ j heq).1.2 h)

/-- **The outward ray of a crossing.** Off the open disc a clean crossing is one ray. -/
theorem exists_star_outward {G : Set X} {D E : Disc X} {θ : Fin 2 → ℝ → ℝ}
    (hEc : E.chart = D.chart) (hp : E.centrePt ∈ D.rim) (hs : IsStar G E θ)
    (hout : 0 < ⟪dir (θ 0 0), D.coord E.centrePt - D.centre⟫)
    (hin : ⟪dir (θ 1 0), D.coord E.centrePt - D.centre⟫ < 0) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ E.radius ∧ ∀ r (hr : 0 < r) (hle : r ≤ E.radius), r ≤ r₀ →
      IsStar (G \ D.openPart) (E.shrink r hr hle) fun _ : Fin 1 => θ 0 := by
  obtain ⟨r₀, hr₀, hr₀E, hside⟩ := exists_sides hEc hp hs.continuous hout hin
  refine ⟨r₀, hr₀, hr₀E, fun r hr hle hrr => (hs.shrink hr hle).single 0 (fun y hy => hy.1.1)
    fun y hy j ρ hρ heq => ⟨fun h => ?_, fun h => ⟨hy.1, fun ho => ?_⟩⟩⟩
  · exact (hside y ρ ⟨hρ.1, hρ.2.trans hrr⟩ j heq).2.1
      (not_lt.1 fun hlt => h.2 ⟨hEc ▸ hy.2.1, mem_ball.2 hlt⟩)
  · exact ((hside y ρ ⟨hρ.1, hρ.2.trans hrr⟩ j heq).2.2 h).not_gt (mem_ball.1 ho.2)

end

end DefectTQFT.Net
