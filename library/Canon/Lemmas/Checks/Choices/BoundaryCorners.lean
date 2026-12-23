/-
The corners of a region at the boundary of a surface in arbitrary charts.
-/
import Canon.FloerAnalysis.Domain
import Mathlib.Analysis.Convex.Topology

/-!
# The corners at the boundary do not depend on the boundary crossing charts

Where a curve ends on the boundary of a surface, the two corners are read at the middles of the
quarters of one boundary crossing chart.  The quarters of two such charts meet in pairs, and a
quarter lies in one region, so any other charts give every region as many corners.
-/

open Set FloerAnalysis Topology

namespace Checks

/-- The two quarters of a half disc of radius `r`, above and below the axis. -/
private def quarter (r : ℝ) (j : Fin 2) : Set (EuclideanHalfSpace 2) :=
  {v | ‖v.val‖ < r ∧ 0 < (-1) ^ j.val * v.val 1}

/-- A quarter of a half disc is connected. -/
private theorem isPreconnected_quarter (r : ℝ) (j : Fin 2) : IsPreconnected (quarter r j) := by
  have h : Convex ℝ ((fun v : EuclideanHalfSpace 2 => v.val) '' quarter r j) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ s t hs ht hst
    refine ⟨⟨s • v.val + t • w.val, add_nonneg (mul_nonneg hs v.2) (mul_nonneg ht w.2)⟩,
      ⟨?_, ?_⟩, rfl⟩
    · have := convex_ball (0 : EuclideanSpace ℝ (Fin 2)) r (mem_ball_zero_iff.2 hv.1)
        (mem_ball_zero_iff.2 hw.1) hs ht hst
      exact mem_ball_zero_iff.1 this
    · have := convex_Ioi (0 : ℝ) hv.2 hw.2 hs ht hst
      simp only [smul_eq_mul, mem_Ioi, PiLp.add_apply, PiLp.smul_apply] at this ⊢
      linarith
  exact IsInducing.subtypeVal.isPreconnected_image.1 h.isPreconnected

variable {S : Type*} [TopologicalSpace S] {A : Set S} {p : S}
  {c c' : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}

/-- The quarters of two boundary crossing charts at one point meet in pairs. -/
private theorem exists_perm_quarter (h : IsBoundaryCrossingChart A p c)
    (h' : IsBoundaryCrossingChart A p c') : ∃ σ : Equiv.Perm (Fin 2), ∀ j,
      (c.symm '' quarter 1 j ∩ c'.symm '' quarter 1 (σ j)).Nonempty := by
  set e := c.symm.trans c'
  have h0 : ‖(0 : EuclideanHalfSpace 2).val‖ < 1 := norm_zero.trans_lt one_pos
  have hs : (0 : EuclideanHalfSpace 2) ∈ e.source :=
    ⟨h.1.ge h0, show c.symm 0 ∈ c'.source from
      h.2.1.trans h'.2.1.symm ▸ c'.map_target (h'.1.ge h0)⟩
  have he : e 0 = 0 := (congrArg c' (h.2.1.trans h'.2.1.symm)).trans (c'.right_inv (h'.1.ge h0))
  have haxis (v) (hv : v ∈ e.source) : (e v).val 1 = 0 ↔ v.val 1 = 0 :=
    (h'.2.2 (e v) (h'.1.le (c'.map_source hv.2))).symm.trans
      ((iff_of_eq (congrArg (· ∈ A) (c'.left_inv hv.2))).trans (h.2.2 v (h.1.le hv.1)))
  have hnhds (U : Set (EuclideanHalfSpace 2)) (hU : U ∈ 𝓝 0) :
      ∃ r > 0, ∀ v : EuclideanHalfSpace 2, ‖v.val‖ < r → v ∈ U := by
    obtain ⟨t, ht, htU⟩ := (mem_nhds_induced _ _ _).1 hU
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
    exact ⟨r, hr, fun v hv => htU (hrt (mem_ball_zero_iff.2 hv))⟩
  have hpt (r : ℝ) (hr : 0 < r) (j : Fin 2) : (quarter r j).Nonempty := by
    refine ⟨⟨!₂[0, (-1) ^ j.val * (r / 2)], le_rfl⟩, ?_, ?_⟩
    · simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (half_pos hr)]
    · fin_cases j <;> simp [hr]
  obtain ⟨r, hr, hrs⟩ := hnhds _ (e.open_source.mem_nhds hs)
  -- the transition map takes each small quarter to one side of the axis
  have hside (j : Fin 2) : ∃ k : Fin 2, ∀ v ∈ quarter r j, 0 < (-1) ^ k.val * (e v).val 1 := by
    have hc : ContinuousOn (fun v => (e v).val 1) (quarter r j) :=
      (by fun_prop : Continuous fun v : EuclideanHalfSpace 2 => v.val 1).comp_continuousOn
        (e.continuousOn.mono fun v hv => hrs v hv.1)
    have hne : (0 : ℝ) ∉ (fun v => (e v).val 1) '' quarter r j := by
      rintro ⟨v, hv, hv0⟩
      have := hv.2
      rw [(haxis v (hrs v hv.1)).1 hv0, mul_zero] at this
      exact lt_irrefl _ this
    by_cases hp : ∃ v ∈ quarter r j, 0 < (e v).val 1
    · obtain ⟨v, hv, hp⟩ := hp
      refine ⟨0, fun u hu => ?_⟩
      rw [Fin.val_zero, pow_zero, one_mul]
      by_contra hu0
      exact hne ((isPreconnected_quarter r j).intermediate_value hu hv hc ⟨not_lt.1 hu0, hp.le⟩)
    · refine ⟨1, fun u hu => ?_⟩
      rw [Fin.val_one, pow_one, neg_one_mul, neg_pos]
      exact (not_lt.1 fun h => hp ⟨u, hu, h⟩).lt_of_ne fun h => hne ⟨u, hu, h⟩
  choose σ hσ using hside
  have hinj : Function.Injective σ := by
    -- otherwise the transition map would not reach the other side
    refine fun i j hij => by_contra fun hne => ?_
    have hall (l : Fin 2) : σ l = σ i := by
      obtain rfl | rfl : l = i ∨ l = j := by omega
      exacts [rfl, hij.symm]
    have hle (v : EuclideanHalfSpace 2) (hv : ‖v.val‖ < r) :
        0 ≤ (-1) ^ (σ i).val * (e v).val 1 := by
      rcases lt_trichotomy (v.val 1) 0 with h1 | h1 | h1
      · exact hall 1 ▸ (hσ 1 v ⟨hv, by simpa⟩).le
      · rw [(haxis v (hrs v hv)).2 h1, mul_zero]
      · exact hall 0 ▸ (hσ 0 v ⟨hv, by simpa⟩).le
    obtain ⟨r', hr', hrs'⟩ := hnhds (e.target ∩ e.symm ⁻¹' {v | ‖v.val‖ < r})
      ((e.symm.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
        ⟨he ▸ e.map_source hs, by
          rw [mem_preimage, ← he, e.left_inv hs]
          exact norm_zero.trans_lt hr⟩)
    obtain ⟨w, hw, hw1⟩ := hpt r' hr' (σ i + 1)
    have h1 := hle _ (hrs' w hw).2
    rw [e.right_inv (hrs' w hw).1] at h1
    generalize σ i = k at h1 hw1
    fin_cases k <;> simp at h1 hw1 <;> linarith
  refine ⟨.ofBijective σ (Finite.injective_iff_bijective.1 hinj), fun j => ?_⟩
  obtain ⟨v, hv⟩ := hpt r hr j
  have hve := hrs _ hv.1
  exact ⟨_, ⟨_, ⟨h.1.le hve.1, hv.2⟩, rfl⟩,
    ⟨_, ⟨h'.1.le (c'.map_source hve.2), hσ j _ hv⟩, c'.left_inv hve.2⟩⟩

variable {d : ℕ} {a b : Fin d → Set S} {R : Set S}

/-- A region contains a quarter at the boundary as soon as it meets it. -/
private theorem mem_of_mem_quarter (hR : R ∈ regions a b)
    (h : IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p c) {j : Fin 2} {x y : S}
    (hx : x ∈ c.symm '' quarter 1 j) (hy : y ∈ c.symm '' quarter 1 j) (hxR : x ∈ R) : y ∈ R := by
  obtain ⟨z, -, rfl⟩ := hR
  rw [connectedComponentIn_eq hxR]
  refine ((isPreconnected_quarter 1 j).image _ (c.continuousOn_symm.mono fun v hv =>
    h.1.ge hv.1)).subset_connectedComponentIn hx ?_ hy
  rintro _ ⟨v, hv, rfl⟩ hA
  have := hv.2
  rw [(h.2.2 v hv.1).1 hA, mul_zero] at this
  exact lt_irrefl _ this

/-- **The corners of a region at the boundary of the surface may be counted in any boundary crossing
charts.** -/
theorem cornerCount_eq_of_boundaryCharts (hR : R ∈ regions a b)
    (c : {p // IsBoundaryCrossing a b p} → OpenPartialHomeomorph S (EuclideanHalfSpace 2))
    (hc : ∀ p, IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p.1 (c p)) :
    cornerCount a b R =
      ncard {e : {p // IsCrossing a b p} × ZMod 4 |
        quadrantPoint (crossingChart e.1.2) e.2 ∈ R} +
      ncard {e : {p // IsBoundaryCrossing a b p} × Fin 2 |
        boundaryQuadrantPoint (c e.1) e.2 ∈ R} := by
  have hm (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (j : Fin 2) :
      boundaryQuadrantPoint c j ∈ c.symm '' quarter 1 j := by
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
      norm_num [div_pow, ← pow_mul]
    · fin_cases j <;> norm_num
  have h0 (p : {p // IsBoundaryCrossing a b p}) : IsBoundaryCrossingChart
      (curveUnion a ∪ curveUnion b) p.1 (boundaryCrossingChart p.2) := Classical.choose_spec p.2
  choose σ hσ using fun p => exists_perm_quarter (h0 p) (hc p)
  refine congrArg (_ + ·) ?_
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ((Equiv.prodShear (.refl _) σ).subtypeEquiv fun e => ?_)
  obtain ⟨x, hx, hx'⟩ := hσ e.1 e.2
  exact ⟨fun h => mem_of_mem_quarter hR (hc _) hx' (hm _ _)
      (mem_of_mem_quarter hR (h0 _) (hm _ _) hx h),
    fun h => mem_of_mem_quarter hR (h0 _) hx (hm _ _)
      (mem_of_mem_quarter hR (hc _) (hm _ _) hx' h)⟩

end Checks
