/-
A convex disc of the plane less a round hole is an annulus.
-/
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A convex disc with a round hole

A compact convex set of the plane less an open disc whose closed disc lies in its interior is the
product of the circle with an interval: along every ray from the centre it is a segment.

## Main results

* `Convex.exists_homeomorph_diff_ball`.
-/

open Set Metric Topology unitInterval

/-- A compact convex subset of the plane less a round hole in its interior is homeomorphic to
the product of a circle and an interval. -/
theorem Convex.exists_homeomorph_diff_ball {K : Set ℂ} (hK : Convex ℝ K) (hc : IsCompact K)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hin : closedBall c r ⊆ interior K) :
    Nonempty (↥(K \ ball c r) ≃ₜ UnitAddCircle × I) := by
  let K₀ : Set ℂ := (fun z => z + c) ⁻¹' K
  have hK₀ : Convex ℝ K₀ := hK.translate_preimage_left c
  have hc₀ : IsCompact K₀ := (Homeomorph.addRight c).isCompact_preimage.2 hc
  have hint : closedBall (0 : ℂ) r ⊆ interior K₀ := fun z hz =>
    preimage_interior_subset_interior_preimage (Homeomorph.addRight c).continuous
      (hin (by simpa [mem_closedBall, dist_eq_norm] using hz))
  have hnhds : K₀ ∈ 𝓝 (0 : ℂ) :=
    mem_interior_iff_mem_nhds.1 (hint (mem_closedBall_self hr.le))
  have hcont : Continuous (gauge K₀) := continuous_gauge hK₀ hnhds
  have hmem : ∀ {z}, gauge K₀ z ≤ 1 ↔ z ∈ K₀ := fun {z} => by
    rw [gauge_le_one_iff_mem_closure hK₀ hnhds, hc₀.isClosed.closure_eq]
  have hpos : ∀ u : Circle, 0 < gauge K₀ (u : ℂ) := fun u =>
    (gauge_pos (absorbent_nhds_zero hnhds)
      ((NormedSpace.isVonNBounded_iff ℝ).2 hc₀.isBounded)).2 (Circle.coe_ne_zero u)
  -- on every ray the hole ends before the boundary of `K₀`
  have hgap : ∀ u : Circle, r < (gauge K₀ (u : ℂ))⁻¹ := fun u => by
    have h : gauge K₀ (r • (u : ℂ)) < 1 := by
      rw [gauge_lt_one_iff_mem_interior hK₀ hnhds]
      exact hint (by rw [mem_closedBall, dist_zero_right, norm_smul, Circle.norm_coe,
        Real.norm_eq_abs, abs_of_pos hr, mul_one])
    rw [gauge_smul_of_nonneg hr.le, smul_eq_mul] at h
    rwa [lt_inv_comm₀ hr (hpos u), inv_eq_one_div, lt_div_iff₀' hr]
  let ρ : Circle × I → ℝ := fun p => (1 - (p.2 : ℝ)) * r + (p.2 : ℝ) * (gauge K₀ (p.1 : ℂ))⁻¹
  have hρ : ∀ p, r ≤ ρ p ∧ ρ p ≤ (gauge K₀ (p.1 : ℂ))⁻¹ := fun p => by
    have := hgap p.1
    constructor <;> nlinarith [p.2.2.1, p.2.2.2, hgap p.1]
  have hρc : Continuous ρ := by
    have h : Continuous fun p : Circle × I => gauge K₀ (p.1 : ℂ) :=
      hcont.comp (continuous_subtype_val.comp continuous_fst)
    fun_prop (disch := exact fun p => (hpos p.1).ne')
  have hnorm : ∀ p : Circle × I, ‖(ρ p : ℂ) * p.1‖ = ρ p := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hr.le.trans (hρ p).1)]
  let Φ : Circle × I → ↥(K \ ball c r) := fun p => ⟨(ρ p : ℂ) * p.1 + c, by
    refine ⟨hmem.1 ?_, ?_⟩
    · rw [← Complex.real_smul, gauge_smul_of_nonneg (hr.le.trans (hρ p).1), smul_eq_mul]
      calc ρ p * gauge K₀ (p.1 : ℂ) ≤ (gauge K₀ (p.1 : ℂ))⁻¹ * gauge K₀ (p.1 : ℂ) :=
            mul_le_mul_of_nonneg_right (hρ p).2 (gauge_nonneg _)
        _ = 1 := inv_mul_cancel₀ (hpos p.1).ne'
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right, hnorm, not_lt]
      exact (hρ p).1⟩
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun p p' h => ?_, fun z => ?_⟩
    · have h' : (ρ p : ℂ) * p.1 = (ρ p' : ℂ) * p'.1 :=
        add_right_cancel (congrArg Subtype.val h)
      have hn : ρ p = ρ p' := by rw [← hnorm p, ← hnorm p', h']
      have hu : p.1 = p'.1 := Subtype.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (hr.trans_le (hρ p).1).ne') (h'.trans (by rw [hn])))
      refine Prod.ext hu (Subtype.ext ?_)
      simp only [ρ, ← hu] at hn
      have := hgap p.1
      nlinarith
    · obtain ⟨z, hzK, hzb⟩ := z
      have hnz : r ≤ ‖z - c‖ := by simpa [mem_ball, dist_eq_norm] using hzb
      have hz0 : z - c ≠ 0 := norm_pos_iff.1 (hr.trans_le hnz)
      let u : Circle := ⟨(‖z - c‖⁻¹ : ℝ) * (z - c), by
        rw [Submonoid.unitSphere, ← SetLike.mem_coe]
        simp [norm_ne_zero_iff.2 hz0]⟩
      have hzu : (z - c) = (‖z - c‖ : ℝ) • (u : ℂ) := by
        simp [u, Complex.real_smul, hz0]
      have hle : ‖z - c‖ ≤ (gauge K₀ (u : ℂ))⁻¹ := by
        have h : gauge K₀ (z - c) ≤ 1 := hmem.2 (by simpa [K₀] using hzK)
        rw [hzu, gauge_smul_of_nonneg (norm_nonneg _), smul_eq_mul] at h
        rwa [inv_eq_one_div, le_div_iff₀ (hpos u)]
      have hd : 0 < (gauge K₀ (u : ℂ))⁻¹ - r := sub_pos.2 (hgap u)
      let s : I := ⟨(‖z - c‖ - r) / ((gauge K₀ (u : ℂ))⁻¹ - r),
        div_nonneg (sub_nonneg.2 hnz) hd.le, (div_le_one hd).2 (by linarith)⟩
      have hρs : ρ (u, s) = ‖z - c‖ := by
        simp only [ρ, s]
        linear_combination div_mul_cancel₀ (‖z - c‖ - r) hd.ne'
      refine ⟨(u, s), Subtype.ext ?_⟩
      show (ρ (u, s) : ℂ) * u + c = z
      rw [hρs, ← Complex.real_smul, ← hzu, sub_add_cancel]
  have hΦc : Continuous Φ := by fun_prop
  exact ⟨((hΦc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦ)).symm.trans
    ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr (Homeomorph.refl I)))⟩
