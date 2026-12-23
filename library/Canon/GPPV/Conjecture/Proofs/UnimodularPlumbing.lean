import Canon.GPPV.Conjecture.Proofs.PlumbingFormula

/-!
# The q-series of a plumbed homology sphere

If the linking matrix of a negative definite plumbing tree is invertible over the integers, then
all its labels are in one class, and the sum in Murakami's theorem has one term.  So the series
`Ẑ_b` has radial limits itself, and they are multiples of the invariants of the plumbed manifold.

## Main results

* `Plumbing.Graph.zhatFunction_eq_exp_mul_tsum`: the series as a power of `q` times a power series.
* `Plumbing.Graph.tendsto_zhatFunction_of_isUnit_det`: the radial limits.
* `Plumbing.Graph.exists_series_of_isPlumbingPresentation`: the series of a homology sphere.
-/

open Filter Matrix Metric
open scoped Manifold ContDiff Topology

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s} {b : Fin s → ℤ}

/-- If the exponents of `Ẑ_b` are in `Δ + ℕ`, then it is `q ^ Δ` times a power series. -/
theorem zhatFunction_eq_exp_mul_tsum {Δ : ℚ} {a : ℕ → ℤ} {c : ℕ}
    (ha : ∀ n : ℕ, Γ.zhatCoeff b (Δ + n) = (a n : ℚ) / 2 ^ c)
    (hΔ : ∀ e : ℚ, Γ.zhatCoeff b e ≠ 0 → ∃ n : ℕ, e = Δ + n) (τ : ℂ) :
    Γ.zhatFunction b τ = Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ) * τ) / 2 ^ c *
      ∑' n, (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n := by
  have hinj : Function.Injective fun n : ℕ => Δ + n := fun m n h => by simpa using h
  rw [zhatFunction, ← hinj.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun n => ?_
    rw [ha, ← Complex.exp_nat_mul]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (Δ + n) * τ =
      2 * Real.pi * Complex.I * Δ * τ + n * (2 * Real.pi * Complex.I * τ) by ring, Complex.exp_add]
    ring
  · intro e he
    obtain ⟨n, hn⟩ := hΔ e fun h => he (by simp [h])
    exact ⟨n, hn.symm⟩

/-- **Radial limits for a unimodular linking matrix.**  All labels are in one class, and Murakami's
sum has one term. -/
theorem tendsto_zhatFunction_of_isUnit_det (htree : Γ.graph.IsTree) (hneg : Γ.IsNegativeDefinite)
    (hdet : IsUnit Γ.linkingMatrix.det) (hb : Γ.IsSpinCLabel b) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun t : ℝ => Γ.zhatFunction b (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0)
      (𝓝 (4 * Complex.I * Real.sin (Real.pi / k) * Γ.wrtValue k)) := by
  have hsurj : ∀ x : Fin s → ℤ, ∃ n, x = Γ.linkingMatrix *ᵥ n := fun x =>
    ⟨Γ.linkingMatrix⁻¹ *ᵥ x, by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
  have hb' : Γ.IsSpinCLabel (-b) := fun v => by
    have := hb v
    simp only [Int.ModEq, Pi.neg_apply] at this ⊢
    omega
  have hsame : ∀ x, Γ.IsSpinCLabel x → Γ.SameSpinCLabel (-b) x := fun x hx => by
    choose y hy using fun v => Int.modEq_iff_dvd.1 ((hb' v).trans (hx v).symm)
    obtain ⟨n, hn⟩ := hsurj y
    exact ⟨n, by rw [← hn]; exact funext fun v => by simpa using hy v⟩
  obtain ⟨S, hS, hval⟩ := (exists_tendsto_sum_zhatFunction Γ htree hneg).2.2 {0} {-b}
    (fun x => ⟨0, ⟨Finset.mem_singleton_self _, by simpa using hsurj x⟩,
      fun y hy => Finset.mem_singleton.1 hy.1⟩)
    (fun y hy => by rwa [Finset.mem_singleton.1 hy])
    (fun x hx => ⟨-b, ⟨Finset.mem_singleton_self _, hsame x hx⟩,
      fun y hy => Finset.mem_singleton.1 hy.1⟩) k hk
  have hne : (Real.sin (Real.pi / k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by
      exact_mod_cast hk))).ne'
  have habs : |(Γ.linkingMatrix.det : ℝ)| = 1 := by
    exact_mod_cast Int.isUnit_iff_abs_eq.1 hdet
  have hS' : 4 * Complex.I * Real.sin (Real.pi / k) * Γ.wrtValue k = S := by
    rw [hval, habs, Real.sqrt_one, Complex.ofReal_one, exp_sub_exp_neg_pi_div]
    field_simp
    ring
  rw [hS']
  simpa using hS

/-- **The series of a plumbed homology sphere.**  If a closed 3-manifold whose first homology is
trivial is the plumbed manifold of a negative definite tree with `s` vertices, then the series `Ẑ_b`
of the tree is `2 ^ (-s) q ^ Δ` times an integral power series that converges for `|q| < 1`, and its
radial limits are `4 i sin (π / k) τ_k`. -/
theorem exists_series_of_isPlumbingPresentation {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.firstHomologyOrder M = 1)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : Γ.IsPlumbingPresentation T o φ)
    (hneg : Γ.IsNegativeDefinite) (hb : Γ.IsSpinCLabel b) :
    ∃ (Δ : ℚ) (a : ℕ → ℤ),
      (fun e => ∑ᶠ n : ℕ, if e = Δ + n then (a n : ℚ) / 2 ^ s else 0) = Γ.zhatCoeff b ∧
      (∀ q : ℂ, ‖q‖ < 1 → Summable fun n => (a n : ℂ) * q ^ n) ∧
      ∀ (k : ℕ) (u : ℂˣ) (τ : ℂ), 2 ≤ k →
        (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k)) → WRT.IsValue k u M o τ →
        Tendsto (fun t : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ) * (1 / (k : ℂ) + t * Complex.I)) / 2 ^ s *
            ∑' n, (a n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (1 / (k : ℂ) + t * Complex.I)) ^ n)
          (𝓝[>] 0) (𝓝 (4 * Complex.I * Real.sin (Real.pi / k) * τ)) := by
  have hdet : IsUnit Γ.linkingMatrix.det := by
    have hs := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2 ⟨φ, h.2.2⟩
    have h1 := hs.firstHomologyOrder_eq_natAbs_det
    rw [hM, FurtherNotions.PlumbingWRT.surgeryRelationMatrix_eq h] at h1
    exact Int.isUnit_iff_natAbs_eq.2 h1.symm
  obtain ⟨Δ, a, ha, hΔ, hsum⟩ := exists_zhat_powerSeries hneg b
  refine ⟨Δ, a, funext fun e => ?_, hsum, fun k u τ hk hu hτ => ?_⟩
  · by_cases he : ∃ n : ℕ, e = Δ + n
    · obtain ⟨n, rfl⟩ := he
      rw [finsum_eq_single _ n fun m hm => if_neg fun h => hm (by simpa using h.symm),
        if_pos rfl, ha]
    · rw [finsum_eq_zero_of_forall_eq_zero fun n => if_neg fun h => he ⟨n, h⟩]
      exact by_contra fun h => he (hΔ e (Ne.symm h))
  · obtain rfl : u = WRT.wittenRoot k := Units.ext hu
    rw [(FurtherNotions.PlumbingWRT.isValue_wittenRoot_iff h hk).1 hτ]
    simpa only [zhatFunction_eq_exp_mul_tsum ha hΔ] using
      tendsto_zhatFunction_of_isUnit_det h.1.1.1 hneg hdet hb hk

end Plumbing.Graph
