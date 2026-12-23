/-
Small multiples of a compactly supported vector field as ends of isotopies.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy

/-!
# Small displacements

For a smooth map `g` with compact support the map `p ↦ p + s • g p` is the end of an isotopy
supported in the support of `g` when `|s|` is small.

## Main result

* `CompactFamily.exists_isIsotopy_add_smul`.
-/

open Set Filter
open scoped Topology ContDiff

namespace CompactFamily

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Small displacements are ends of isotopies.** -/
theorem exists_isIsotopy_add_smul {g : F → F} (hg : ContDiff ℝ ∞ g) {C : Set F} (hC : IsCompact C)
    (h0 : ∀ p, p ∉ C → g p = 0) :
    ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → ∃ φ : ℝ → F → F, IsIsotopy C φ ∧ ∀ p, φ 1 p = p + s • g p := by
  have hd : ∀ (s : ℝ) (p : F), fderiv ℝ (fun p => p + s • g p) p =
      ContinuousLinearMap.id ℝ F + s • fderiv ℝ g p := fun s p =>
    ((hasFDerivAt_id p).add ((hg.differentiable (by simp) p).hasFDerivAt.const_smul s)).fderiv
  have hcont : Continuous fun q : ℝ × F =>
      (ContinuousLinearMap.id ℝ F + q.1 • fderiv ℝ g q.2).det := by
    refine ContinuousLinearMap.continuous_det.comp (continuous_const.add
      (continuous_fst.smul ((hg.continuous_fderiv (by simp)).comp continuous_snd)))
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ C,
      0 < (ContinuousLinearMap.id ℝ F + s • fderiv ℝ g p).det := by
    refine hC.eventually_forall_of_forall_eventually fun p _ => ?_
    exact (isOpen_lt continuous_const hcont).mem_nhds (x := ((0 : ℝ), p))
      (by simp [ContinuousLinearMap.det])
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨ε / 2, half_pos hε, fun s hs => ?_⟩
  set Φ : ℝ → F → F := fun t p => p + (t * s) • g p
  have hsm : ContDiff ℝ ∞ fun q : ℝ × F => Φ q.1 q.2 :=
    contDiff_snd.add ((contDiff_fst.mul contDiff_const).smul (hg.comp contDiff_snd))
  have hfix : ∀ t p, p ∉ C → Φ t p = p := fun t p hp => by simp [Φ, h0 p hp]
  have hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, 0 < (fderiv ℝ (Φ t) p).det := by
    intro t ht p
    change 0 < (fderiv ℝ (fun p => p + (t * s) • g p) p).det
    rw [hd]
    by_cases hp : p ∈ C
    · refine hball ?_ p hp
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1]
      nlinarith [abs_nonneg s, ht.2]
    · have h : g =ᶠ[𝓝 p] fun _ => (0 : F) := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hp] with x hx using h0 x hx
      simp [h.fderiv_eq, ContinuousLinearMap.det]
  obtain ⟨hI, h1⟩ := exists_isIsotopy hsm (fun p => by simp [Φ]) hC hfix fun t ht =>
    ⟨bijective hsm hC hfix (fun p => by simp [Φ]) (fun t ht p => (hdet t ht p).ne') ht, hdet t ht⟩
  exact ⟨_, hI, fun p => (h1 p).trans (by simp [Φ])⟩

end CompactFamily
