/-
The chart of the square of a vertex with its half edges in windows.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Collar
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.DiscSquare

/-!
# The chart of a vertex

The collars at the ends of the strips at a vertex reach a smooth disc in the disc of the vertex;
with further germs on its circle for the free windows they are the windows of a chart of the
square, a given one of the three indices in the slot `0`.

## Main results

* `Standardisation.Extraction.exists_vertex_chart`: the chart.
-/

noncomputable section

open Set Filter Function Complex Metric
open scoped Real Topology ContDiff Manifold

namespace Standardisation.Extraction

/-- The multiplication by a non-zero number keeps the orientation of the plane. -/
theorem det_smulRight_pos {a : ℂ} (ha : a ≠ 0) :
    0 < ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det := by
  rw [Canon.det_clm_complex]
  have : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  simp [Complex.normSq_apply] at this ⊢
  linarith

/-- **The chart of a vertex.**  Collars with an open cell of `K` on their left have the germs at
windows of a chart that takes the square into `K`. -/
theorem exists_vertex_chart {K : Set ℂ} {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφi : Injective φ)
    (hφd : ∀ z, 0 < (fderiv ℝ φ z).det) (hφK : range φ ⊆ K) {ι : Type*} [Finite ι]
    (idx : ι ↪ Fin 3) (root : Fin 3) {H : ι → ℂ → ℂ} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hH : ∀ i, ContDiffOn ℝ ∞ (H i) (box δ ρ)) (hHi : ∀ i, InjOn (H i) (box δ ρ))
    (hHd : ∀ i, ∀ z ∈ box δ ρ, 0 < (fderiv ℝ (H i) z).det)
    (hdisj : ∀ i j, i ≠ j → Disjoint (H i '' box δ ρ) (H j '' box δ ρ))
    (hside : ∀ i, ∀ z ∈ box δ ρ, H i z ∈ range φ ↔ z.re < 0)
    (hK : ∀ i, ∀ z ∈ box δ ρ, H i z ∈ K ↔ z.re ≤ 0) :
    ∃ ε₀ > 0, ∃ π₀ : Equiv.Perm (Fin 3), π₀ root = 0 ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∃ D : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ D z).det) ∧ D '' stdSquare ⊆ K ∧
        ∀ i, ∀ y ∈ Icc (-2 : ℝ) 2, (fun z => D (arm (π₀ (idx i)) false z)) =ᶠ[𝓝 (⟨0, y⟩ : ℂ)]
          fun z => H i ⟨z.re, ε * z.im⟩ := by
  classical
  obtain ⟨P, η, hη, hηρ, hPd, hPK, hPc⟩ := exists_disc_through_collars hφ hφi hφd rfl hφK hδ hρ
    hH hHi (fun i z hz => (hHd i z hz).ne') hdisj hside
    fun i z hz h => (hK i z hz).2 h.le
  -- places for the free windows, off the middles of the collars
  have hinf : (sphere (0 : ℂ) 1 \ range fun i => P.symm (H i 0)).Infinite := by
    refine (Set.infinite_of_injOn_mapsTo (s := Ico (0 : ℝ) 1)
      (f := fun t => circleMap 0 1 (2 * π * t)) ?_ (fun t _ => by simp)
      (Ico_infinite zero_lt_one)).sdiff (finite_range _)
    intro s hs t ht h
    obtain ⟨m, hm⟩ := Canon.PlaneCurves.isLoop_circle.inj s t h
    have h1 : (m : ℝ) < 1 := by linarith [hs.1, ht.2]
    have h2 : (-1 : ℝ) < m := by linarith [hs.2, ht.1]
    norm_cast at h1 h2
    obtain rfl : m = 0 := by omega
    simpa using hm.symm
  set p : Fin 3 → ℂ := fun k => hinf.natEmbedding _ (k : ℕ)
  have hp : ∀ k, ‖p k‖ = 1 ∧ ∀ i, p k ≠ P.symm (H i 0) := fun k =>
    ⟨mem_sphere_zero_iff_norm.1 (hinf.natEmbedding _ (k : ℕ)).2.1,
      fun i he => (hinf.natEmbedding _ (k : ℕ)).2.2 ⟨i, he.symm⟩⟩
  have hpi : Injective p := fun k l he =>
    Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext he))
  set H' : Fin 3 → ℂ → ℂ :=
    extend idx H fun k z => P (p k * Complex.exp z)
  set O : Fin 3 → Set ℂ := extend idx (fun _ => box δ ρ) fun _ => univ
  have hreal : ∀ i, H' (idx i) = H i ∧ O (idx i) = box δ ρ := fun i =>
    ⟨idx.injective.extend_apply _ _ i, idx.injective.extend_apply _ _ i⟩
  have hdummy : ∀ k, k ∉ range idx → H' k = (fun z => P (p k * Complex.exp z)) ∧ O k = univ :=
    fun k hk => ⟨extend_apply' _ _ _ hk, extend_apply' _ _ _ hk⟩
  have hcases : ∀ {motive : Fin 3 → Prop}, (∀ i, motive (idx i)) →
      (∀ k, k ∉ range idx → motive k) → ∀ k, motive k := fun h1 h2 k => by
    by_cases hk : k ∈ range idx
    · obtain ⟨i, rfl⟩ := hk
      exact h1 i
    · exact h2 k hk
  have hseg0 : ∀ y : ℝ, |y| ≤ η / 2 → (⟨0, y⟩ : ℂ) ∈ box δ ρ := fun y hy => by
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    exact ⟨⟨by show -δ < (0 : ℝ); linarith, hδ⟩,
      ⟨by show -ρ < y; linarith, by show y < ρ; linarith⟩⟩
  have hexp : ∀ k z, HasFDerivAt (fun z => p k * Complex.exp z)
      ((ContinuousLinearMap.toSpanSingleton ℂ (p k * Complex.exp z)).restrictScalars ℝ) z :=
    fun k z => ((Complex.hasDerivAt_exp z).const_mul (p k)).hasFDerivAt.restrictScalars ℝ
  have hnorm : ∀ k z, ‖p k * Complex.exp z‖ = Real.exp z.re := fun k z => by
    rw [norm_mul, (hp k).1, one_mul, Complex.norm_exp]
  obtain ⟨ε₀, hε₀, π₀, hroot, hD⟩ := exists_chart_of_germs P hPd (H := H') (O := O)
    (η := η / 2)
    (hcases (fun i => by rw [(hreal i).2]; exact isOpen_box δ ρ)
      fun k hk => by rw [(hdummy k hk).2]; exact isOpen_univ)
    (hcases (fun i => by rw [(hreal i).1, (hreal i).2]; exact hH i)
      fun k hk => by
        rw [(hdummy k hk).1, (hdummy k hk).2]
        exact (P.contDiff.comp (contDiff_const.mul Complex.contDiff_exp)).contDiffOn)
    (hcases (fun i => by rw [(hreal i).1, (hreal i).2]; exact hHd i)
      fun k hk z _ => by
        rw [(hdummy k hk).1, show (fun z => P (p k * Complex.exp z)) =
            P ∘ fun z => p k * Complex.exp z from rfl,
          ((P.contDiff.differentiable (by simp) _).hasFDerivAt.comp z (hexp k z)).fderiv,
          Canon.det_clm_comp]
        exact mul_pos (hPd _) (det_smulRight_pos (mul_ne_zero
          (norm_ne_zero_iff.1 (by rw [(hp k).1]; exact one_ne_zero)) (Complex.exp_ne_zero z))))
    (half_pos hη)
    (hcases (fun i y hy => by rw [(hreal i).2]; exact hseg0 y hy)
      fun k hk y _ => by rw [(hdummy k hk).2]; trivial)
    (hcases (fun i y hy => by rw [(hreal i).1]; exact hPc i y (hy.trans (by linarith)))
      fun k hk y _ => by
        rw [(hdummy k hk).1]
        exact mem_image_of_mem P (mem_sphere_zero_iff_norm.2 (by rw [hnorm, Real.exp_zero])))
    (hcases (fun i z hz hre hm => by
        rw [(hreal i).2] at hz
        rw [(hreal i).1] at hm
        exact (not_le.2 hre) ((hK i z hz).1 (hPK hm)))
      fun k hk z _ hre hm => by
        rw [(hdummy k hk).1] at hm
        obtain ⟨w, hw, he⟩ := hm
        rw [P.injective he, mem_closedBall_zero_iff, hnorm] at hw
        linarith [Real.one_lt_exp_iff.2 hre])
    (by
      have hv : ∀ k, k ∉ range idx → H' k ⟨0, 0⟩ = P (p k) := fun k hk => by
        simp [(hdummy k hk).1, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
      have hm : (⟨0, 0⟩ : ℂ) ∈ box δ ρ := hseg0 0 (by simp; linarith)
      have hi : ∀ (i : ι) k, idx i ≠ k → H' (idx i) ⟨0, 0⟩ ≠ H' k ⟨0, 0⟩ := fun i => by
        refine hcases (fun j hij => ?_) fun l hl _ => ?_
        · rw [(hreal i).1, (hreal j).1]
          exact fun he => disjoint_left.1 (hdisj i j fun e => hij (by rw [e]))
            ⟨_, hm, he⟩ ⟨_, hm, rfl⟩
        · rw [(hreal i).1, hv l hl]
          exact fun he => (hp l).2 i (by simp [show H i 0 = P (p l) from he])
      refine hcases hi fun k hk => hcases (fun j hkj => (hi j k hkj.symm).symm) fun l hl hkl => ?_
      rw [hv k hk, hv l hl]
      exact fun he => hkl (hpi (P.injective he)))
    root
  refine ⟨ε₀, hε₀, π₀, hroot, fun ε hε => ?_⟩
  obtain ⟨D, hDd, hDsq, hDev⟩ := hD ε hε
  exact ⟨D, hDd, hDsq.trans hPK, fun i y hy => (hreal i).1 ▸ hDev (idx i) y hy⟩

end Standardisation.Extraction
