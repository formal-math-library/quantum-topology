/-
Moving the smoothings of polygons by isotopies that rest on a marked set.
-/
import Canon.Lemmas.IsotopyExtension.ClosedCurves
import Canon.Lemmas.Knot.Mollify

/-!
# Isotopies of mollified paths that rest on a set

If the straight-line homotopy between two families of closed paths stays injective and misses a
closed set `B`, the mollifications by small bumps are carried into each other by an ambient
isotopy that fixes every point of the frontier of `B`, so all of a thin `B`.

## Main results

* `FieldTheoryResults.Orbifold.exists_isotopyRel_mollify`: the isotopy.
-/

open Set Function
open IsotopyExtension Knot
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- **The isotopy.**  If the straight-line homotopy from `q₀` to `q₁` is injective and misses the
closed set `B`, the small mollifications of `q₀` and `q₁` differ by an ambient isotopy fixing
the frontier of `B`. -/
theorem exists_isotopyRel_mollify [FiniteDimensional ℝ F] {B : Set F} (hB : IsClosed B)
    {q₀ q₁ : Fin n → ℝ → F}
    (hc₀ : ∀ i, Continuous (q₀ i)) (hc₁ : ∀ i, Continuous (q₁ i))
    (hp₀ : ∀ i, Periodic (q₀ i) (2 * Real.pi)) (hp₁ : ∀ i, Periodic (q₁ i) (2 * Real.pi))
    {δ' : ℝ} (hδ' : 0 < δ')
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • q₀ i s + a • q₁ i s = (1 - a) • q₀ j t + a • q₁ j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hloc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, LocDir (fun t => (1 - a) • q₀ i t + a • q₁ i t) δ')
    (hoff : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t, (1 - a) • q₀ i t + a • q₁ i t ∉ B) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < η → ∃ ψ : ℝ → F → F,
      IsAmbientIsotopyRel B ψ ∧
        ∀ i t, ψ 1 (mollify φ (q₀ i) t) = mollify φ (q₁ i) t := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  -- the family of paths, its separation and its distance from `B`
  let p : ℝ → Fin n → ℝ → F := fun a i t => (1 - a) • q₀ i t + a • q₁ i t
  have hpc : ∀ i, Continuous fun x : ℝ × ℝ => p x.1 i x.2 := fun i =>
    ((continuous_const.sub continuous_fst).smul ((hc₀ i).comp continuous_snd)).add
      (continuous_fst.smul ((hc₁ i).comp continuous_snd))
  have hpp : ∀ a i, Periodic (p a i) (2 * Real.pi) := fun a i t => by
    simp only [p, hp₀ i t, hp₁ i t]
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Icc (0 : ℝ) 1) (fun a => p a.1)
    (fun i => (hpc i).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun a => hpp a.1) (fun a => hinj a.1 a.2) (half_pos hδ')
  have hK : IsCompact (⋃ i, (fun x : ℝ × ℝ => p x.1 i x.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hpc i)
  obtain ⟨d, hd, hdB⟩ := hK.exists_cthickening_subset_open hB.isOpen_compl (iUnion_subset fun i => by
    rintro _ ⟨⟨a, t⟩, ⟨ha, -⟩, rfl⟩
    exact hoff a ha i t)
  have hε : 0 < min (c / 3) d := lt_min (by linarith) hd
  obtain ⟨η₀, hη₀, H₀⟩ := exists_forall_norm_mollify_sub_le hc₀ hp₀ hε
  obtain ⟨η₁, hη₁, H₁⟩ := exists_forall_norm_mollify_sub_le hc₁ hp₁ hε
  refine ⟨min (min η₀ η₁) (δ' / 4), lt_min (lt_min hη₀ hη₁) (by linarith), fun φ hφ => ?_⟩
  simp only [lt_min_iff] at hφ
  obtain ⟨⟨hφ₀, hφ₁⟩, hφδ⟩ := hφ
  -- the smoothed family
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let g : Fin n → ℝ → ℝ → F := fun i u t =>
    (1 - τ u) • mollify φ (q₀ i) t + τ u • mollify φ (q₁ i) t
  have hm₀ := fun i => contDiff_mollify φ (hc₀ i)
  have hm₁ := fun i => contDiff_mollify φ (hc₁ i)
  have hτs : ContDiff ℝ ∞ fun x : ℝ × ℝ => τ x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hg : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => g i x.1 x.2 := fun i =>
    ((contDiff_const.sub hτs).smul ((hm₀ i).comp contDiff_snd)).add
      (hτs.smul ((hm₁ i).comp contDiff_snd))
  have hgd : ∀ i u, Differentiable ℝ (g i u) := fun i u =>
    ((hg i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hgp : ∀ i u, Periodic (g i u) (2 * Real.pi) := fun i u t => by
    simp only [g, periodic_mollify φ (hp₀ i) t, periodic_mollify φ (hp₁ i) t]
  have hnear : ∀ u, IsNear (p (τ u)) (δ' / 4) (min (c / 3) d) (fun i => g i u) := fun u =>
    isNear_mollify_segment φ hc₀ hc₁ hφδ (H₀ φ hφ₀.le) (H₁ φ hφ₁.le) (hτ u)
  have hginj : ∀ u i j s t, g i u s = g j u t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun u => IsNear.injective (δ := δ' / 2) (by linarith) (hfar ⟨τ u, hτ u⟩) (hloc _ (hτ u))
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (fun i => hgd i u) (fun i => hgp i u)
      (hnear u)
  -- the smoothed family misses `B`
  have hgB : ∀ u i t, g i u t ∉ B := fun u i t => by
    obtain ⟨y, hy, hyt⟩ := (hpp (τ u) i).exists_mem_Ico₀ Real.two_pi_pos t
    refine hdB (Metric.mem_cthickening_of_dist_le (g i u t) _ _ _
      (mem_iUnion.2 ⟨i, (τ u, y), ⟨hτ u, Ico_subset_Icc_self hy⟩, rfl⟩) ?_)
    show dist (g i u t) (p (τ u) i y) ≤ d
    rw [← hyt, dist_eq_norm]
    exact ((hnear u).1 i t).trans (min_le_right _ _)
  obtain ⟨ψ, hψ, hψ1⟩ := exists_isAmbientIsotopyRel_of_family hB (fun _ : Fin n => univ) g hg
    (fun u => isCompact_iUnion fun i => by
      rw [image_univ]
      exact (hgp i u).compact_of_continuous Real.two_pi_pos.ne' (hgd i u).continuous)
    (fun u i t₁ _ ε hε => by
      obtain ⟨U, hU, h⟩ := exists_nhds_forall_eq_add_period Real.two_pi_pos
        (fun j => (hgd j u).continuous) (fun j => hgp j u) (hginj u) i t₁ hε
      refine ⟨U, hU, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * (2 * Real.pi), hk, fun u' => ((hgp j u').sub_int_mul_eq k).symm⟩)
    (fun u i t _ => Or.inl ⟨IsNear.deriv_ne_zero (by linarith) (hloc _ (hτ u)) (hnear u) i t,
      fun h => hgB u i t (hB.frontier_subset h)⟩)
  refine ⟨ψ, hψ, fun i t => ?_⟩
  simpa [g, τ, Real.smoothTransition.zero, Real.smoothTransition.one] using hψ1 i t (mem_univ t)

end FieldTheoryResults.Orbifold

end
