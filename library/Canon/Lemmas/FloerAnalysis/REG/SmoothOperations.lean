/-
Smooth operations on families with uniformly bounded derivatives.
-/
import Canon.Lemmas.Analysis.DerivBound.At
import Canon.Lemmas.FloerAnalysis.TRI.FibreBounds

/-!
# Smooth operations on families with bounded derivatives

A smooth map of several variables may be applied to families with uniformly bounded derivatives. Its
increments are divided by a factor of the steps.

## Main results

* `FloerAnalysis.HasUniformDerivBounds.comp_contDiffOn`: smooth operations.
* `FloerAnalysis.HasUniformDerivBounds.exists_eq_add_smul`: the increments of a smooth map.
-/

open MeasureTheory Metric Set
open scoped ContDiff

namespace FloerAnalysis.HasUniformDerivBounds

variable {ι X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : ι → X → Y} {s : Set X}

/-- Bounds at all points of an open set. -/
theorem of_derivBoundAt {B : ℕ → ℝ} {w : X → ℝ} (hs : IsOpen s) (hw : ∀ x ∈ s, |w x| ≤ 1)
    (hf : ∀ i, ∀ x ∈ s, DerivBoundAt B (w x) (f i) x) : HasUniformDerivBounds ⊤ f s := by
  refine ⟨fun i x hx => (hf i x hx).contDiffAt.contDiffWithinAt,
    fun k _ => ⟨|B k|, fun i x hx => ?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k hs hx]
  refine ((hf i x hx).norm_le k).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw x hx)

/-- The derivative in a fixed direction has bounds. -/
theorem fderiv_apply (hf : HasUniformDerivBounds ⊤ f s) (hs : IsOpen s) (v : X) :
    HasUniformDerivBounds ⊤ (fun i x => fderiv ℝ (f i) x v) s :=
  ((hf.fderivWithin hs.uniqueDiffOn (by simp)).clm_comp (ContinuousLinearMap.apply ℝ Y v)
    hs.uniqueDiffOn).congr fun i x hx => by simp [fderivWithin_of_isOpen hs hx]

/-- A smooth map keeps the bounds, if the values stay in a closed subset of its domain. -/
theorem comp_contDiffOn [ProperSpace Y] (hf : HasUniformDerivBounds ⊤ f s) (hs : UniqueDiffOn ℝ s)
    {V C : Set Y} (hV : IsOpen V) {φ : Y → Z} (hφ : ContDiffOn ℝ ∞ φ V) (hC : IsClosed C)
    (hCV : C ⊆ V) (hfC : ∀ i, MapsTo (f i) s C) :
    HasUniformDerivBounds ⊤ (fun i x => φ (f i x)) s := by
  obtain ⟨R, -, hR⟩ := hf.exists_norm_le
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between
    ((isCompact_closedBall (0 : Y) R).inter_left hC) hV (inter_subset_left.trans hCV)
  have hφL : HasUniformDerivBounds ⊤ (fun _ : ι => φ) (interior L) :=
    of_contDiffOn_isCompact hφ hV.uniqueDiffOn hL hLV interior_subset isOpen_interior.uniqueDiffOn
  exact hφL.comp hf isOpen_interior.uniqueDiffOn hs fun i x hx =>
    hKL ⟨hfC i hx, mem_closedBall_zero_iff.2 (hR i x hx)⟩

/-- A smooth map keeps the bounds. -/
theorem comp_contDiff [ProperSpace Y] (hf : HasUniformDerivBounds ⊤ f s) (hs : UniqueDiffOn ℝ s)
    {φ : Y → Z} (hφ : ContDiff ℝ ∞ φ) : HasUniformDerivBounds ⊤ (fun i x => φ (f i x)) s :=
  hf.comp_contDiffOn hs isOpen_univ hφ.contDiffOn isClosed_univ subset_rfl fun _ _ _ => trivial

universe u

/-- The increments of a smooth map are divided by a factor of the steps. -/
theorem exists_eq_add_smul {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {s : Set X} {f g : ι → X → Y}
    (hf : HasUniformDerivBounds ⊤ f s) (hg : HasUniformDerivBounds ⊤ g s) (hs : UniqueDiffOn ℝ s)
    (hsc : Convex ℝ s) {V C : Set Y} (hV : IsOpen V) {φ : Y → Z} (hφ : ContDiffOn ℝ ∞ φ V)
    (hC : IsClosed C) (hCc : Convex ℝ C) (hCV : C ⊆ V) {a : ι → ℝ} {A : ℝ} (ha : ∀ i, |a i| ≤ A)
    (hfC : ∀ i, MapsTo (f i) s C) (hgC : ∀ i, MapsTo (fun x => f i x + a i • g i x) s C) :
    ∃ h : ι → X → Z, HasUniformDerivBounds ⊤ h s ∧
      ∀ i, ∀ x ∈ s, φ (f i x + a i • g i x) = φ (f i x) + a i • h i x := by
  have hmem (i : ι) {x : X} (hx : x ∈ s) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      f i x + u • a i • g i x ∈ C := by
    have := hCc.add_smul_sub_mem (hfC i hx) (hgC i hx) hu
    simpa using this
  have hφ' : ContDiffOn ℝ ∞ (fun p : Y × Y => fderiv ℝ φ p.1 p.2) (V ×ˢ univ) :=
    ((hφ.fderiv_of_isOpen hV (by simp)).comp contDiffOn_fst fun p hp => hp.1).clm_apply
      contDiffOn_snd
  refine ⟨fun i x => ∫ u in (0 : ℝ)..1, fderiv ℝ φ (f i x + u • a i • g i x) (g i x),
    intervalIntegral (φ := fun i x u => fderiv ℝ φ (f i x + u • a i • g i x) (g i x)) hs hsc
      (fun i => ?_) ?_, fun i x hx => ?_⟩
  · have hf1 : ContDiffOn ℝ ∞ (fun p : X × ℝ => f i p.1) (s ×ˢ Icc (0 : ℝ) 1) :=
      (hf.1 i).comp contDiffOn_fst fun p hp => hp.1
    have hg1 : ContDiffOn ℝ ∞ (fun p : X × ℝ => g i p.1) (s ×ˢ Icc (0 : ℝ) 1) :=
      (hg.1 i).comp contDiffOn_fst fun p hp => hp.1
    exact hφ'.comp (f := fun p : X × ℝ => (f i p.1 + p.2 • a i • g i p.1, g i p.1))
      ((hf1.add (contDiffOn_snd.smul (hg1.const_smul (a i)))).prodMk hg1)
      fun p hp => ⟨hCV (hmem i hp.1 hp.2), trivial⟩
  · have hf1 := hf.comp_index fun p : ι × Icc (0 : ℝ) 1 => p.1
    have hg1 := hg.comp_index fun p : ι × Icc (0 : ℝ) 1 => p.1
    have hu (p : ι × Icc (0 : ℝ) 1) : ‖(p.2 : ℝ) * a p.1‖ ≤ A := by
      rw [norm_mul, Real.norm_of_nonneg p.2.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.2.2.2).trans (ha p.1)
    have h1 := ((of_const (n := ⊤) (s := s) hu).prodMk (hf1.prodMk hg1 hs) hs).comp_contDiff hs
      (φ := fun q : ℝ × Y × Y => (q.2.1 + q.1 • q.2.2, q.2.2)) (by fun_prop)
    refine (h1.comp_contDiffOn hs (hV.prod isOpen_univ) hφ' (hC.prod isClosed_univ)
      (prod_mono hCV subset_rfl) fun p x hx => ⟨?_, trivial⟩).congr fun p x hx => ?_
    · simpa only [mul_smul] using hmem p.1 hx p.2.2
    · simp only [mul_smul]
  · have hd (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun u : ℝ => φ (f i x + u • a i • g i x))
          (a i • fderiv ℝ φ (f i x + u • a i • g i x) (g i x)) u := by
      rw [uIcc_of_le zero_le_one] at hu
      have h1 := ((hφ.contDiffAt (hV.mem_nhds (hCV (hmem i hx hu)))).differentiableAt
        (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun u : ℝ => f i x + u • a i • g i x) (a i • g i x) u := by
        simpa using ((hasDerivAt_id u).smul_const (a i • g i x)).const_add (f i x)
      have h3 := h1.comp_hasDerivAt u h2
      rw [map_smul] at h3
      exact h3
    have h3 : IntervalIntegrable (fun u => a i • fderiv ℝ φ (f i x + u • a i • g i x) (g i x))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (hφ'.continuousOn.comp (t := V ×ˢ univ)
        (f := fun u : ℝ => (f i x + u • a i • g i x, g i x)) (by fun_prop)
        fun u hu => ⟨hCV (hmem i hx hu), trivial⟩).const_smul (a i)
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd h3
    rw [intervalIntegral.integral_smul] at h4
    simp only [one_smul, zero_smul, add_zero] at h4
    rw [h4, add_sub_cancel]

end FloerAnalysis.HasUniformDerivBounds
