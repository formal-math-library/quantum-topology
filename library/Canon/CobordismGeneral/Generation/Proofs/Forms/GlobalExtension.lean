import Canon.CobordismGeneral.Generation.Proofs.Forms.Extension
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Zoom

/-!
# A critical point continued to a function on the whole space

A function with a critical point at which the second derivative lies in an open convex set of
forms agrees near that point with a function on the whole space all of whose second derivatives
lie in the set: at a small scale it is near its quadratic function.

## Main results

* `CobordismGeneral.Generation.exists_contDiff_forall_fderiv_mem`.
-/

open Set Filter Metric Canon Canon.Bordism
open CobordismLow.DimensionTwo (zoom isSmoothAlongFibres_zoom sq_mul_zoom fibreDeriv_zoom_zero)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {R : Set (V →L[ℝ] V →L[ℝ] ℝ)}

omit [FiniteDimensional ℝ V] in
/-- Rescaling a member about a point and its values by the square of the scale keeps the second
derivatives in the set. -/
theorem snd_fderiv_rescale_mem {F : V × ℝ → ℝ} (hF : IsSmoothAlongFibres F univ)
    (hFR : ∀ q, fibreDeriv (fibreDeriv F) q ∈ R) (x₀ : V) {t : ℝ} (ht : 0 < t) (a : ℝ) (u : V) :
    fderiv ℝ (fderiv ℝ fun y ↦ a + t ^ 2 * F (t⁻¹ • (y - x₀), t)) u ∈ R := by
  have hed : ∀ v, HasFDerivAt (fun y ↦ t⁻¹ • (y - x₀)) (t⁻¹ • ContinuousLinearMap.id ℝ V) v :=
    fun v ↦ ((hasFDerivAt_id v).sub_const x₀).const_smul t⁻¹
  have hFt : ContDiff ℝ ∞ fun y ↦ F (y, t) :=
    contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, t) trivial
  have h₁ : fderiv ℝ (fun y ↦ a + t ^ 2 * F (t⁻¹ • (y - x₀), t)) =
      fun y ↦ t • fderiv ℝ (fun y ↦ F (y, t)) (t⁻¹ • (y - x₀)) := funext fun y ↦ by
    have h := (((hFt.differentiable (by simp) (t⁻¹ • (y - x₀))).hasFDerivAt.comp y
      (hed y)).const_mul (t ^ 2)).const_add a
    refine h.fderiv.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]
    field_simp
  have h₂ : HasFDerivAt (fun y ↦ t • fderiv ℝ (fun y ↦ F (y, t)) (t⁻¹ • (y - x₀)))
      (t • (fibreDeriv (fibreDeriv F) (t⁻¹ • (u - x₀), t)).comp
        (t⁻¹ • ContinuousLinearMap.id ℝ V)) u :=
    HasFDerivAt.const_smul (HasFDerivAt.comp (g := fun y ↦ fibreDeriv F (y, t)) u
      ((hF.fibreDeriv isOpen_univ).hasFDerivAt (q := (t⁻¹ • (u - x₀), t)) trivial) (hed u)) t
  rw [h₁, h₂.fderiv]
  convert hFR (t⁻¹ • (u - x₀), t) using 1
  ext v w
  simp [smul_smul, mul_inv_cancel₀ ht.ne']

/-- **A critical point continued to the whole space.** A function with second derivative in an
open convex set at a critical point agrees near it with a function on the whole space with all
second derivatives in the set. -/
theorem exists_contDiff_forall_fderiv_mem (hR : IsOpen R) (hRc : Convex ℝ R) {f : V → ℝ} {x₀ : V}
    {O : Set V} (hO : IsOpen O) (hx₀ : x₀ ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hcrit : fderiv ℝ f x₀ = 0) (hmem : fderiv ℝ (fderiv ℝ f) x₀ ∈ R) :
    ∃ (F : V → ℝ) (δ : ℝ), 0 < δ ∧ ball x₀ δ ⊆ O ∧ ContDiff ℝ ∞ F ∧
      (∀ u, fderiv ℝ (fderiv ℝ F) u ∈ R) ∧ EqOn F f (ball x₀ δ) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨χ, hχ, hχ1, hχc, hχO⟩ := exists_contDiff_bump (E := V) isCompact_singleton
    (hO.preimage (continuous_const_add x₀))
    (singleton_subset_iff.2 (show x₀ + 0 ∈ O by rwa [add_zero]))
  rw [nhdsSet_singleton] at hχ1
  let g : V → ℝ := fun v ↦ χ v * f (x₀ + v)
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun v ↦ by
    by_cases hv : v ∈ tsupport χ
    · exact hχ.contDiffAt.mul ((hf.contDiffAt (hO.mem_nhds (hχO hv))).comp v
        (contDiff_const.add contDiff_id).contDiffAt)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hv)
        fun z hz ↦ by simp [g, image_eq_zero_of_notMem_tsupport hz])
  have hgf : g =ᶠ[𝓝 0] fun v ↦ f (x₀ + v) := hχ1.mono fun v hv ↦ by simp [g, hv]
  have hg₁ : fderiv ℝ g 0 = 0 := by
    rw [hgf.fderiv_eq, fderiv_comp_add_left, add_zero, hcrit]
  have hg₂ : fderiv ℝ (fderiv ℝ g) 0 ∈ R := by
    rw [hgf.fderiv.fderiv_eq, show fderiv ℝ (fun v ↦ f (x₀ + v)) = fun v ↦ fderiv ℝ f (x₀ + v) from
      funext fun v ↦ fderiv_comp_add_left (f := f) x₀, fderiv_comp_add_left, add_zero]
    exact hmem
  -- the rescaled functions and their quadratic limit
  set g' : V × Unit → ℝ := fun q ↦ g q.1
  have hg' : IsSmoothAlongFibres g' univ := IsSmoothAlongFibres.of_contDiff hg
  let Z : V × ℝ → ℝ := fun q ↦ zoom g' (q.1, (), q.2)
  have hZ : IsSmoothAlongFibres Z univ :=
    ((isSmoothAlongFibres_zoom hg').pullback
      (continuous_const.prodMk continuous_id : Continuous fun r : ℝ ↦ ((), r))).mono
      (subset_univ _)
  have hF₀ : ContDiff ℝ ∞ fun y ↦ Z (y, 0) :=
    contDiff_iff_contDiffAt.2 fun y ↦ hZ.1 (y, 0) trivial
  have hF₀R : ∀ y, fderiv ℝ (fderiv ℝ fun y ↦ Z (y, 0)) y ∈ R := fun y ↦ by
    rw [show fderiv ℝ (fun y ↦ Z (y, 0)) = fun y ↦ fibreDeriv (fibreDeriv g') (0, ()) y from
      funext fun y ↦ fibreDeriv_zoom_zero hg' y]
    rw [ContinuousLinearMap.fderiv]
    exact hg₂
  obtain ⟨F, B, hF, hFR, hB, -, hCB, hFZ, -⟩ := exists_extension_of_forms hR hRc hF₀ hF₀R
    isOpen_univ hZ (x := (0 : ℝ)) (fun _ _ ↦ rfl) (isCompact_closedBall (0 : V) 1) fun _ _ ↦ trivial
  -- a scale at which the function is the extension
  obtain ⟨A, T, -, hT, hCA, hT0, hATB⟩ := generalized_tube_lemma (isCompact_closedBall (0 : V) 1)
    (isCompact_singleton (x := (0 : ℝ))) hB fun q hq ↦ by
      rw [show q = (q.1, 0) from Prod.ext rfl hq.2]
      exact hCB _ hq.1
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem hχ1 ((hO.preimage (continuous_const_add x₀)).mem_nhds
      (show x₀ + 0 ∈ O by rwa [add_zero])))
  obtain ⟨δ₁, hδ₁, hδ₁T⟩ := Metric.mem_nhds_iff.1 (hT.mem_nhds (hT0 (mem_singleton 0)))
  obtain ⟨t, ht, htT, htη⟩ : ∃ t : ℝ, 0 < t ∧ t ∈ T ∧ t < η :=
    ⟨min δ₁ η / 2, by positivity, hδ₁T (by
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      linarith [min_le_left δ₁ η, lt_min hδ₁ hη]), by linarith [min_le_right δ₁ η, lt_min hδ₁ hη]⟩
  have hnear : ∀ y ∈ ball x₀ t, χ (y - x₀) = 1 ∧ y ∈ O := fun y hy ↦ by
    have h := hηsub (show y - x₀ ∈ ball (0 : V) η by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hy).trans htη)
    exact ⟨h.1, by simpa using h.2⟩
  let e : V → V := fun y ↦ t⁻¹ • (y - x₀)
  refine ⟨fun y ↦ g 0 + t ^ 2 * F (e y, t), t, ht, fun y hy ↦ (hnear y hy).2,
    contDiff_const.add (contDiff_const.mul (ContDiff.comp (g := fun y ↦ F (y, t))
      (contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, t) trivial)
      ((contDiff_id.sub contDiff_const).const_smul t⁻¹))),
    fun u ↦ snd_fderiv_rescale_mem hF hFR x₀ ht (g 0) u, fun y hy ↦ ?_⟩
  · have hey : e y ∈ closedBall (0 : V) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
        ← dist_eq_norm, inv_mul_le_iff₀ ht, mul_one]
      exact (mem_ball.1 hy).le
    change g 0 + t ^ 2 * F (e y, t) = f y
    rw [hFZ (show (e y, t) ∈ B from hATB ⟨hCA hey, htT⟩)]
    simp only [Z]
    rw [sq_mul_zoom hg' (show fibreDeriv g' (0, ()) = 0 from hg₁)]
    simp [g', e, g, smul_smul, mul_inv_cancel₀ ht.ne', (hnear y hy).1]

end CobordismGeneral.Generation
