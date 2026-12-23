/-
The middle circle of a neck on a circle.
-/
import Canon.Lemmas.FloerAnalysis.Stab.NeckModel
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The middle circle of a neck on a circle

The band sum of the circle of a neck with the coordinate circle of the torus is the outer boundary
of either pair of pants, so it is a smoothly embedded circle.  Where a circle runs along a piece of
a sewn surface inside another one, the two have proportional velocities.

## Main definitions

* `FloerAnalysis.Stab.Neck.middleCircle`: the circle.

## Main results

* `FloerAnalysis.Stab.exists_velocity_eq_of_piece`: velocities of circles through a piece.
* `FloerAnalysis.Stab.Neck.range_middleCircle`, `isSmoothEmbedding_middleCircle`.
-/

open Set Metric Topology Function Filter
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

attribute [local instance] finrank_real_complex_fact'

/-- A circle that near one of its points runs in the image of another circle under a chart
preserving piece has there a velocity proportional to that of the other circle. -/
theorem exists_velocity_eq_of_piece {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]
    (e : OpenPartialHomeomorph Y Z)
    {L : Circle → Z} (hL : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => L (Circle.exp θ))
    {c : Circle → Y} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hinj : Injective c) (hv : ∀ s, velocity c s ≠ 0) {O : Set Y} (hO : IsOpen O)
    (hOs : O ⊆ e.source) {s t : Circle} (hcs : c s ∈ O) (hts : L t = e (c s))
    (hchart : chartAt ℂ (e (c s)) = e.symm ≫ₕ chartAt ℂ (c s))
    (hloc : ∀ t', ∀ y ∈ O, L t' = e y → y ∈ range c) :
    ∃ r : ℝ, velocity L t = (r : ℂ) * velocity c s := by
  classical
  obtain ⟨γ, h0, hγ, hcont, hd⟩ := CurveFamily.isTangentVector_range_real_mul hL t 1
  have hopen : IsOpen (e '' O) := e.isOpen_image_of_subset_source hO hOs
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), γ x ∈ e '' O :=
    hcont.eventually_mem (hopen.mem_nhds (by rw [h0, hts]; exact mem_image_of_mem e hcs))
  set δ : ℝ → Y := fun x => if γ x ∈ e '' O then e.symm (γ x) else c s with hδ
  have hδev : δ =ᶠ[𝓝 0] e.symm ∘ γ := hev.mono fun x hx => if_pos hx
  have htan : IsTangentVector (range c) (c s) ((1 : ℝ) * velocity L t) := by
    refine ⟨δ, ?_, fun x => ?_, ?_, ?_⟩
    · rw [hδev.eq_of_nhds, comp_apply, h0, hts, e.left_inv (hOs hcs)]
    · simp only [hδ]
      split_ifs with hx
      · obtain ⟨y, hy, hyx⟩ := hx
        obtain ⟨t', ht'⟩ := hγ x
        rw [← hyx, e.left_inv (hOs hy)]
        exact hloc t' y hy (ht'.trans hyx.symm)
      · exact mem_range_self s
    · refine ContinuousAt.congr ?_ hδev.symm
      refine (e.continuousAt_symm ?_).comp hcont
      rw [h0, hts]; exact e.map_source (hOs hcs)
    · refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hδev] with x hx
      rw [hts, hchart]
      exact congrArg _ hx
  obtain ⟨r, hr⟩ := (CurveFamily.isTangentVector_range_iff hc hinj hv).1 htan
  exact ⟨r, by simpa using hr⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] (N : Neck S)

namespace Neck

/-- The middle set is a smoothly embedded circle. -/
theorem exists_middleCircle : ∃ L : Circle → ModelSurface N.coords,
    range L = N.middleSet ∧ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ L := by
  obtain ⟨U, P, hU, hsub, hi, hs, hd, -, hmid, -, -⟩ := N.exists_innerPants
  have := SmoothEmbedding.isManifold_real (ModelSurface N.coords)
  set f : Circle → ℂ := fun u => (3 : ℝ) • (u : ℂ) with hf
  have hnorm : ∀ u, ‖f u‖ = 3 := fun u => by
    rw [hf, norm_smul, Real.norm_of_nonneg (by norm_num), Circle.norm_coe, mul_one]
  have hfU : ∀ u, f u ∈ U := fun u => by
    refine hsub ⟨?_, fun i hi2 => ?_⟩
    · norm_num; exact (hnorm u).le
    · have h3 := norm_sub_norm_le (f u) (i : ℂ)
      rw [hnorm, Complex.norm_natCast] at h3
      have : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hi2
      linarith
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => (u : ℂ) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hfs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f :=
    (contDiff_const_smul (3 : ℝ)).contMDiff.comp hsm
  refine ⟨P ∘ f, ?_, (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨fun u => (hs.contMDiffAt (hU.mem_nhds (hfU u))).comp u (hfs u), ?_, fun u => ?_⟩⟩
  · rw [range_comp, ← hmid]
    congr 1
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (hnorm u)
    · intro hx
      rw [mem_sphere_zero_iff_norm] at hx
      refine ⟨⟨(3 : ℝ)⁻¹ • x, ?_⟩, ?_⟩
      · simp [Submonoid.unitSphere, hx]
      · show (3 : ℝ) • (3 : ℝ)⁻¹ • x = x
        rw [smul_inv_smul₀ (by norm_num)]
  · exact fun u v h => Subtype.ext (smul_right_injective ℂ (by norm_num : (3 : ℝ) ≠ 0)
      (hi (hfU u) (hfU v) h))
  · rw [mfderiv_comp u ((hs.contMDiffAt (hU.mem_nhds (hfU u))).mdifferentiableAt (by simp))
      ((hfs u).mdifferentiableAt (by simp))]
    refine (hd _ (hfU u)).comp ?_
    show Injective
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((fun z : ℂ => (3 : ℝ) • z) ∘ fun u : Circle => (u : ℂ)) u)
    rw [mfderiv_comp u ((contDiff_const_smul (3 : ℝ)).contMDiff.mdifferentiableAt
      (n := ∞) (by simp)) ((hsm u).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine Injective.comp (g := fderiv ℝ (fun z : ℂ => (3 : ℝ) • z) (u : ℂ)) ?_
      (by convert! injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) u)
    have hdd : fderiv ℝ (fun z : ℂ => (3 : ℝ) • z) (u : ℂ) = (3 : ℝ) • ContinuousLinearMap.id ℝ ℂ :=
      ((3 : ℝ) • ContinuousLinearMap.id ℝ ℂ).fderiv
    rw [hdd]
    intro a b hab
    simpa [smul_right_injective ℂ (by norm_num : (3 : ℝ) ≠ 0)] using hab

/-- The middle circle, parametrised. -/
def middleCircle : Circle → ModelSurface N.coords := N.exists_middleCircle.choose

/-- The middle circle runs over the middle set. -/
theorem range_middleCircle : range N.middleCircle = N.middleSet :=
  N.exists_middleCircle.choose_spec.1

/-- The middle circle is smoothly embedded. -/
theorem isSmoothEmbedding_middleCircle :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ N.middleCircle :=
  N.exists_middleCircle.choose_spec.2

end Neck

end FloerAnalysis.Stab

end
