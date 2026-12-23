import Canon.Geometry.Manifold.IsDiffeomorph
import Canon.Lemmas.Manifold.CubicLine
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.UnitInterval

/-!
# Tests for `ChartedSpace.IsDiffeomorph`

* `isDiffeomorph_iff_exists_diffeomorph`: a map is a diffeomorphism exactly when it underlies one
  of Mathlib's bundled diffeomorphisms `M ≃ₘ^∞⟮I, J⟯ N`.
* `isDiffeomorph_of_inverse`, `contMDiff_of_leftInverse`: any smooth two-sided inverse will do,
  and every left inverse of a diffeomorphism is smooth.
* `isDiffeomorph_id`, `isDiffeomorph_comp`, `isDiffeomorph_symm`, `isHomeomorph`: first
  properties.
* `contMDiffAt_of_extension`: a map whose expression in the charts extends to a `C^∞` map on an
  open set of the ambient space is smooth there in the sense used.
* Examples: `x ↦ 2 x + 1` on the line, and the flip `t ↦ 1 - t` of the interval `[0, 1]`, a
  manifold with boundary.
* Not diffeomorphisms: `x ↦ x ^ 3`, a smooth homeomorphism whose inverse is not smooth; the cube
  root, a homeomorphism with smooth inverse that is not smooth; the exponential, not surjective.
-/

namespace ChartedSpace.IsDiffeomorphSanity

open Function Set
open scoped Manifold ContDiff

section General

variable {E H F G E' H' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} {K : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace P] [ChartedSpace H' P]

/-- A map is a diffeomorphism exactly when it is the map of one of Mathlib's diffeomorphisms of
class `C^∞`. -/
theorem isDiffeomorph_iff_exists_diffeomorph {f : M → N} :
    IsDiffeomorph I J f ↔ ∃ Φ : M ≃ₘ^∞⟮I, J⟯ N, ⇑Φ = f := by
  constructor
  · intro h
    exact ⟨⟨Equiv.ofBijective f h.bijective, h.contMDiff, h.contMDiff_symm⟩, rfl⟩
  · rintro ⟨Φ, rfl⟩
    refine ⟨Φ.bijective, Φ.contMDiff, ?_⟩
    have h : ⇑(Equiv.ofBijective Φ Φ.bijective).symm = Φ.symm := by
      funext y
      apply Φ.injective
      exact (Equiv.ofBijective_apply_symm_apply (⇑Φ) Φ.bijective y).trans
        (Φ.apply_symm_apply y).symm
    rw [h]
    exact Φ.symm.contMDiff

/-- A smooth map with a smooth two-sided inverse is a diffeomorphism. -/
theorem isDiffeomorph_of_inverse {f : M → N} {g : N → M} (hgf : LeftInverse g f)
    (hfg : RightInverse g f) (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g) :
    IsDiffeomorph I J f :=
  isDiffeomorph_iff_exists_diffeomorph.2 ⟨⟨⟨f, g, hgf, hfg⟩, hf, hg⟩, rfl⟩

/-- Every left inverse of a diffeomorphism is smooth: it is the inverse function. -/
theorem contMDiff_of_leftInverse {f : M → N} (h : IsDiffeomorph I J f) {g : N → M}
    (hg : LeftInverse g f) : ContMDiff J I ∞ g := by
  have hg' : g = (Equiv.ofBijective f h.bijective).symm := by
    funext y
    obtain ⟨x, rfl⟩ := h.bijective.2 y
    rw [hg x]
    exact ((Equiv.ofBijective f h.bijective).symm_apply_apply x).symm
  rw [hg']
  exact h.contMDiff_symm

/-- The identity is a diffeomorphism. -/
theorem isDiffeomorph_id : IsDiffeomorph I I (id : M → M) :=
  isDiffeomorph_of_inverse (g := id) (fun _ => rfl) (fun _ => rfl) contMDiff_id contMDiff_id

/-- The inverse function of a diffeomorphism is a diffeomorphism. -/
theorem isDiffeomorph_symm {f : M → N} (h : IsDiffeomorph I J f) :
    IsDiffeomorph J I (Equiv.ofBijective f h.bijective).symm :=
  isDiffeomorph_of_inverse (g := f) (Equiv.ofBijective f h.bijective).apply_symm_apply
    (Equiv.ofBijective f h.bijective).symm_apply_apply h.contMDiff_symm h.contMDiff

/-- A composite of diffeomorphisms is a diffeomorphism. -/
theorem isDiffeomorph_comp {f : M → N} {g : N → P} (hg : IsDiffeomorph J K g)
    (hf : IsDiffeomorph I J f) : IsDiffeomorph I K (g ∘ f) := by
  obtain ⟨Φ, rfl⟩ := isDiffeomorph_iff_exists_diffeomorph.1 hf
  obtain ⟨Ψ, rfl⟩ := isDiffeomorph_iff_exists_diffeomorph.1 hg
  exact isDiffeomorph_iff_exists_diffeomorph.2 ⟨Φ.trans Ψ, rfl⟩

/-- A diffeomorphism is a homeomorphism. -/
theorem isHomeomorph {f : M → N} (h : IsDiffeomorph I J f) : IsHomeomorph f := by
  obtain ⟨Φ, rfl⟩ := isDiffeomorph_iff_exists_diffeomorph.1 h
  exact Φ.toHomeomorph.isHomeomorph

/-- Smoothness at a point in the form of the source: if `f` is continuous at `x` and its
expression in the charts at `x` and `f x` agrees, on an open neighbourhood `W` of the image of `x`
in the ambient space, with a `C^∞` map `g` defined on `W`, then `f` is smooth at `x`. -/
theorem contMDiffAt_of_extension {f : M → N} {x : M} (hf : ContinuousAt f x) {W : Set E}
    (hW : IsOpen W) (hx : extChartAt I x x ∈ W) {g : E → F} (hg : ContDiffOn ℝ ∞ g W)
    (h : ∀ y ∈ W ∩ range I, g y = extChartAt J (f x) (f ((extChartAt I x).symm y))) :
    ContMDiffAt I J ∞ f x := by
  rw [contMDiffAt_iff]
  refine ⟨hf, ?_⟩
  have hg' : ContDiffWithinAt ℝ ∞ g (range I) (extChartAt I x x) :=
    (hg.contDiffAt (hW.mem_nhds hx)).contDiffWithinAt
  refine hg'.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem_nhdsWithin (range I) (hW.mem_nhds hx)] with y hy
    exact (h y ⟨hy.2, hy.1⟩).symm
  · exact (h _ ⟨hx, mem_range_self _⟩).symm

end General

section Examples

/-- The affine map `x ↦ 2 x + 1` is a diffeomorphism of the real line. -/
theorem isDiffeomorph_affine : IsDiffeomorph 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => 2 * x + 1) := by
  refine isDiffeomorph_of_inverse (g := fun y : ℝ => (y - 1) / 2) (fun x => ?_) (fun y => ?_)
    ?_ ?_
  · simp
  · simp only
    ring
  · rw [contMDiff_iff_contDiff]
    fun_prop
  · rw [contMDiff_iff_contDiff]
    fun_prop

/-- The flip `t ↦ 1 - t` is a diffeomorphism of the interval `[0, 1]`, a manifold with
boundary. -/
theorem isDiffeomorph_unitInterval_symm :
    IsDiffeomorph (𝓡∂ 1) (𝓡∂ 1) (fun t : unitInterval => unitInterval.symm t) := by
  have h : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun t : unitInterval => unitInterval.symm t) := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    refine ⟨unitInterval.continuous_symm, ?_⟩
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ℝ => 1 - s) := by
      rw [contMDiff_iff_contDiff]
      fun_prop
    exact h1.comp contMDiff_subtypeVal_Icc
  exact isDiffeomorph_of_inverse (g := fun t : unitInterval => unitInterval.symm t)
    unitInterval.symm_symm unitInterval.symm_symm h h

/-- The map `x ↦ x ^ 3` is a smooth homeomorphism of the real line, but not a diffeomorphism:
its inverse function, the cube root, is not differentiable at `0`. -/
theorem not_isDiffeomorph_pow_three : ¬ IsDiffeomorph 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => x ^ 3) := by
  intro h
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Manifold.cubing.symm :=
    contMDiff_of_leftInverse h Manifold.cubing.symm_apply_apply
  exact Manifold.not_differentiableAt_cubing_symm
    ((contMDiff_iff_contDiff.1 hs).differentiable (by simp) 0)

/-- The cube root is a homeomorphism of the real line with smooth inverse `x ↦ x ^ 3`, but not a
diffeomorphism: it is not smooth. -/
theorem not_isDiffeomorph_cubing_symm : ¬ IsDiffeomorph 𝓘(ℝ) 𝓘(ℝ) Manifold.cubing.symm :=
  fun h => Manifold.not_differentiableAt_cubing_symm
    ((contMDiff_iff_contDiff.1 h.contMDiff).differentiable (by simp) 0)

/-- The exponential is smooth and injective, but not a diffeomorphism of the real line: it is not
surjective. -/
theorem not_isDiffeomorph_exp : ¬ IsDiffeomorph 𝓘(ℝ) 𝓘(ℝ) Real.exp := by
  intro h
  obtain ⟨x, hx⟩ := h.bijective.2 0
  exact (Real.exp_pos x).ne' hx

end Examples

end ChartedSpace.IsDiffeomorphSanity
