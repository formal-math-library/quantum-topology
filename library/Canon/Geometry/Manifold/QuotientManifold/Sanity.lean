/-
Tests for quotient manifolds.
-/
import Canon.Geometry.Manifold.QuotientManifold
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.NormNum
import Canon.Lemmas.FurtherNotions.MathlibLinks.Submersion

/-!
# Tests for quotient manifolds

* The sum `ℝ × ℝ → ℝ`, whose fibres are the orbits of the translations along the antidiagonal,
  presents a quotient manifold, and so does the map `t ↦ exp (i t)` from the line to the circle,
  whose fibres are the orbits of the translations by the multiples of `2π`; the cube is a smooth
  bijection which does not, and the exponential, which is not surjective, does not either.
* The quotient manifolds are the targets of the surjective submersions, in Mathlib's sense.
* The quotient manifold is determined: maps on it are continuous, or smooth, when their composites
  with the projection are, so two quotient manifolds with the same fibres are diffeomorphic.
-/

namespace Manifold.QuotientManifoldSanity

open scoped Manifold ContDiff Topology

/-- The sum of the two coordinates. -/
def sumMap : ℝ × ℝ → ℝ := fun p => p.1 + p.2

/-- The sum is smooth with surjective differential, and its fibres are the lines along the
antidiagonal. -/
theorem sumMap_isQuotientManifold :
    IsQuotientManifold 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) sumMap ∧
      ∀ p p', sumMap p = sumMap p' ↔ ∃ t : ℝ, p' = (p.1 + t, p.2 - t) := by
  have hd : ∀ x, HasFDerivAt sumMap
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) x := fun x =>
    hasFDerivAt_fst.add hasFDerivAt_snd
  refine ⟨⟨fun y => ⟨(y, 0), add_zero y⟩, (contDiff_fst.add contDiff_snd).contMDiff, fun x => ?_⟩,
    fun p p' => ⟨fun h => ⟨p'.1 - p.1, ?_⟩, ?_⟩⟩
  · rw [mfderiv_eq_fderiv, (hd x).fderiv]
    exact fun y => ⟨((y, 0) : ℝ × ℝ), add_zero y⟩
  · simp only [sumMap] at h
    exact Prod.ext (by simp) (by show p'.2 = p.2 - (p'.1 - p.1); linarith)
  · rintro ⟨t, rfl⟩
    simp only [sumMap]
    ring

/-- The circle is the quotient manifold of the line by the translations by the multiples
of `2π`. -/
theorem circleExp_isQuotientManifold :
    IsQuotientManifold 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp ∧
      ∀ s t : ℝ, Circle.exp s = Circle.exp t ↔ ∃ m : ℤ, s = t + m * (2 * Real.pi) :=
  ⟨⟨fun z => ⟨Complex.arg z, Circle.exp_arg z⟩, isLocalDiffeomorph_circleExp.contMDiff, fun t =>
    ((isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
      (by simp)).surjective⟩, fun _ _ => Circle.exp_eq_exp⟩

/-- The cube is smooth and bijective, but its differential at `0` vanishes: the line is not its
quotient manifold by it. -/
theorem cube_not : ¬ IsQuotientManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fun x : ℝ => x ^ 3 := by
  rintro ⟨-, -, h⟩
  obtain ⟨v, hv⟩ := h 0 (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hv
  change fderiv ℝ (fun x : ℝ => x ^ 3) 0 v = (1 : ℝ) at hv
  rw [← toSpanSingleton_deriv] at hv
  simp at hv
  exact zero_ne_one hv

/-- An open part is no quotient of the whole: a smooth map with bijective differentials need not
be surjective. -/
theorem exp_not : ¬ IsQuotientManifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp := by
  rintro ⟨h, -⟩
  obtain ⟨x, hx⟩ := h 0
  exact (Real.exp_pos x).ne' hx

/-- The quotient manifolds of a manifold are the targets of its surjective submersions, in Mathlib's
sense. -/
theorem isQuotientManifold_iff_isSubmersion {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] {π : M → N} :
    IsQuotientManifold 𝓘(ℝ, E) 𝓘(ℝ, E') π ↔
      Function.Surjective π ∧ IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π :=
  FurtherNotions.MathlibLinks.isQuotientManifold_iff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {π : M → N}

/-- The projection of a quotient manifold is a quotient map. -/
theorem isQuotientMap (h : IsQuotientManifold I J π) : Topology.IsQuotientMap π := by
  refine ⟨Topology.isCoinducing_iff.2 fun s => ⟨fun hs => isOpen_iff_mem_nhds.2 fun y hy => ?_,
    fun hs => hs.preimage h.2.1.continuous⟩, h.1⟩
  obtain ⟨x, rfl⟩ := h.1 y
  obtain ⟨g, hgx, hgs, hgr⟩ := exists_contMDiffAt_section_of_surjective_mfderiv h.2.1 (h.2.2 x)
  have hc : ContinuousAt g (π x) := hgs.self_of_nhds.continuousAt
  have hU : g ⁻¹' (π ⁻¹' s) ∈ 𝓝 (π x) := hc.preimage_mem_nhds (hgx.symm ▸ hs.mem_nhds hy)
  filter_upwards [hU, hgr] with z hz hz'
  exact hz' ▸ hz

/-- A map on a quotient manifold is smooth when its composite with the projection is, so the
structure is unique. -/
theorem contMDiff_of_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] (h : IsQuotientManifold I J π)
    {f : N → P} (hf : ContMDiff I K ∞ (f ∘ π)) : ContMDiff J K ∞ f := by
  intro y
  obtain ⟨x, rfl⟩ := h.1 y
  obtain ⟨g, -, hgs, hgr⟩ := exists_contMDiffAt_section_of_surjective_mfderiv h.2.1 (h.2.2 x)
  exact ((hf _).comp (π x) hgs.self_of_nhds).congr_of_eventuallyEq
    (hgr.mono fun z hz => (congrArg f hz).symm)

/-- Quotient manifolds with the same fibres are diffeomorphic by exactly one map that is
compatible with the projections. -/
theorem existsUnique_diffeomorph {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P] {ρ : M → P}
    (h : IsQuotientManifold I J π) (h' : IsQuotientManifold I K ρ)
    (hf : ∀ x y, π x = π y ↔ ρ x = ρ y) : ∃! φ : N ≃ₘ⟮J, K⟯ P, φ ∘ π = ρ := by
  have h1 : ∀ x, ρ (Function.surjInv h.1 (π x)) = ρ x := fun x =>
    (hf _ _).1 (Function.surjInv_eq h.1 _)
  have h2 : ∀ x, π (Function.surjInv h'.1 (ρ x)) = π x := fun x =>
    (hf _ _).2 (Function.surjInv_eq h'.1 _)
  refine ⟨⟨⟨ρ ∘ Function.surjInv h.1, π ∘ Function.surjInv h'.1, fun y => ?_, fun z => ?_⟩,
    contMDiff_of_comp h (h'.2.1.congr h1), contMDiff_of_comp h' (h.2.1.congr h2)⟩,
    funext h1, fun φ hφ => Diffeomorph.ext fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := h.1 y
    exact (h2 _).trans (Function.surjInv_eq h.1 _)
  · obtain ⟨x, rfl⟩ := h'.1 z
    exact (h1 _).trans (Function.surjInv_eq h'.1 _)
  · obtain ⟨x, rfl⟩ := h.1 y
    exact (congrFun hφ x).trans (h1 x).symm

end Manifold.QuotientManifoldSanity
