/-
Smooth sections without zeros of vector bundles whose rank exceeds the dimension of the base.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Sections without zeros

A smooth real vector bundle over a compact manifold has a smooth section without zeros as soon as
its rank is larger than the dimension of the manifold.  For the spinor bundles of a closed
three-manifold, which have real rank four, this is the first step of their description by vector
fields without zeros.

The section is built over the members of a finite cover one after the other.  Over the next member
one adds a small multiple of a local frame; the coefficients that produce a zero there form the
image of a map from the manifold to a vector space of larger dimension, so that arbitrarily small
coefficients avoid it.

## Main results

* `Checks.SeibergWitten.exists_contMDiff_section_ne_zero`: the existence of the section.
-/

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A section that is not zero at a point stays without zeros near that point after adding small
multiples of finitely many sections. -/
theorem eventually_add_sum_smul_ne_zero [ContMDiffVectorBundle ∞ F V I] {ι : Type*} [Fintype ι]
    {s : ∀ x, V x} {σ : ι → ∀ x, V x} (hs : CMDiff ∞ (T% s))
    (hσ : ∀ i, CMDiff ∞ (T% (σ i))) {y : M} (hy : s y ≠ 0) :
    ∀ᶠ z : (ι → ℝ) × M in 𝓝 (0, y), s z.2 + ∑ i, z.1 i • σ i z.2 ≠ 0 := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F V y
  set e := trivializationAt F V y
  have hcont : ∀ t : ∀ x, V x, CMDiff ∞ (T% t) →
      ContinuousAt (fun z : (ι → ℝ) × M => e.linearMapAt ℝ z.2 (t z.2)) (0, y) := fun t ht => by
    refine ContinuousAt.comp (f := Prod.snd) (g := fun x => e.linearMapAt ℝ x (t x)) ?_
      continuousAt_snd
    refine ((e.contMDiffAt_section_iff hb).1 (ht y)).continuousAt.congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hb] with x hx
    simp [e.coe_linearMapAt_of_mem hx]
  have h : ContinuousAt (fun z : (ι → ℝ) × M => e.linearMapAt ℝ z.2 (s z.2) +
      ∑ i, z.1 i • e.linearMapAt ℝ z.2 (σ i z.2)) (0, y) :=
    (hcont s hs).add <| tendsto_finsetSum _ fun i _ => ContinuousAt.smul
      (f := fun z : (ι → ℝ) × M => z.1 i) (by fun_prop) (hcont (σ i) (hσ i))
  filter_upwards [h.eventually_ne (y := 0) (by
    simpa [e.coe_linearMapAt_of_mem hb] using
      (e.continuousLinearEquivAt ℝ y hb).map_ne_zero_iff.2 hy)] with z hz h0
  exact hz (by simpa using congrArg (e.linearMapAt ℝ z.2) h0)

/-- **Sections without zeros.** A smooth real vector bundle over a compact manifold, possibly with
boundary, has a smooth section without zeros if its rank is larger than the dimension of the
manifold. -/
theorem exists_contMDiff_section_ne_zero [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
    (h : finrank ℝ E < finrank ℝ F) : ∃ s : ∀ x, V x, CMDiff ∞ (T% s) ∧ ∀ x, s x ≠ 0 := by
  classical
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  let b := finBasis ℝ F
  have hρ : ∀ x : M, ∃ ρ : SmoothBumpFunction I x,
      tsupport ρ ⊆ (trivializationAt F V x).baseSet := fun x => by
    obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      ((trivializationAt F V x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F V x))
    exact ⟨ρ, hρ⟩
  choose ρ hρ using hρ
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover (fun x => {y | ρ x y = 1})
    fun x => (ρ x).eventuallyEq_one
  suffices H : ∀ T : Finset M, ∃ s : ∀ x, V x, CMDiff ∞ (T% s) ∧
      ∀ y ∈ ⋃ x ∈ T, {y | ρ x y = 1}, s y ≠ 0 by
    obtain ⟨s, hs, h0⟩ := H T
    exact ⟨s, hs, fun y => h0 y (hT ▸ mem_univ y)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨0, contMDiff_zeroSection _ _, by simp⟩
  | insert x T hx ih =>
    obtain ⟨s, hs, h0⟩ := ih
    set e := trivializationAt F V x
    have hσ : ∀ i, CMDiff ∞ (T% (⇑(ρ x) • e.localFrame b i)) := fun i =>
      ContMDiffOn.smul_section_of_tsupport (ρ x).contMDiff.contMDiffOn e.open_baseSet (hρ x)
        (e.contMDiffOn_localFrame_baseSet _ b i)
    have hC : IsCompact (⋃ x ∈ T, {y | ρ x y = 1}) :=
      (isClosed_biUnion_finset fun x _ =>
        isClosed_eq (ρ x).continuous continuous_const).isCompact
    have hsmall : ∀ᶠ v : Fin (finrank ℝ F) → ℝ in 𝓝 0, ∀ y ∈ ⋃ x ∈ T, {y | ρ x y = 1},
        s y + ∑ i, v i • (⇑(ρ x) • e.localFrame b i) y ≠ 0 :=
      hC.eventually_forall_of_forall_eventually fun y hy =>
        eventually_add_sum_smul_ne_zero hs hσ (h0 y hy)
    have hf : ContMDiffOn I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) 1
        (fun y i => -e.localFrameCoeff I b i y (s y)) e.baseSet :=
      contMDiffOn_pi_space.2 fun i =>
        ((contMDiffOn_baseSet_localFrameCoeff b hs.contMDiffOn i).of_le (by simp)).neg
    obtain ⟨v, hv, hv'⟩ := (Manifold.dense_compl_image_of_contMDiffOn e.open_baseSet hf
      (by simpa using h)).exists_mem_open isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 hsmall⟩
    refine ⟨fun y => s y + ∑ i, v i • (⇑(ρ x) • e.localFrame b i) y, ?_, fun y hy h => ?_⟩
    · exact hs.add_section (ContMDiff.sum_section fun i _ => (hσ i).const_smul_section)
    · simp only [Finset.set_biUnion_insert, mem_union] at hy
      by_cases hyC : y ∈ ⋃ x ∈ T, {y | ρ x y = 1}
      · exact mem_of_mem_nhds (mem_interior_iff_mem_nhds.1 hv') y hyC h
      have hy1 : ρ x y = 1 := hy.resolve_right hyC
      have hye : y ∈ e.baseSet := hρ x (subset_tsupport _ (by simp [hy1]))
      have h' : s y = -∑ i, v i • e.basisAt b hye i := eq_neg_of_add_eq_zero_left (by
        simpa [hy1, hye] using h)
      refine hv ⟨y, hye, funext fun i => ?_⟩
      show -(e.localFrameCoeff I b i y (s y)) = v i
      rw [e.localFrameCoeff_apply_of_mem_baseSet b hye s, h']
      simp [Finsupp.single_apply]

end Checks.SeibergWitten
