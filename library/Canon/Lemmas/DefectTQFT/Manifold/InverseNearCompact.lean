/-
Inverses near compact sets and extensions across a hyperplane near compact sets.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Near a compact set

A map that is injective on a compact set and a local diffeomorphism at its points is a
diffeomorphism of a neighbourhood onto an open set.  A map that is smooth up to the boundary of a
half space near a compact part of the boundary agrees there with a smooth map of the whole space.

## Main results

* `DefectTQFT.exists_partialDiffeomorph_near_compact`.
* `DefectTQFT.exists_contDiff_eqOn_half`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

section Inverse

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- **A neighbourhood of a compact set is mapped diffeomorphically.** -/
theorem exists_partialDiffeomorph_near_compact [T2Space N] [Nonempty M] {f : M → N} {K U : Set M}
    (hK : IsCompact K) (hinj : InjOn f K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ Φ : PartialDiffeomorph I J M N ∞, K ⊆ Φ.source ∧ Φ.source ⊆ U ∧ (Φ : M → N) = f := by
  obtain ⟨t, ht, hti⟩ := hinj.exists_mem_nhdsSet hK
    (fun x hx => (hloc x (hKU hx)).contMDiffAt.continuousAt)
    fun x hx => (hloc x (hKU hx)).exists_injOn
  set O := interior t ∩ U with hO
  have hOo : IsOpen O := isOpen_interior.inter hU
  have hKO : K ⊆ O := subset_inter (subset_interior_iff_mem_nhdsSet.2 ht) hKU
  have hOi : InjOn f O := hti.mono (inter_subset_left.trans interior_subset)
  have hnear : ∀ x (hx : x ∈ O), ∀ᶠ y in 𝓝 (f x),
      y ∈ f '' O ∧ invFunOn f O y = (hloc x hx.2).localInverse y := by
    intro x hx
    set h := hloc x hx.2
    have h1 : h.localInverse (f x) = x := h.localInverse_left_inv h.localInverse_mem_target
    have h2 : ∀ᶠ y in 𝓝 (f x), h.localInverse y ∈ O :=
      h.localInverse_contMDiffAt.continuousAt.eventually (by rw [h1]; exact hOo.mem_nhds hx)
    filter_upwards [h2, h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy hy'
    have h3 : f (h.localInverse y) = y := h.localInverse_right_inv hy'
    exact ⟨⟨_, hy, h3⟩, hOi (invFunOn_mem ⟨_, hy, h3⟩) hy
      ((invFunOn_eq ⟨_, hy, h3⟩).trans h3.symm)⟩
  refine ⟨{ toFun := f
            invFun := invFunOn f O
            source := O
            target := f '' O
            map_source' := fun x hx => mem_image_of_mem f hx
            map_target' := fun y hy => invFunOn_mem hy
            left_inv' := fun x hx => hOi.leftInvOn_invFunOn hx
            right_inv' := fun y hy => invFunOn_eq hy
            open_source := hOo
            open_target := ?_
            contMDiffOn_toFun := fun x hx => (hloc x hx.2).contMDiffAt.contMDiffWithinAt
            contMDiffOn_invFun := ?_ }, hKO, inter_subset_right, rfl⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    exact (hnear x hx).mono fun y hy => hy.1
  · rintro _ ⟨x, hx, rfl⟩
    exact ((hloc x hx.2).localInverse_contMDiffAt.congr_of_eventuallyEq
      ((hnear x hx).mono fun y hy => hy.2)).contMDiffWithinAt

end Inverse

/-- **Extension from a half space near a compact part of its boundary.** -/
theorem exists_contDiff_eqOn_half {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f : ℝ × V → W} {U : Set (ℝ × V)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (U ∩ {z | 0 ≤ z.1})) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ (F : ℝ × V → W) (O : Set (ℝ × V)), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ ContDiff ℝ ∞ F ∧
      ∀ z ∈ O, 0 ≤ z.1 → F z = f z := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  set C : Set (ℝ × V) := L ∩ {z | 0 ≤ z.1}
  have hC : IsClosed C := hL.isClosed.inter (isClosed_le continuous_const continuous_fst)
  obtain ⟨F, hF, hFf⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, ℝ × V)) hC
    (f := f) fun x hx => by
      obtain ⟨g, O, hO, hxO, hg, hgf⟩ :=
        SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
          (ContinuousLinearMap.fst ℝ ℝ V) (e := ((1 : ℝ), (0 : V))) rfl hf
          (hU.mem_nhds (hLU hx.1))
      exact ⟨O, hO.mem_nhds hxO, g, hg.contMDiffOn, fun y hy => hgf y hy.1 hy.2.2⟩
  exact ⟨F, interior L, isOpen_interior, hKL, interior_subset.trans hLU,
    hF.contDiff, fun z hz h0 => hFf ⟨interior_subset hz, h0⟩⟩

end DefectTQFT
