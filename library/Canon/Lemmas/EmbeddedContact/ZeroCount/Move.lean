/-
The signed number of zeros of a section of the contact planes does not depend on the section.
-/
import Canon.Lemmas.EmbeddedContact.ZeroCount.Frame
import Canon.Lemmas.Manifold.MovePoints

/-!
# The number of zeros of a section

Let `f` map an open set of a closed surface smoothly to a contact manifold.  A section of the
contact planes along `f` has coordinates in a local frame, and there a zero is moved by a small
diffeomorphism of the surface.  So two sections can be compared even if they have common zeros.

## Main results

* `EmbeddedContact.IsTransverseSection.exists_disjoint`: zeros can be moved off a finite set.
* `EmbeddedContact.IsTransverseSection.sum_eq`: sections that agree and have no zeros outside a
  compact set have the same signed number of zeros.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Module

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  {f : D → M} {s s' : D → EuclideanSpace ℝ (Fin 3)} {z₀ : D}

variable {v v' : D → EuclideanSpace ℝ (Fin 3)} {X : D → ℂ}

/-- **Moving a zero** of a section of the contact planes away from a finite set. -/
theorem IsTransverseSection.exists_move [T2Space D] [IsManifold 𝓘(ℂ) ω D]
    (hα : Manifold3.IsContactForm o α) {U : Set D} (hU : IsOpen U) {Z : Finset D}
    (h : IsTransverseSection α f U s Z) (hz₀ : z₀ ∈ Z) (Y : Finset D) :
    ∃ (s₁ : D → EuclideanSpace ℝ (Fin 3)) (Z₁ : Finset D), IsTransverseSection α f U s₁ Z₁ ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ z ∉ K, s₁ z = s z) ∧ ∀ y ∈ Y, y ∈ Z₁ → y ∈ Z ∧ y ≠ z₀ := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  have : LocallyCompactSpace D := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℂ)
  obtain ⟨hz₀U, hsz₀⟩ := (h.mem_iff z₀).1 hz₀
  obtain ⟨v, v', hv⟩ := exists_frame hα (f := f) (z₀ := z₀) (by
    filter_upwards [hU.mem_nhds hz₀U] with z hz
    exact (h.smooth z hz).contMDiffAt)
  -- a neighbourhood of the zero with a frame and without other zeros or points to avoid
  obtain ⟨N, hN, hNo, hz₀N⟩ := eventually_nhds_iff.1 (hv.and ((hU.eventually_mem hz₀U).and
    (((Z ∪ Y).erase z₀).finite_toSet.isClosed.isOpen_compl.eventually_mem (by simp))))
  have hNU : N ⊆ U := fun z hz => (hN z hz).2.1
  obtain ⟨C, hC, hCN, hCc⟩ := local_compact_nhds (hNo.mem_nhds hz₀N)
  have hne : NeBot (𝓝[≠] z₀) := by
    refine neBot_iff.2 fun hbot => ?_
    have ho := (chartAt ℂ z₀).isOpen_image_of_subset_source
      (isOpen_singleton_iff_punctured_nhds z₀ |>.2 hbot)
      (singleton_subset_iff.2 (mem_chart_source ℂ z₀))
    rw [image_singleton] at ho
    exact not_isOpen_singleton _ ho
  obtain ⟨b, ⟨φ, hφ, hφC, -, -⟩, hb⟩ := (((Manifold.eventually_exists_diffeomorph_apply_eq
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ)) (x := z₀)) hC).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[≠] z₀)
  have hΦC : ∀ z ∉ C, φ.symm z = z := fun z hz =>
    (congrArg φ.symm (hφC z hz)).symm.trans (φ.symm_apply_apply z)
  have hΦN : ∀ z ∈ N, φ.symm z ∈ N := fun z hz => by
    by_cases h1 : φ.symm z ∈ C
    · exact hCN h1
    · have h2 := (φ.apply_symm_apply z).symm.trans (hφC _ h1)
      rwa [← h2]
  have hbC : b ∈ C := by
    by_contra h1
    exact hb (φ.injective ((hφC b h1).trans hφ.symm))
  obtain ⟨X, hX⟩ := exists_coordinates hα (fun z hz => (hN z hz).1)
    fun z hz => ⟨h.smooth z (hNU hz), h.apply_eq_zero z (hNU hz)⟩
  have hXΦ : ∀ z ∈ N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => X (φ.symm z)) z := fun z hz =>
    (hX _ (hΦN z hz)).1.comp z φ.symm.contMDiff.contMDiffAt
  let s₁ : D → EuclideanSpace ℝ (Fin 3) := fun z =>
    if z ∈ C then frameSection v v' (fun z => X (φ.symm z)) z else s z
  have hs₁ : ∀ z ∉ C, s₁ z = s z := fun z hz => if_neg hz
  have hs₁N : ∀ z ∈ N, s₁ z = frameSection v v' (fun z => X (φ.symm z)) z := fun z hz => by
    by_cases h1 : z ∈ C
    · exact if_pos h1
    · rw [hs₁ z h1, (hX z hz).2]
      simp only [frameSection, hΦC z h1]
  have hev : ∀ z ∈ N, s₁ =ᶠ[𝓝 z] frameSection v v' (fun z => X (φ.symm z)) := fun z hz =>
    eventually_of_mem (hNo.mem_nhds hz) hs₁N
  have hev' : ∀ z ∉ N, s₁ =ᶠ[𝓝 z] s := fun z hz =>
    eventually_of_mem (hCc.isClosed.isOpen_compl.mem_nhds fun h1 => hz (hCN h1)) hs₁
  have hfr : ∀ {Y : D → ℂ} {z : D}, z ∈ N → (frameSection v v' Y z = 0 ↔ Y z = 0) := by
    intro Y z hz
    have h1 := frameMap_frameSection (f := f) (v := v) (v' := v') (X := Y) hα z
    have h2 := (hN z hz).1.2.2.2.2.ne'
    refine ⟨fun h3 => ?_, fun h3 => by simp [frameSection, h3]⟩
    rw [h3, map_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left h2
  have hzero : ∀ z ∈ N, s₁ z = 0 ↔ z = b := fun z hz => by
    rw [hs₁N z hz, hfr hz, ← hfr (hΦN z hz), ← (hX _ (hΦN z hz)).2]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h2 : φ.symm z ∈ Z := (h.mem_iff _).2 ⟨hNU (hΦN z hz), h1⟩
      have h3 : φ.symm z = z₀ := by
        by_contra h3
        exact (hN _ (hΦN z hz)).2.2 (by simp [h2, h3])
      rw [← hφ, ← h3, φ.apply_symm_apply]
    · rw [h1, ← hφ, φ.symm_apply_apply, hsz₀]
  have hmem : ∀ z, z ∈ insert b (Z.erase z₀) ↔ z ∈ U ∧ s₁ z = 0 := fun z => by
    rw [Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : z ∈ N
    · rw [hzero z h1]
      refine ⟨fun h3 => ⟨hNU h1, h3.resolve_right fun h4 => (hN z h1).2.2 ?_⟩, fun h3 => .inl h3.2⟩
      simp [h4.1, h4.2]
    · have h2 : z ≠ b := fun h2 => h1 (h2 ▸ hCN hbC)
      have h3 : z ≠ z₀ := fun h3 => h1 (h3 ▸ hz₀N)
      rw [(hev' z h1).self_of_nhds, ← h.mem_iff]
      exact ⟨fun h4 => (h4.resolve_left h2).2, fun h4 => .inr ⟨h3, h4⟩⟩
  refine ⟨s₁, insert b (Z.erase z₀), ⟨fun z hz => ?_, fun z hz => ?_, hmem, fun z hz => ?_⟩,
    ⟨C, hCN.trans hNU, hCc, hs₁⟩, fun y hy hyZ => ?_⟩
  · by_cases h1 : z ∈ N
    · exact (isSmoothSectionAt_frameSection (hN z h1).1.1 (hN z h1).1.2.1 (hXΦ z h1)).congr
        (hev z h1)
    · exact (h.smooth z hz).congr (hev' z h1)
  · by_cases h1 : z ∈ N
    · rw [hs₁N z h1]
      exact formAt_frameSection (hN z h1).1.2.2.1 (hN z h1).1.2.2.2.1
    · rw [(hev' z h1).self_of_nhds]
      exact h.apply_eq_zero z hz
  · have hz1 := (hmem z).1 hz
    by_cases h1 : z ∈ N
    · obtain rfl := (hzero z h1).1 hz1.2
      have h3 : φ.symm z = z₀ := by rw [← hφ, φ.symm_apply_apply]
      have hd := ((hX z₀ hz₀N).1.mdifferentiableAt (by simp)).hasMFDerivAt
      have hsz := h.zeroSign_ne_zero z₀ hz₀
      have hfr' : ∀ z ∈ N, ∀ᶠ z' in 𝓝 z, IsSmoothSectionAt f v z' ∧ IsSmoothSectionAt f v' z' ∧
          GaugeAnalysis.formAt α (f z') (v z') = 0 ∧ GaugeAnalysis.formAt α (f z') (v' z') = 0 ∧
            0 < GaugeAnalysis.curvatureAt α (f z') (v z') (v' z') := fun z hz =>
        eventually_of_mem (hNo.mem_nhds hz) fun z hz => (hN z hz).1
      rw [zeroSign_congr (eventually_of_mem (hNo.mem_nhds hz₀N) fun z hz => (hX z hz).2),
        zeroSign_frameSection hα (hfr' z₀ hz₀N) (hX z₀ hz₀N).1 hd
          ((hfr hz₀N).1 ((hX z₀ hz₀N).2.symm.trans hsz₀))] at hsz
      have hd' := ((φ.symm.contMDiff.mdifferentiable (by simp)) z).hasMFDerivAt
      have hd2 := HasMFDerivAt.comp z (h3.symm ▸ hd) hd'
      have h4 := zeroSign_frameSection hα (hfr' z h1) (hXΦ z h1) hd2
        ((hfr h1).1 ((hs₁N z h1).symm.trans hz1.2))
      rw [zeroSign_congr (hev z h1), h4, cast_sign_ne_zero]
      rw [cast_sign_ne_zero, ← h3] at hsz
      let T : ℂ ≃L[ℝ] ℂ := φ.symm.mfderivToContinuousLinearEquiv (by simp) z
      have h5 := LinearMap.det_comp (show ℂ →L[ℝ] ℂ from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X (φ.symm z)).toLinearMap (T : ℂ →ₗ[ℝ] ℂ)
      exact fun h6 => mul_ne_zero hsz (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
        (h5.symm.trans h6)
    · rw [zeroSign_congr (hev' z h1)]
      refine h.zeroSign_ne_zero z ((h.mem_iff z).2 ?_)
      rwa [← (hev' z h1).self_of_nhds]
  · rcases Finset.mem_insert.1 hyZ with rfl | h1
    · exact absurd (by simpa [hy] using hb) (hN y (hCN hbC)).2.2
    · exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1⟩

/-- A section of the contact planes can be changed in a compact set so that its zeros avoid a
finite set. -/
theorem IsTransverseSection.exists_disjoint [T2Space D] [IsManifold 𝓘(ℂ) ω D]
    (hα : Manifold3.IsContactForm o α) {U : Set D} (hU : IsOpen U) {Z : Finset D}
    (h : IsTransverseSection α f U s Z) (Y : Finset D) :
    ∃ (s₁ : D → EuclideanSpace ℝ (Fin 3)) (Z₁ : Finset D), IsTransverseSection α f U s₁ Z₁ ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ z ∉ K, s₁ z = s z) ∧ Disjoint Z₁ Y := by
  classical
  induction hn : (Z ∩ Y).card using Nat.strong_induction_on generalizing s Z with
  | _ n ih =>
    rcases (Z ∩ Y).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · exact ⟨s, Z, h, ⟨∅, empty_subset _, isCompact_empty, fun _ _ => rfl⟩,
        Finset.disjoint_iff_inter_eq_empty.2 h0⟩
    obtain ⟨hzZ, hzY⟩ := Finset.mem_inter.1 hz₀
    obtain ⟨s₁, Z₁, h₁, ⟨K, hKU, hK, hKs⟩, hZ₁⟩ := h.exists_move hα hU hzZ Y
    have hlt : (Z₁ ∩ Y).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun y hy => ?_).2
        ⟨z₀, hz₀, fun h1 => ?_⟩)
      · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hy
        exact Finset.mem_inter.2 ⟨(hZ₁ y h2 h1).1, h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h1
        exact (hZ₁ z₀ h2 h1).2 rfl
    obtain ⟨s₂, Z₂, h₂, ⟨L, hLU, hL, hLs⟩, hd⟩ := ih _ hlt h₁ rfl
    exact ⟨s₂, Z₂, h₂, ⟨K ∪ L, union_subset hKU hLU, hK.union hL, fun z hz =>
      (hLs z fun h => hz (.inr h)).trans (hKs z fun h => hz (.inl h))⟩, hd⟩

/-- **The number of zeros**: two sections of the contact planes along a map of a closed surface that
agree and have no zeros outside a compact set have the same signed number of zeros. -/
theorem IsTransverseSection.sum_eq [IsManifold 𝓘(ℂ) ω D] [CompactSpace D] [T2Space D] [T2Space M]
    (hα : Manifold3.IsContactForm o α) {U K : Set D} {Z Z' : Finset D} (hU : IsOpen U)
    (h : IsTransverseSection α f U s Z) (h' : IsTransverseSection α f U s' Z')
    (hK : IsCompact K) (hKU : K ⊆ U) (heq : ∀ z ∈ U \ K, s z = s' z ∧ s z ≠ 0) :
    ∑ z ∈ Z, zeroSign α f s z = ∑ z ∈ Z', zeroSign α f s' z := by
  classical
  obtain ⟨s₁, Z₁, h₁, ⟨L, hLU, hL, hLs⟩, hd⟩ := h.exists_disjoint hα hU (Z ∪ Z')
  rw [Finset.disjoint_union_right] at hd
  refine (h₁.sum_eq_of_disjoint hα hU h hd.1 (hK.union hL) (union_subset hKU hLU)
    fun z hz => ?_).symm.trans (h₁.sum_eq_of_disjoint hα hU h' hd.2 (hK.union hL)
      (union_subset hKU hLU) fun z hz => ?_)
  all_goals
    have h1 := hLs z fun h => hz.2 (.inr h)
    have h2 := heq z ⟨hz.1, fun h => hz.2 (.inl h)⟩
    rw [h1]
  · exact ⟨rfl, h2.2⟩
  · exact h2

end EmbeddedContact

end
