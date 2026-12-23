/-
Surfaces are thin in a four-manifold.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.PushOff
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Port.Analysis.CountableAvoidance
import Canon.Lemmas.Port.Manifold.Curve.Complement
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Surfaces are thin

In a vector space of dimension above three a set covered by countably many images of surfaces
leaves a path connected complement: the cone over it from a point has dimension at most three.
Read in charts, a closed set covered by countably many smooth surfaces in the interior of a
four-manifold is thin: paths are pushed off it rel ends, and it disconnects no connected open set.

## Main results

* `DiscEmbedding.isPathConnected_compl_of_surfaces`: in a vector space.
* `DiscEmbedding.exists_homotopic_off_surfaces`: paths in an open set are pushed off the surfaces.
* `DiscEmbedding.isPathConnected_diff_surfaces`: connected open sets stay connected.
-/

open Set Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Countable ι]

/-- **A vector space off surfaces is path connected.** -/
theorem isPathConnected_compl_of_surfaces (hdim : 3 < finrank ℝ F) {g : ι → ℂ → F}
    {D : ι → Set ℂ} (hg : ∀ i, ∀ r ∈ D i, ContDiffAt ℝ 1 (g i) r) {s : Set F}
    (hs : s ⊆ ⋃ i, g i '' D i) : IsPathConnected sᶜ := by
  let cone : F → ι → ℝ × ℂ → F := fun x i p => x + p.1 • (g i p.2 - x)
  have hcone : ∀ x i, dimH (cone x i '' (univ ×ˢ D i)) < (finrank ℝ F : ℕ) := fun x i => by
    refine (Port.dimH_image_le_of_contDiffAt fun p hp => ?_).trans_lt ?_
    · exact contDiffAt_const.add (contDiffAt_fst.smul
        (((hg i p.2 hp.2).comp p contDiffAt_snd).sub contDiffAt_const))
    · rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
      exact_mod_cast hdim
  have hnone : ∀ x ∉ s, ∀ z ∉ ⋃ i, cone x i '' (univ ×ˢ D i), JoinedIn sᶜ x z := by
    intro x hx z hz
    refine JoinedIn.of_segment_subset fun y hy hys => ?_
    rw [segment_eq_image'] at hy
    obtain ⟨t, -, rfl⟩ := hy
    obtain ⟨i, r, hr, he⟩ := mem_iUnion.1 (hs hys)
    by_cases ht : t = 0
    · exact hx (by simpa [ht] using hys)
    · exact hz (mem_iUnion.2 ⟨i, (t⁻¹, r), ⟨mem_univ _, hr⟩, by simp [cone, he, smul_smul, ht]⟩)
  have hdense : ∀ x y : F, (⋃ i, cone x i '' (univ ×ˢ D i) ∪ cone y i '' (univ ×ˢ D i))ᶜ.Nonempty :=
    fun x y => (Port.dense_compl_iUnion_of_dimH_lt fun i => by
      rw [dimH_union]
      exact max_lt (hcone x i) (hcone y i)).nonempty
  obtain ⟨x₀, hx₀⟩ : sᶜ.Nonempty := by
    refine Nonempty.mono (compl_subset_compl.2 hs)
      (Port.dense_compl_iUnion_of_dimH_lt (s := fun i => g i '' D i) fun i => ?_).nonempty
    refine (Port.dimH_image_le_of_contDiffAt (hg i)).trans_lt ?_
    rw [Complex.finrank_real_complex]
    exact_mod_cast lt_of_le_of_lt (by norm_num : 2 ≤ 3) hdim
  refine ⟨x₀, hx₀, fun {y} hy => ?_⟩
  obtain ⟨z, hz⟩ := hdense x₀ y
  rw [iUnion_union_distrib, compl_union] at hz
  exact (hnone x₀ hx₀ z hz.1).trans (hnone y hy z hz.2).symm

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ EM H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] {u : ι → ℂ → M} {O : ι → Set ℂ} {T : Set M}

/-- Small balls about interior points stay connected off the surfaces. -/
theorem exists_simplyConnected_nhd_diff_surfaces (hdim : 3 < finrank ℝ EM)
    (hO : ∀ i, IsOpen (O i)) (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) J ∞ (u i) (O i))
    (hT : T ⊆ ⋃ i, u i '' O i) {x : M} (hx : J.IsInteriorPoint x) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ B ⊆ V, IsOpen B ∧ x ∈ B ∧ IsSimplyConnected B ∧ IsPathConnected (B \ T) := by
  obtain ⟨e, hxe, -, heV, het, hes, hes', -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := J)
      (toEuclidean : EM ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ EM))).symm hx hV
  have hsymm : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding (by simp [het])
  have hsrc : range e.symm = e.source := by
    rw [← image_univ, ← het]
    exact e.symm_image_target_eq_source
  refine ⟨e.source, heV, e.open_source, hxe, ?_, ?_⟩
  · rw [← hsrc, ← image_univ, hsymm.isEmbedding.isSimplyConnected_image]
    have : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin (finrank ℝ EM)))) :=
      convex_univ.contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  · have h := isPathConnected_compl_of_surfaces (s := e.symm ⁻¹' T) (by simpa using hdim)
      (g := fun i => e ∘ u i) (D := fun i => O i ∩ u i ⁻¹' e.source) (fun i r hr => ?_)
      fun v hv => ?_
    · have h' := h.image hsymm.continuous
      rwa [← preimage_compl, image_preimage_eq_inter_range, hsrc, inter_comm, ← sdiff_eq] at h'
    · refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.of_le ?_ (by simp : (1 : ℕ∞ω) ≤ ∞))
      exact ((hes _ hr.2).contMDiffAt (e.open_source.mem_nhds hr.2)).comp r
        ((hu i r hr.1).contMDiffAt ((hO i).mem_nhds hr.1))
    · obtain ⟨i, r, hr, he⟩ := mem_iUnion.1 (hT hv)
      have hvs : e.symm v ∈ e.source := hsrc ▸ mem_range_self v
      exact mem_iUnion.2 ⟨i, r, ⟨hr, by simpa [he] using hvs⟩,
        by simp [he, e.right_inv (het.symm ▸ mem_univ v)]⟩

/-- **Paths are pushed off surfaces**: in an open set of interior points a path with ends off a
closed set covered by countably many surfaces is homotopic rel ends to one off it. -/
theorem exists_homotopic_off_surfaces (hdim : 3 < finrank ℝ EM)
    (hO : ∀ i, IsOpen (O i)) (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) J ∞ (u i) (O i))
    (hTc : IsClosed T) (hT : T ⊆ ⋃ i, u i '' O i) {C : Set M} (hC : IsOpen C)
    (hint : ∀ x ∈ C, J.IsInteriorPoint x) {a b : C} (ha : (a : M) ∉ T) (hb : (b : M) ∉ T)
    (P : Path a b) : ∃ Q : Path a b, (∀ t, (Q t : M) ∉ T) ∧ P.Homotopic Q := by
  refine exists_homotopic_forall_notMem (S := (Subtype.val : C → M) ⁻¹' T)
    (hTc.preimage continuous_subtype_val) (fun x _ V hV => ?_) ha hb P
  obtain ⟨B, hBV, hB, hxB, hsc, hpc⟩ := exists_simplyConnected_nhd_diff_surfaces hdim hO hu hT
    (hint x x.2) (hC.isOpenMap_subtype_val.image_mem_nhds hV)
  have hBC : B ⊆ C := hBV.trans (Subtype.coe_image_subset _ _)
  have himg : ∀ A : Set M, A ⊆ C → Subtype.val '' ((Subtype.val : C → M) ⁻¹' A) = A :=
    fun A hA => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hA]
  refine ⟨Subtype.val ⁻¹' B, fun y hy => ?_, hB.preimage continuous_subtype_val, hxB, ?_, ?_⟩
  · obtain ⟨y', hy', he⟩ := hBV hy
    exact Subtype.ext he ▸ hy'
  · rwa [← IsEmbedding.subtypeVal.isSimplyConnected_image, himg B hBC]
  · rw [IsEmbedding.subtypeVal.isInducing.isPathConnected_iff, ← preimage_sdiff,
      himg _ (sdiff_subset.trans hBC)]
    exact hpc

/-- **Surfaces do not disconnect.** -/
theorem isPathConnected_diff_surfaces (hdim : 3 < finrank ℝ EM)
    (hO : ∀ i, IsOpen (O i)) (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) J ∞ (u i) (O i))
    (hTc : IsClosed T) (hT : T ⊆ ⋃ i, u i '' O i) {C : Set M} (hC : IsOpen C)
    (hint : ∀ x ∈ C, J.IsInteriorPoint x) (hCc : IsPathConnected C) :
    IsPathConnected (C \ T) := by
  obtain ⟨x₀, hx₀⟩ := hCc.nonempty
  obtain ⟨B, hBC, -, -, -, hpc⟩ := exists_simplyConnected_nhd_diff_surfaces hdim hO hu hT
    (hint x₀ hx₀) (hC.mem_nhds hx₀)
  refine isPathConnected_iff.2
    ⟨hpc.nonempty.mono (sdiff_subset_sdiff_left hBC), fun x hx y hy => ?_⟩
  obtain ⟨P, hP⟩ := hCc.joinedIn x hx.1 y hy.1
  obtain ⟨Q, hQ, -⟩ := exists_homotopic_off_surfaces hdim hO hu hTc hT hC hint
    (a := ⟨x, hx.1⟩) (b := ⟨y, hy.1⟩) hx.2 hy.2
    ⟨⟨fun t => ⟨P t, hP t⟩, P.continuous.subtype_mk _⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩
  exact ⟨Q.map continuous_subtype_val, fun t => ⟨(Q t).2, hQ t⟩⟩

end DiscEmbedding
