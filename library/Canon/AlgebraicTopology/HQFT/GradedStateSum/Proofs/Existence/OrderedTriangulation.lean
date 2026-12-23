/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.C1Maps
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.SmoothSubdivision

/-!
# Triangulations by complexes with some vertices numbered first

A finite complex mapped bijectively onto a manifold, of class `C¹` on each face, is read on the
coordinate simplices as a triangulation of class `C¹`, with given vertices first and in a given
order.

## Main results

* `Canon.exists_triangulationB_of_complex`
-/

open Set Filter Geometry AbstractSimplicialComplex
open scoped Manifold Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A direction of a unit simplex. -/
theorem mem_vectorSpan_map_unitVertex {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {v : Fin n → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hv0 : ∑ i, v i = 0) :
    v ∈ vectorSpan ℝ ((s.map unitVertex : Finset _) : Set (Fin n → ℝ)) := by
  classical
  obtain ⟨b, hb⟩ := hs
  have h : v = ∑ i ∈ s, v i • ((unitVertex i : Fin n → ℝ) -ᵥ unitVertex b) := by
    have h0 : ∑ i ∈ s, v i = 0 :=
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi).trans hv0
    rw [Finset.sum_congr rfl fun i _ => (by rw [vsub_eq_sub, smul_sub] :
      v i • ((unitVertex i : Fin n → ℝ) -ᵥ unitVertex b) =
        v i • (unitVertex i : Fin n → ℝ) - v i • unitVertex b), Finset.sum_sub_distrib,
      ← Finset.sum_smul, h0, zero_smul, sub_zero]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitVertex_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq]
    split_ifs with hl
    · rfl
    · exact hv l hl
  rw [h]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (vsub_mem_vectorSpan ℝ (Finset.mem_map_of_mem _ hi) (Finset.mem_map_of_mem _ hb))

/-- A finite complex mapped bijectively onto a compact manifold and of class `C¹` on each face
is a triangulation of class `C¹` on the coordinate simplices, with given vertices first in their
order. -/
theorem exists_triangulationB_of_complex [IsManifold I 1 M] [T2Space M] [CompactSpace M]
    [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {h : E → M}
    (hinj : InjOn h K.space) (himg : h '' K.space = univ) (hreg : ∀ s ∈ K.faces, IsC1On I h s)
    {N : ℕ} (ι₀ : Fin N ↪ E) (hι₀ : ∀ a, {ι₀ a} ∈ K.faces) :
    ∃ (T : TriangulationB M) (ι : Fin T.numVertices ↪ E) (j : Fin N ↪ Fin T.numVertices),
      T.IsOfClass I 1 ∧ (∀ a b, a < b → j a < j b) ∧ (∀ a, ι (j a) = ι₀ a) ∧
        (∀ s, s ∈ T.faces ↔ s.map ι ∈ K.faces) ∧
        ∀ x : T.complex.stdRealization,
          T.toHomeomorph x = h (∑ i, (x : Fin T.numVertices → ℝ) i • ι i) := by
  classical
  obtain ⟨n, C, ι, e, hC, he⟩ := exists_realization_homeomorph hK
  -- the given vertices among all
  have hp : ∀ a, ∃ i, ι i = ι₀ a := fun a => by
    have hx : ι₀ a ∈ K.space :=
      K.convexHull_subset_space (hι₀ a) (by simp)
    obtain ⟨y, hy⟩ := e.surjective ⟨ι₀ a, hx⟩
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    obtain ⟨i, hi, hi0⟩ : ∃ i ∈ s, (y : Fin n → ℝ) i ≠ 0 := by
      by_contra! h0
      have := hys.1.2
      rw [Finset.sum_eq_zero fun i _ => if hi : i ∈ s then h0 i hi else hys.2 i hi] at this
      exact zero_ne_one this
    refine ⟨i, by_contra fun hne => hi0 ?_⟩
    have hsum : ∑ i ∈ s, (y : Fin n → ℝ) i • ι i = ι₀ a := by
      rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hys.2 i hi, zero_smul],
        ← he, hy]
    have hbary := bary_eq (t := s.map ι) ((hC s).1 hs)
      (w := Function.extend ι (y : Fin n → ℝ) 0) (fun v hv => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
        rw [ι.injective.extend_apply]
        exact hys.1.1 i) (by
        simp only [Finset.sum_map, ι.injective.extend_apply]
        exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hys.2 i hi).trans hys.1.2)
      (ι i)
    have h1 := bary_eq (K := K) (t := {ι₀ a}) (hι₀ a) (w := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (by simp) (ι i)
    rw [Finset.sum_singleton, one_smul, if_neg (by simpa using hne)] at h1
    rw [if_pos (Finset.mem_map_of_mem ι hi), ι.injective.extend_apply] at hbary
    simp only [Finset.sum_map, ι.injective.extend_apply] at hbary
    rw [← hbary, hsum, h1]
  choose p hp using hp
  have hpinj : Function.Injective p := fun a b hab =>
    ι₀.injective (by rw [← hp a, ← hp b, hab])
  let σ : Fin n ≃ Fin (N + Fintype.card {i // i ∉ range p}) :=
    ((Equiv.sumCompl (· ∈ range p)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective p hpinj).symm (Fintype.equivFin _))).trans finSumFinEquiv
  have hσp : ∀ a, σ (p a) = Fin.castAdd _ a := fun a => by
    have h1 : (Equiv.ofInjective p hpinj).symm ⟨p a, mem_range_self a⟩ = a :=
      Equiv.ofInjective_symm_apply hpinj a
    simp [σ, Equiv.sumCompl_symm_apply_of_pos (mem_range_self a), h1]
  let C' : AbstractSimplicialComplex (Fin (N + Fintype.card {i // i ∉ range p})) :=
    { faces := {s | s.map σ.symm.toEmbedding ∈ C.faces}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨Finset.map_nonempty.1 (C.isRelLowerSet_faces hs).1, fun r hrs hr =>
          (C.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hrs) hr.map⟩
      singleton_mem := fun i => by
        show Finset.map _ {i} ∈ C.faces
        rw [Finset.map_singleton]
        exact C.singleton_mem _ }
  have hmem : ∀ x, x ∈ C'.stdRealization ↔ (x ∘ σ : Fin n → ℝ) ∈ geometricRealization C := by
    intro x
    have hf : ∀ s : Finset (Fin n), x ∘ σ ∈ closedSimplex s ↔
        x ∈ closedFace (s.map σ.toEmbedding) := by
      intro s
      constructor
      · rintro ⟨⟨h0, h1⟩, h2⟩
        refine ⟨⟨fun i => by simpa using h0 (σ.symm i), (Equiv.sum_comp σ x).symm.trans h1⟩,
          fun i hi => ?_⟩
        simpa using h2 (σ.symm i) fun h => hi (by simpa using h)
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨⟨fun i => h0 _, (Equiv.sum_comp σ x).trans h1⟩,
          fun i hi => h2 _ (by simpa using hi)⟩
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      refine mem_iUnion₂.2 ⟨s.map σ.symm.toEmbedding, hs, (hf _).2 ?_⟩
      simpa [Finset.map_map] using hxs
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      refine mem_iUnion₂.2 ⟨s.map σ.toEmbedding, ?_, (hf _).1 hxs⟩
      show _ ∈ C.faces
      simpa [Finset.map_map] using hs
  let ψ : C'.stdRealization ≃ₜ geometricRealization C :=
    { toFun := fun x => ⟨(x : _ → ℝ) ∘ σ, (hmem x).1 x.2⟩
      invFun := fun y => ⟨(y : _ → ℝ) ∘ σ.symm, (hmem _).2 (by
        rw [Function.comp_assoc, σ.symm_comp_self, Function.comp_id]
        exact y.2)⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun y => Subtype.ext (funext fun i => by simp)
      continuous_toFun := (continuous_pi fun i =>
        (continuous_apply (σ i)).comp (continuous_subtype_val
          (p := (· ∈ C'.stdRealization)))).subtype_mk _
      continuous_invFun := (continuous_pi fun i =>
        (continuous_apply (σ.symm i)).comp (continuous_subtype_val
          (p := (· ∈ geometricRealization C)))).subtype_mk _ }
  have hcpt : CompactSpace K.space := isCompact_iff_compactSpace.1 (by
    rw [SimplicialComplex.space]
    exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hcont : ContinuousOn h K.space := by
    have := hK.to_subtype
    have hlf : LocallyFinite fun t : K.faces => convexHull ℝ ((t : Finset E) : Set E) :=
      locallyFinite_of_finite _
    refine (hlf.continuousOn_iUnion (fun t => t.1.finite_toSet.isClosed_convexHull ℝ)
      fun t => (hreg t t.2).1.continuousOn).mono fun x hx => ?_
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩
  let G : K.space → M := fun x => h x
  have hG : Continuous G := continuousOn_iff_continuous_domRestrict.1 hcont
  have hbij : Function.Bijective G :=
    ⟨fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy), fun q => by
      obtain ⟨x, hx, rfl⟩ : q ∈ h '' K.space := himg.symm ▸ mem_univ q
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  let φ : K.space ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hG
  let ι' : Fin (N + Fintype.card {i // i ∉ range p}) ↪ E := σ.symm.toEmbedding.trans ι
  have happ : ∀ x : C'.stdRealization,
      (e (ψ x) : E) = ∑ i, (x : _ → ℝ) i • ι' i := fun x => by
    rw [he, ← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => by simp [ψ, ι']
  refine ⟨TriangulationB.ofHomeomorph C' (ψ.trans (e.trans φ)), ι', Fin.castAddEmb _, ⟨le_rfl, fun s hs => ?_⟩,
    fun a b hab => hab, fun a => ?_, fun s => ?_, fun x => congrArg h (happ x)⟩
  · let Fl : (Fin (N + Fintype.card {i // i ∉ range p}) → ℝ) →L[ℝ] E :=
      LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ ι')
    have hFl : ∀ x, Fl x = ∑ i, x i • ι' i := fun x => Fintype.linearCombination_apply ..
    have hs' : s.map ι' ∈ K.faces := by
      rw [← Finset.map_map]
      exact (hC _).1 hs
    have hcl : ∀ x ∈ closedFace s, x ∈ C'.stdRealization := fun x hx => mem_iUnion₂.2 ⟨s, hs, hx⟩
    have hreg' : IsC1On I (h ∘ Fl) (s.map unitVertex) := by
      refine (hreg _ hs').comp_affine Fl.toContinuousAffineMap (fun x hx => ?_) fun x hx y hy h => ?_
      · rw [convexHull_map_unitVertex] at hx
        show Fl x ∈ _
        rw [hFl, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
          rw [hx.2 i hi, zero_smul]]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1.1 i)
          ((Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2 i hi).trans hx.1.2)
          fun i hi => subset_convexHull ℝ _ (Finset.mem_map_of_mem ι' hi)
      · rw [convexHull_map_unitVertex] at hx hy
        have h' : (e (ψ ⟨x, hcl x hx⟩) : E) = e (ψ ⟨y, hcl y hy⟩) := by
          rw [happ, happ, ← hFl, ← hFl]
          exact h
        exact congrArg Subtype.val (ψ.injective (e.injective (Subtype.ext h')))
    have hdom : convexHull ℝ ((s.map unitVertex : Finset _) : Set (Fin _ → ℝ)) = closedFace s :=
      convexHull_map_unitVertex s
    refine ⟨h ∘ Fl, fun y _ => ?_, hdom ▸ hreg'.1, fun y hy L hL v hv hv0 h0 => ?_⟩
    · exact congrArg h ((hFl _).trans (happ y).symm)
    · exact hreg'.2 y (hdom.symm ▸ hy) L (hdom.symm ▸ hL) v
        (mem_vectorSpan_map_unitVertex ((C'.isRelLowerSet_faces hs).1) hv hv0) h0
  · simp [ι', ← hσp a, hp]
  · show s.map σ.symm.toEmbedding ∈ C.faces ↔ _
    rw [hC, Finset.map_map]

end Canon
