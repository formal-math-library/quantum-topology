import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.Realization
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Triangulation.Realisation
import Canon.Triangulation.Basic

/-!
# Closed manifolds of class `C¹` have triangulations of class `C¹`

A complex of class `C¹` on a closed manifold, read on the coordinate simplices, is a triangulation
of class `C¹`. So every closed manifold of class `C¹` has one: no smooth structure is needed.

## Main results

* `LatticeConjectures.exists_isOfClass_one`
-/

open Set AbstractSimplicialComplex
open scoped Manifold ContDiff

namespace LatticeConjectures

open TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- A triangulation that is a complex of class `C¹` read on the coordinate simplices is of class
`C¹`. -/
theorem isOfClass_one_of_isC1ComplexIn [IsManifold I 1 M] {m : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {h : (Fin m → ℝ) → M}
    (hh : IsC1ComplexIn I K h) {T : TriangulationB M}
    {ι : Fin T.numVertices ↪ (Fin m → ℝ)}
    (hfaces : ∀ s, s ∈ T.complex.faces → s.map ι ∈ K.faces)
    (hT : ∀ x : T.complex.stdRealization,
      T.toHomeomorph x = h (∑ i, (x : Fin T.numVertices → ℝ) i • ι i)) :
    T.IsOfClass I 1 := by
  classical
  let F : (Fin T.numVertices → ℝ) →L[ℝ] (Fin m → ℝ) :=
    (Fintype.linearCombination ℝ ι).toContinuousLinearMap
  have hF : ∀ x, F x = ∑ i, x i • ι i := fun x => Fintype.linearCombination_apply ..
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, O, hO, hsO, hg, heq, hinj⟩ := hh.smooth _ (hfaces s hs)
  have hmem : ∀ x ∈ closedFace s, F x ∈ convexHull ℝ ((s.map ι : Finset _) : Set (Fin m → ℝ)) := by
    intro x hx
    rw [hF, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hx.2 i hi, zero_smul]]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1.1 i)
      ((Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2 i hi).trans hx.1.2)
      fun i hi => subset_convexHull ℝ _ (Finset.mem_map_of_mem ι hi)
  have hgF : ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I 1 (g ∘ F) (F ⁻¹' O) :=
    hg.comp F.contMDiff.contMDiffOn fun _ h => h
  refine ⟨g ∘ F, fun x hx => ?_, (hgF.of_le (by simp)).mono fun x hx => hsO (hmem x hx),
    fun y hy L hL v hv hv0 hLv => ?_⟩
  · rw [hT, Function.comp_apply, hF, ← heq (hF _ ▸ hmem _ hx)]
  have hgd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) I g (F y) :=
    (hg.contMDiffAt (hO.mem_nhds (hsO (hmem y hy)))).mdifferentiableAt (by simp)
  -- the differential within the simplex agrees with that of the composition on its directions
  have hL' : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I (g ∘ F) (closedFace s) y
      ((mfderiv 𝓘(ℝ, Fin m → ℝ) I g (F y)).comp F) :=
    (hgd.hasMFDerivAt.comp y F.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
  have h1 := hL.2
  have h2 := hL'.2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    id_eq, preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2
  have hdir : ∀ z ∈ closedFace s,
      L (z - y) = mfderiv 𝓘(ℝ, Fin m → ℝ) I g (F y) (F (z - y)) := fun z hz => by
    have hseg : z - y ∈ tangentConeAt ℝ (closedFace s) y :=
      mem_tangentConeAt_of_segment_subset ((convex_closedFace s).segment_subset hy hz)
    let L₁ : (Fin T.numVertices → ℝ) →L[ℝ] E := L
    let L₂ : (Fin T.numVertices → ℝ) →L[ℝ] E := (mfderiv 𝓘(ℝ, Fin m → ℝ) I g (F y)).comp F
    have h1' : HasFDerivWithinAt
        (writtenInExtChartAt 𝓘(ℝ, Fin T.numVertices → ℝ) I y (g ∘ F)) L₁ (closedFace s) y := h1
    have h2' : HasFDerivWithinAt
        (writtenInExtChartAt 𝓘(ℝ, Fin T.numVertices → ℝ) I y (g ∘ F)) L₂ (closedFace s) y := h2
    exact h1'.unique_on h2' hseg
  have hsum : v = ∑ i ∈ s, v i • (Pi.single i 1 - y) := by
    funext l
    have h0 : ∑ i ∈ s, v i = 0 :=
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi).trans hv0
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hl
    · rfl
    · exact hv l hl
  have hagree : ∀ A B : (Fin T.numVertices → ℝ) →L[ℝ] E,
      (∀ z ∈ closedFace s, A (z - y) = B (z - y)) → A v = B v := fun A B hAB => by
    rw [hsum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [map_smul, map_smul, hAB _ (single_mem_closedFace hi)]
  have hFv : mfderiv 𝓘(ℝ, Fin m → ℝ) I g (F y) (F v) = 0 :=
    (hagree L ((mfderiv 𝓘(ℝ, Fin m → ℝ) I g (F y)).comp F) hdir).symm.trans hLv
  have hspan : F v ∈ vectorSpan ℝ ((s.map ι : Finset _) : Set (Fin m → ℝ)) := by
    obtain ⟨b, hb⟩ := (T.complex.isRelLowerSet_faces hs).1
    have hFs : F v = ∑ i ∈ s, v i • (ι i -ᵥ ι b) := by
      simp only [hF, vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi, hv0, zero_smul, sub_zero]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
        rw [hv i hi, zero_smul]).symm
    rw [hFs]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ (Finset.mem_map_of_mem ι hi) (Finset.mem_map_of_mem ι hb))
  have h0 := hinj (F y) (hmem y hy) (F v) hspan hFv
  funext l
  by_cases hl : l ∈ s
  swap
  · exact hv l hl
  let w : (Fin m → ℝ) → ℝ := Function.extend ι v 0
  have hw : ∀ i, w (ι i) = v i := ι.injective.extend_apply _ _
  have := (K.indep (hfaces s hs)).eq_zero_of_sum_eq_zero_subtype (w := w)
    (by simpa only [Finset.sum_map, hw] using
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi).trans hv0)
    (by
      rw [hF] at h0
      simpa only [Finset.sum_map, hw] using (Finset.sum_subset (Finset.subset_univ s)
        fun i _ hi => by rw [hv i hi, zero_smul]).trans h0)
    (ι l) (Finset.mem_map_of_mem ι hl)
  rwa [hw] at this

/-- A closed manifold of class `C¹` has a triangulation of class `C¹`. -/
theorem exists_isOfClass_one [T2Space M] [CompactSpace M] [IsManifold I 1 M]
    [BoundarylessManifold I M] : ∃ T : TriangulationB M, T.IsOfClass I 1 := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · let C : AbstractSimplicialComplex (Fin 0) :=
      { faces := ∅
        isRelLowerSet_faces := fun _ h => h.elim
        singleton_mem := fun v => v.elim0 }
    have : IsEmpty C.stdRealization := ⟨fun x => by
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.1 x.2
      exact ht⟩
    exact ⟨ofHomeomorph C (Homeomorph.empty), le_rfl, fun s hs => hs.elim⟩
  obtain ⟨m, K, h, T, ι, hh, hfaces, hT⟩ := exists_isC1ComplexIn_triangulation I (M := M)
  exact ⟨ofHomeomorph T.complex T.homeo, isOfClass_one_of_isC1ComplexIn hh
    (T := ofHomeomorph T.complex T.homeo) (fun s hs => (hfaces s).1 hs) hT⟩

end LatticeConjectures
