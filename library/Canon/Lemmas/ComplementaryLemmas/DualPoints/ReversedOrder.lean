import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.DefectTQFT.Orbifold.Reindex
import Canon.Lemmas.Triangulation.FrameSign

/-!
# The signs of a triangulation for another order of its vertices

The sign of a top simplex compares the order of its vertices with the orientation of the manifold.
So a permutation of the numbers of the vertices multiplies it by the sign of the permutation that it
makes on the vertices of this simplex.

## Main results

* `ComplementaryLemmas.ReversedOrder.sign_reindex`: the signs of the renumbered triangulation.
* `ComplementaryLemmas.ReversedOrder.isOfClass_reindex`: it is of class `C¹` again.
-/

open AbstractSimplicialComplex DefectTQFT Module Set
open scoped Manifold

noncomputable section

universe u

namespace ComplementaryLemmas.ReversedOrder

section Class

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {T : TriangulationB M}

/-- A triangulation of class `C¹` stays of class `C¹` when its vertices are renumbered. -/
theorem isOfClass_reindex (hT : T.IsOfClass I 1) {n : ℕ} (σ : Fin T.numVertices ≃ Fin n) :
    (reindex T σ).IsOfClass I 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_reindex_faces T σ hs
  exact hT.exists_extension_image (f := id) (Diffeomorph.refl I M 1).isLocalDiffeomorph le_rfl
    σ.injective (fun y y' hy => reindex_apply T σ y y' hy) hr

end Class

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d + 1))) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {T : TriangulationB M}

/-- **Another order of the vertices** multiplies the sign of a top simplex by the sign of the
permutation of its vertices. -/
theorem sign_reindex (hT : T.IsOfClass I 1) {o : Manifold.Orientation I M}
    {ε : T.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) {n : ℕ}
    (σ : Fin T.numVertices ≃ Fin n) {ε' : (reindex T σ).Simplex (d + 1) → ℤˣ}
    (hε' : Manifold.IsFundamentalCycle o ((reindex T σ).signedChain ε'))
    {s : T.Simplex (d + 1)} {s' : (reindex T σ).Simplex (d + 1)} (π : Equiv.Perm (Fin (d + 2)))
    (h : ∀ i, s'.vertex (π i) = σ (s.vertex i)) :
    ε' s' = Equiv.Perm.sign π * ε s := by
  rw [← SphereCobordism.toOrientation_ofOrientation o] at hε hε'
  let e : Fin T.numVertices ≃ Fin (reindex T σ).numVertices := σ
  replace h : ∀ i, s'.vertex (π i) = e (s.vertex i) := h
  let P : (Fin T.numVertices → ℝ) →L[ℝ] (Fin (reindex T σ).numVertices → ℝ) :=
    ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (e.symm v)
  have hs : ∀ v ∈ s.1, e v ∈ s'.1 := fun v hv => by
    obtain ⟨i, rfl⟩ : ∃ i, s.vertex i = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    exact h i ▸ Finset.orderEmbOfFin_mem _ _ _
  let x : T.complex.stdRealization := ⟨_, T.complex.map_mem_realization s.vertex s.2.1
    (Finset.orderEmbOfFin_mem _ _) stdSimplex.barycenter⟩
  have hx : (x : Fin T.numVertices → ℝ) ∈ closedFace s.1 :=
    map_mem_closedFace s.vertex (fun j => Finset.orderEmbOfFin_mem _ _ j) _
  have hP : MapsTo P (closedFace s.1) (closedFace s'.1) := fun y hy =>
    ⟨⟨fun v => hy.1.1 _, (Equiv.sum_comp e.symm y).trans hy.1.2⟩, fun v hv => hy.2 _ fun h =>
      hv (e.apply_symm_apply v ▸ hs _ h)⟩
  have hto : ∀ y, (reindex T σ).toHomeomorph ((reindexHomeomorph T σ).symm y) =
      T.toHomeomorph y := fun y =>
    congrArg T.toHomeomorph ((reindexHomeomorph T σ).apply_symm_apply y)
  obtain ⟨G, L, -, -, -, hG, -, hL, -⟩ :=
    (isOfClass_reindex hT σ).exists_chartFun ((reindexHomeomorph T σ).symm x) s'.2.1 (hP hx)
  have h1 := (isOfClass_reindex hT σ).mul_edgeFrameDet_pos _ hε' s' _ (hP hx) hG hL
  have hL' : HasFDerivWithinAt G L (closedFace s'.1) (P x) := hL
  have h2 := hT.mul_edgeFrameDet_pos _ hε s x hx (fun y hy => ?_)
    (hL'.comp (x : Fin T.numVertices → ℝ) P.hasFDerivAt.hasFDerivWithinAt hP)
  · have hv : ∀ v, P (Pi.single v 1) = Pi.single (e v) 1 := fun v => funext fun w => by
      simp [P, Pi.single_apply, e.symm_apply_eq]
    have h3 : TriangulationB.edgeFrameDet (L.comp P) s.vertex =
        TriangulationB.edgeFrameDet L (s'.vertex ∘ π) :=
      congrArg Matrix.det (Matrix.ext fun i k => by
        simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply, map_sub, hv, Function.comp, h])
    rw [h3, TriangulationB.edgeFrameDet_comp_perm] at h2
    rw [hto] at h1
    rcases Int.units_eq_one_or (ε' s') with ha | ha <;>
      rcases Int.units_eq_one_or (ε s) with hb | hb <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hc | hc <;>
      simp only [ha, hb, hc] at h1 h2 ⊢ <;> first | rfl | (exfalso; push_cast at h1 h2; linarith)
  · have h4 := hG ((reindexHomeomorph T σ).symm y) (hP hy)
    rw [hto, hto] at h4
    exact h4

end ComplementaryLemmas.ReversedOrder

end
