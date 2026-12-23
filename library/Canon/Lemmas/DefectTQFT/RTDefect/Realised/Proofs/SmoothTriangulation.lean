/-
Smooth triangulations of decorated bordisms.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.EmbeddedBoundary
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Orientable
import Canon.Lemmas.InstantonFloer.SurfaceOrientation
import Canon.Lemmas.PL.Proofs.BoundaryHauptvermutung
import Canon.Lemmas.TopManifold.Proofs.SmoothCollar

/-!
# Smooth triangulations of bordisms

The underlying manifold of a decorated bordism of dimension three is smooth, and a `C¹`
triangulation of it is the given one up to a piecewise linear homeomorphism, relative to a given
triangulation of the boundary.

## Main results

* `DefectTQFT.DefectBordism.exists_smoothTriangulation`.
-/

open AbstractSimplicialComplex DefectTQFT.StratifiedComplex FurtherTheory.RTDefect Function Manifold
  Set TopManifold TriangulationB
open Canon (IsTopologicalManifoldWithBoundary exists_triangulation_of_embeddedBoundary
  isPiecewiseAffineOn_continuousAffineMap isPLManifoldSet_of_isTopologicalManifoldWithBoundary
  mem_plBoundary_iff_mem_manifoldBoundary plBoundary)
open scoped Manifold ContDiff

universe u

namespace DefectTQFT.DefectBordism

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- **Smooth triangulations of bordisms.**  If a triangulated smooth surface is the boundary of a
bordism, its triangulation linear there, then the bordism is smooth, the surface has a smooth
collar, and a piecewise linear homeomorphism relative to the boundary carries the complex to a `C¹`
triangulation. -/
theorem exists_smoothTriangulation (W : DefectBordism M N) {F : Type} [TopologicalSpace F]
    [CompactSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {S : TriangulationB F} (hS : TriangulationB.IsOfClass (𝓡 2) 1 S)
    (b : F ≃ₜ boundary 3 W.complex.Space) {r : Fin S.numVertices → ℕ}
    (hb : ∀ (y : S.complex.stdRealization) i, (b (S.toHomeomorph y)).1.1 (r i) = y.1 i) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) W.complex.Space)
      (_ : IsManifold (𝓡∂ 3) ∞ W.complex.Space) (c : EuclideanHalfSpace 1 × F → W.complex.Space)
      (T : TriangulationB W.complex.Space) (θ : W.complex.Space ≃ₜ W.complex.Space)
      (A : Set ((ℕ → ℝ) →ᵃ[ℝ] (Fin T.numVertices → ℝ))),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ Injective c ∧
        (∀ y, c (halfLineMk 0, y) = b y) ∧ TriangulationB.IsOfClass (𝓡∂ 3) 1 T ∧
        (∀ y, θ (b y) = b y) ∧ A.Finite ∧
        ∀ z, ∃ a ∈ A, (T.toHomeomorph.symm (θ z)).1 = a z.1 := by
  classical
  have hW := W.isTopologicalManifold three_pos
  obtain ⟨cs, im, c, hc, hci, hc0⟩ := hW.exists_smoothStructure_collar b
  let j : F → W.complex.Space := fun y => c (halfLineMk 0, y)
  have hjb : range j = (𝓡∂ 3).boundary W.complex.Space := by
    rw [← boundary_eq_modelBoundary, show j = Subtype.val ∘ b from funext hc0, range_comp,
      b.surjective.range_eq, image_univ, Subtype.range_coe]
  obtain ⟨T, e, hT, -, hTf, hTe⟩ := exists_triangulation_of_embeddedBoundary hS
    (hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) (j := j)
    (fun y y' h => (Prod.mk.inj (hci h)).2) (BordismB.injective_mfderiv_comp_prodMk_zero hc) hjb
  obtain ⟨m, K, v, φ, hv, hV, hK, hφ⟩ := exists_spaceComplex W.complex
  let A : Canon.Triangulation W.complex.Space := ⟨m, K, φ.symm⟩
  let B : Canon.Triangulation W.complex.Space := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  have hA : A.geometricComplex.space = K.stdRealization := A.space_geometricComplex
  have hB : B.geometricComplex.space = T.complex.stdRealization := B.space_geometricComplex
  let α : W.complex.Space ≃ₜ A.geometricComplex.space := φ.trans (.setCongr hA.symm)
  let β : W.complex.Space ≃ₜ B.geometricComplex.space :=
    T.toHomeomorph.symm.trans (.setCongr hB.symm)
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary A.finite_faces_geometricComplex
    (IsTopologicalManifoldWithBoundary.of_homeomorph (n := 3)
      ⟨inferInstance, inferInstance, hW.exists_halfSpace_chart⟩ α)
  -- the boundary
  have hα : ∀ x, (α x).1 ∈ plBoundary 3 A.geometricComplex.space ↔
      x ∈ boundary 3 W.complex.Space := fun x => by
    rw [mem_plBoundary_iff_mem_manifoldBoundary hX]
    refine ⟨fun h => by_contra fun hx => h ?_, ?_⟩
    · obtain ⟨e', he'⟩ := W.exists_chart (W.boundary_eq_ends ▸ hx)
      exact ⟨α.symm.transOpenPartialHomeomorph e', by simpa⟩
    · rintro h ⟨e', he'⟩
      exact notMem_boundary_of_mem_source (α.transOpenPartialHomeomorph e') (by simpa) h
  have hr : ∀ i, ∃ k, v k = r i := fun i => by
    let z := (b (S.toHomeomorph (S.complex.vertex i))).1
    have h : r i ∈ W.complex.support z.1 := (ne_zero_iff_mem_support z _).1 (by
      rw [hb]
      simp [AbstractSimplicialComplex.vertex])
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hV.ge (Finset.mem_of_mem_filter _ h))
    exact ⟨k, hk⟩
  choose u hu using hr
  let f : (Fin m → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) := .pi fun k =>
    if h : ∃ i, e i = k then .proj (u h.choose) else 0
  have hfg : ∀ z ∈ boundary 3 W.complex.Space, (β z).1 = f (α z).1 := fun z hz => by
    obtain ⟨y, hy⟩ := b.surjective ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := S.toHomeomorph.surjective y
    replace hy := congrArg Subtype.val hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
    have hy' : extend e y.1 0 ∈ T.complex.stdRealization := mem_iUnion₂.2 ⟨_, (hTf t).2 ht,
      (Finset.map_eq_image e t).symm ▸ extend_mem_closedFace e.injective hyt⟩
    have h := hTe y ⟨_, hy'⟩ fun i => e.injective.extend_apply _ _ _
    rw [show j _ = z from (hc0 _).trans hy] at h
    have h' : (β z).1 = extend e y.1 0 :=
      congrArg Subtype.val (T.toHomeomorph.symm_apply_eq.2 h.symm)
    rw [h']
    ext k
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      have hf : f (α z).1 (e i) = (α z).1 (u i) := by
        have h : ∃ i', e i' = e i := ⟨i, rfl⟩
        simp only [f, ContinuousLinearMap.coe_pi', dif_pos h]
        rw [e.injective h.choose_spec]
        rfl
      rw [e.injective.extend_apply, hf, ← hb y i, hy, ← hu]
      exact (hφ z (u i)).symm
    · rw [extend_apply' _ _ _ hk]
      simp [f, hk]
  obtain ⟨μ⟩ := InstantonFloer.nonempty_rOrientation_of_homeomorph (α.symm.subtype fun x =>
    not_congr (mem_boundary_iff_of_isOpenEmbedding α.symm.isOpenEmbedding x).symm)
      (W.nonempty_rOrientation (by norm_num))
  obtain ⟨q, hq, hqf⟩ := PL.exists_bijOn_eqOn_plBoundary A.finite_faces_geometricComplex
    B.finite_faces_geometricComplex hX μ (α.symm.trans β) (f := f)
    (isPiecewiseAffineOn_continuousAffineMap f.toContinuousAffineMap _) fun x hx => by
      obtain ⟨z, rfl⟩ := α.surjective x
      rw [Homeomorph.trans_apply, α.symm_apply_apply]
      exact hfg z ((hα z).1 hx)
  have hqc : Continuous hq.bijOn.equiv := hq.isPiecewiseAffineOn.1.domRestrict.subtype_mk _
  have hc' : CompactSpace A.geometricComplex.space := α.compactSpace
  let θ : W.complex.Space ≃ₜ W.complex.Space := α.trans ((hqc.homeoOfEquivCompactToT2).trans β.symm)
  have hθ : ∀ z, (β (θ z)).1 = q (α z).1 := fun z => congrArg Subtype.val (β.apply_symm_apply _)
  obtain ⟨G, hG, hqG⟩ := hq.isPiecewiseAffineOn.exists_finite_selection
    (isCompact_iff_compactSpace.2 hc')
  refine ⟨cs, im, c, T, θ, (fun a => a.toAffineMap.comp (LinearMap.funLeft ℝ ℝ v).toAffineMap) '' G,
    hc, hci, hc0, hT, fun y => β.injective (Subtype.ext ?_), hG.image _, fun z => ?_⟩
  · rw [hθ, hfg _ (b y).2]
    exact hqf ((hα _).2 (b y).2)
  · obtain ⟨a, ha, h⟩ := hqG _ (α z).2
    refine ⟨_, mem_image_of_mem _ ha, (hθ z).trans (h.trans (congrArg a (funext fun i => ?_)))⟩
    exact hφ z i

end DefectTQFT.DefectBordism
