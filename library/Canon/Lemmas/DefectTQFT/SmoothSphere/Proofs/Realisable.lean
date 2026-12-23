/-
Every decorated sphere triangulates a smooth sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Signs
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Supplements.RTDefect.Crossings
import Canon.Lemmas.Supplements.RTDefect.Realisable
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Lemmas.FurtherNotions.RTDefect.VertexTriangles
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Extension

/-!
# Decorated spheres triangulate smooth spheres

The complex of a decorated sphere triangulates a smooth oriented sphere, with its own orientations
of the triangles.

Route: a triangulated sphere is the boundary of a ball, which has a smooth structure in which the
triangles are smooth.  In an oriented surface the triangles of a decorated sphere have their own
signs or all the opposite ones.

## Main results

* `DefectTQFT.RTDefect.exists_isOfClass_of_sphere`: smooth structures for triangulated spheres.
* `DefectTQFT.RTDefect.isRealisable_of_isDefectSphere`: decorated spheres.
-/

open Finset DefectTQFT.StratifiedComplex FurtherTheory.RTDefect FurtherNotions.RTDefect
open scoped Manifold ContDiff

universe u

namespace DefectTQFT.RTDefect

open ShortProofs.TuraevViroExtended in
/-- A triangulated sphere has a smooth structure in which the triangulation is of class `C¹`. -/
theorem exists_isOfClass_of_sphere {Y : Type} [TopologicalSpace Y] (TY : TriangulationB Y)
    (f : Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (M : BordismB.ClosedOrientedManifold 2) (e : Y ≃ₜ M.carrier),
      (TriangulationB.ofHomeomorph TY.complex (TY.toHomeomorph.trans e)).IsOfClass (𝓡 2) 1 := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hX : TopManifold.IsTopologicalManifold 3 B := TopManifold.isTopologicalManifold_closedBall
  have hj : Topology.IsEmbedding (Set.inclusion Metric.sphere_subset_closedBall ∘ f) :=
    (Topology.IsEmbedding.inclusion Metric.sphere_subset_closedBall).comp f.isEmbedding
  have hjb : Set.range (Set.inclusion Metric.sphere_subset_closedBall ∘ f) =
      Canon.manifoldBoundary 3 B := by
    rw [f.surjective.range_comp, Set.range_inclusion, ← hX.boundary_eq_other,
      TopManifold.boundary_closedBall]
    simp
  let e₁ : Y ≃ₜ Canon.manifoldBoundary 3 B := hj.toHomeomorph.trans (Homeomorph.setCongr hjb)
  obtain ⟨cs, hcs, hH⟩ := exists_smoothStructure_boundary hX
    (TriangulationB.ofHomeomorph TY.complex (TY.toHomeomorph.trans e₁))
  let := cs
  let e : Y ≃ₜ (𝓡∂ 3).boundary B :=
    e₁.trans (Homeomorph.setCongr Canon.manifoldBoundary_eq_boundary)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary B) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 B
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary B) := Manifold.BoundaryChart.isManifold_boundary 3 B
  have : CompactSpace ((𝓡∂ 3).boundary B) := (f.symm.trans e).compactSpace
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace ((𝓡∂ 3).boundary B) :=
    (e.symm.trans f).toHomotopyEquiv.simplyConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary B)
  obtain ⟨o⟩ := Manifold.nonempty_orientation_of_simplyConnectedSpace (I := 𝓡 2)
    (S := (𝓡∂ 3).boundary B)
  exact ⟨{ carrier := (𝓡∂ 3).boundary B, orientation := o }, e, isOfClass_boundary
    (TriangulationB.ofHomeomorph TY.complex (TY.toHomeomorph.trans e)) hH⟩

section Signs

variable {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
  {M : BordismB.ClosedOrientedManifold 2} {T : TriangulationB M.carrier}
  {v : Fin T.numVertices → ℕ} {i j k : Fin T.numVertices} {δ : ℤˣ}

/-- The vertices of a triangle of the complex span a triangle of the surface. -/
theorem isTriangle_of_isTri (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ S.faces)
    (h : IsTri S δ (v i) (v j) (v k)) : T.IsTriangle i j k := by
  obtain ⟨hn, hs, -⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  exact ⟨fun h => hn.1.1 (h ▸ rfl), fun h => hn.1.2 (h ▸ rfl), fun h => hn.2.1 (h ▸ rfl),
    (hf _).2 (by simpa only [image_insert, image_singleton] using hs)⟩

/-- In an oriented surface the triangles of a decorated sphere have their own signs or all the
opposite ones. -/
theorem exists_hasSimplexSign_of_isTri (hS : IsDefectSphere D.adjacency (i := 0) S)
    (hT : T.IsOfClass (𝓡 2) 1) (hv : Function.Injective v)
    (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ S.faces) (hr : ∀ x ∈ S.vertices, ∃ i, v i = x) :
    ∃ κ, ∀ i j k, IsTri S 1 (v i) (v j) (v k) → HasSimplexSign T M.orientation ![i, j, k] κ := by
  -- the triangles at a vertex
  have key {i : Fin T.numVertices} (hi : v i ∈ S.vertices) : ∃ κ, ∀ j k,
      IsTri S 1 (v i) (v j) (v k) → HasSimplexSign T M.orientation ![i, j, k] κ := by
    obtain ⟨C⟩ := nonempty_cyclicOrder hS hi
    choose n hn using fun l => hr (C.vertex l) (mem_vertices_of_mem (C.triangle l).1 (by simp))
    have ht (l : ℕ) : IsTri S 1 (v i) (v (n l)) (v (n (l + 1))) := by
      rw [hn, hn]
      exact isTri_vertex C l
    obtain ⟨κ, hκ⟩ := exists_hasSimplexSign hT (isTriangle_of_isTri hf (ht 0)) (o := M.orientation)
    have h (l : ℕ) : HasSimplexSign T M.orientation ![i, n l, n (l + 1)] κ := by
      induction l with
      | zero => exact hκ
      | succ l ih =>
        have h := ih.swap.opposite hT (isTriangle_of_isTri hf (ht l).swap)
          (isTriangle_of_isTri hf (ht (l + 1))) fun h => Supplements.vertex_ne_add_two C l
            ((hn l).symm.trans ((congrArg v h).trans (hn _)))
        rwa [neg_neg] at h
    refine ⟨κ, fun j k hjk => ?_⟩
    obtain ⟨l, hl⟩ := exists_vertex_eq C (u := v j) (mem_faces_link.2
      ⟨by simpa using fun e => (isTriangle_of_isTri hf hjk).ne_ab (hv e), by simp,
        S.isSome_of_subset hjk.2.1 (by simp [insert_subset_iff]) (by simp)⟩)
    obtain rfl := hv ((hn _).trans hl)
    obtain rfl := hv (((hn (l + 1)) ▸ hjk : IsTri S 1 _ _ _).eq_vertex.trans (hn _).symm)
    exact h _
  rcases S.vertices.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨1, fun i j k h => (h0.le (mem_vertices_of_mem h.2.1 (mem_insert_self _ _))).elim⟩
  obtain ⟨i₀, rfl⟩ := hr x₀ hx₀
  obtain ⟨κ, hκ⟩ := key hx₀
  refine ⟨κ, fun i j k h => mem_of_adjacent (preconnectedSpace hS) (O := {x | ∀ i, v i = x → ∀ j k,
    IsTri S 1 (v i) (v j) (v k) → HasSimplexSign T M.orientation ![i, j, k] κ}) hx₀
    (fun i' h' => hv h' ▸ hκ) ?_ (mem_vertices_of_mem h.2.1 (mem_insert_self _ _)) i rfl j k h⟩
  rintro a _ hab ha i rfl
  rcases eq_or_ne (v i) a with rfl | hne
  · exact ha i rfl
  have hi : v i ∈ S.vertices := mem_vertices_of_mem hab (by simp)
  obtain ⟨κ', hκ'⟩ := key hi
  obtain ⟨C⟩ := nonempty_cyclicOrder hS hi
  obtain ⟨l, rfl⟩ := exists_vertex_eq C (u := a)
    (mem_faces_link.2 ⟨by simpa using hne, by simp, pair_comm a (v i) ▸ hab⟩)
  have ht := isTri_vertex C (l + 1)
  obtain ⟨j, hj⟩ := hr (C.vertex (l + 1)) (mem_vertices_of_mem ht.2.1 (by simp))
  obtain ⟨k, hk⟩ := hr (C.vertex (l + 1 + 1)) (mem_vertices_of_mem ht.2.1 (by simp))
  rw [← hj, ← hk] at ht
  have h := hasSimplexSign_inj hT (isTriangle_of_isTri hf ht.rotate.rotate)
    ((hκ' j k ht).rotate hT (isTriangle_of_isTri hf ht)) (ha j hj k i ht.rotate.rotate)
  exact h ▸ hκ'

end Signs

/-- **Decorated spheres triangulate smooth spheres.** -/
theorem isRealisable_of_isDefectSphere {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
    (hS : IsDefectSphere D.adjacency (i := 0) S) : Supplements.IsRealisable S := by
  obtain ⟨m, K, v, φ, hv, hV, hK, -⟩ := exists_spaceComplex S
  obtain ⟨f⟩ := FurtherNotions.DefectData.nonempty_homeomorph_sphere hS
  obtain ⟨M, e, hT⟩ := exists_isOfClass_of_sphere (TriangulationB.ofHomeomorph K φ.symm) f
  set T := TriangulationB.ofHomeomorph K (φ.symm.trans e)
  have hr (t : Finset ℕ) (ht : t ∈ S.faces) : (t : Set ℕ) ⊆ Set.range v := fun x hx => by
    have h := hV.ge (subset_vertexFinset ht hx)
    simpa using h
  obtain ⟨κ, hκ⟩ := exists_hasSimplexSign_of_isTri (M := M) (T := T) (v := v) hS hT hv.injective hK
    fun x hx => hr {x} hx (by simp)
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 2) M.carrier, ∀ i j k,
      IsTri S 1 (v i) (v j) (v k) → HasSimplexSign T o ![i, j, k] 1 := by
    rcases Int.units_eq_one_or κ with rfl | rfl
    · exact ⟨_, hκ⟩
    · exact ⟨-M.orientation, fun i j k h => by simpa [HasSimplexSign] using hκ i j k h⟩
  obtain ⟨L, hL⟩ := Published2.ExtendedSurface.exists_isLagrangianB { M with orientation := o }
  refine ⟨⟨_, L, hL⟩, T, v, hT, hv.injective, hK, hr, fun a ha hs => ?_⟩
  have hs := (hK _).1 hs
  rw [image_image] at hs
  obtain ⟨i, j, k, rfl⟩ : ∃ i j k, a = ![i, j, k] :=
    ⟨a 0, a 1, a 2, funext fun x => by fin_cases x <;> rfl⟩
  have hij : v i < v j := ha (a := 0) (b := 1) (by decide)
  have hjk : v j < v k := ha (a := 1) (b := 2) (by decide)
  have he : univ.image (v ∘ ![i, j, k]) = {v i, v j, v k} := by
    rw [← image_image, image_vecCons_three, image_insert, image_insert, image_singleton]
  rw [he] at hs ⊢
  have ht : IsTri S (S.orient {v i, v j, v k}) (v i) (v j) (v k) :=
    ⟨by simp [hij.ne, hjk.ne, (hij.trans hjk).ne], hs, by
      simp [shuffleSign_singleton_right, filter_singleton, filter_insert, hij.not_gt, hjk.not_gt,
        (hij.trans hjk).not_gt]⟩
  rcases Int.units_eq_one_or (S.orient {v i, v j, v k}) with h | h <;> rw [h] at ht ⊢
  · exact ho i j k ht
  · exact (ho i k j ht.swap).swap

end DefectTQFT.RTDefect
