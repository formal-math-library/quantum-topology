/-
A tower of cuts over a bounded irreducible manifold.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerExists
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.ExistsTriangulation

/-!
# Towers of cuts over manifolds with boundary

A compact connected orientable irreducible manifold with boundary, all of which is cusp, has a
tower of cuts, given the inputs of the tower induction: it is a polyhedron, and its side model
starts the induction.

## Main results

* `Manifold3.Hyperbolisation.exists_polyhedron_homeomorph`: compact manifolds are polyhedra.
* `Manifold3.Hyperbolisation.exists_hasCutTower_of_inputs`: the tower.
-/

noncomputable section

open Set Topology Manifold3 Geometry
open Geometry.SimplicialComplex (IsCompactPolyhedron)
open Canon.Chartwise (IsCompactSide SpheresBoundBalls)
open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing
open NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

/-- A compact 3-manifold is a polyhedron in a space of finite dimension. -/
theorem exists_polyhedron_homeomorph {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ (n : ℕ) (A : Set (Fin n → ℝ)), IsCompactPolyhedron A ∧ Nonempty (M ≃ₜ A) := by
  obtain ⟨E, _, _, K, -, -, -, ⟨e⟩⟩ := exists_triangulation_proved hM
  have : CompactSpace K.Polyhedron := e.symm.compactSpace
  have hfin : K.faces.Finite :=
    (Geometry.SimplicialComplex.finite_openFace_meet_of_isCompact (K := K) isCompact_univ).subset
      fun r hr => by
        obtain ⟨z, hz⟩ := Canon.openFace_nonempty (K.nonempty_of_mem_faces hr)
        exact ⟨hr, ⟨z, K.convexHull_subset_space hr (Canon.openFace_subset_convexHull r hz)⟩,
          mem_univ _, hz⟩
  let j : K.Polyhedron → K.space := fun z => z
  have hj : Continuous j := continuous_iSup_dom.2 fun t => continuous_coinduced_dom.2 (by fun_prop)
  let φ : K.Polyhedron ≃ₜ K.space := hj.homeoOfEquivCompactToT2 (f := Equiv.refl _)
  obtain ⟨n, _, F, L, hL⟩ := exists_linearMap_bijOn_spanComplex hfin
  have : CompactSpace (spanComplex F).space := isCompact_iff_compactSpace.1
    (finite_faces_spanComplex.isCompact_biUnion fun t _ =>
      t.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  let ψ : (spanComplex F).space ≃ₜ K.space :=
    Continuous.homeoOfEquivCompactToT2 (f := hL.equiv L)
      ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  exact ⟨n, (spanComplex F).space, ⟨_, finite_faces_spanComplex, rfl⟩,
    ⟨e.symm.trans (φ.trans ψ.symm)⟩⟩

/-- **A tower of cuts over a bounded manifold**, all boundary in the cusps and without sides. -/
theorem exists_hasCutTower_of_inputs {Inv : LevelProperty}
    (hgood : ∀ (P : Type) [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
      [ConnectedSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P],
      Canon.ManifoldOrientation (𝓡 3) P → SpheresBoundBalls (univ : Set P) →
      HasNormalSurfaces Inv P)
    (hballInv : IsBallProperty Inv)
    {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (hne : (TopManifold.boundary 3 M).Nonempty)
    (htopInv : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (A : Set E), IsTowerLevel A (setBoundary A) ∅ ∅ → (M ≃ₜ A) →
        Inv E A (setBoundary A) ∅) :
    ∃ m : Pattern.Marking M, m.cusp = TopManifold.boundary 3 M ∧ m.sides = ∅ ∧
      Pattern.HasCutTower M m := by
  classical
  have hM : TopManifold.IsTopologicalManifold 3 M := .ofOther hor.1
  obtain ⟨n, A, hA, ⟨e⟩⟩ := exists_polyhedron_homeomorph hM
  have hAM : TopManifold.IsTopologicalManifold 3 A := hM.of_isOpenEmbedding e.symm.isOpenEmbedding
  have hbdA := Canon.CommonTriangulation.isCompactPolyhedron_boundary hA hAM
  have hlev : IsTowerLevel A (setBoundary A) ∅ ∅ :=
    { isCompactPolyhedron := hA, isManifold := hAM, cusp := hbdA, cusp_subset := subset_rfl
      sides := isPolyhedralGraph_empty.1, sides_subset := empty_subset _
      graph := isPolyhedralGraph_empty, graph_subset := empty_subset _
      sides_subset_graph := subset_rfl
      frontier_subset := by simp [outerBoundary] }
  obtain ⟨P, _, _, _, _, _, _, o, h, hh, hb, hP, hr, hneP, f, -⟩ :=
    (hirr.toOther hM).exists_sideModel hor (hne.mono TopManifold.boundary_subset_other)
  have : ConnectedSpace {x | 0 ≤ h x} := f.surjective.connectedSpace f.continuous
  let x₀ : {x | 0 ≤ h x} := f hne.some
  let d : LevelDatum Inv {x // 0 ≤ h x} :=
    { point := x₀, E := Fin n → ℝ, carrier := A, cusp := setBoundary A, sides := ∅, graph := ∅
      model := (nonempty_homeomorph_connectedComponent_self x₀).some.trans (f.symm.trans e)
      level := hlev, property := htopInv _ A hlev e }
  obtain ⟨ℬ, G₀, hℬ, hℬA, hG₀, hG₀bd, -, -, htower⟩ :=
    hasTowers_of_normalSurfaces (hgood P o hP) hballInv o hP hh hb hr hneP d
  have : Finite ℬ := hℬ.to_subtype
  have hsub : G₀ ⊆ A := hG₀bd.trans (setBoundary_subset A)
  obtain ⟨K, hK, hKA, hfull⟩ := Canon.CommonTriangulation.exists_triangulation hA
    (B := fun i : Option ℬ => i.elim G₀ Subtype.val)
    (fun i => by cases i; exacts [hG₀.1, (hℬA _ (Subtype.mem _)).1])
    (fun i => by cases i; exacts [hsub, (hℬA _ (Subtype.mem _)).2])
  have hG₀full : IsFullIn K G₀ := hfull none
  have hedge : IsEdgeUnion K G₀ := IsEdgeUnion.of_forall_exists fun x hx => by
    obtain ⟨s, hs, hsG, hxs⟩ := hG₀full.exists_face hx
    exact ⟨s, hs, hG₀.card_le_two hG₀full hs hsG, hG₀full.convexHull_subset hs hsG, hxs⟩
  obtain ⟨Ω, hΩ⟩ := Pattern.exists_isOrientedBy hK
    (hor.of_homeomorph (e.trans (Homeomorph.setCongr hKA.symm)))
  have ht := htower K hK hKA (fun B hB => hfull (some ⟨B, hB⟩)) G₀ hedge subset_rfl hG₀bd
    (fun z hz => .inl hz.1)
    Ω hΩ
  refine ⟨_, ?_, ?_, ht.of_homeomorph ((Homeomorph.setCongr hKA).trans e.symm)⟩
  · show _ '' (Subtype.val ⁻¹' setBoundary A) = _
    subst hKA
    rw [setBoundary, preimage_image_eq _ Subtype.val_injective]
    exact TopManifold.image_boundary (n := 3) _
  · show _ '' (Subtype.val ⁻¹' (∅ : Set (Fin n → ℝ))) = ∅
    rw [preimage_empty, image_empty]

end Manifold3.Hyperbolisation

end
