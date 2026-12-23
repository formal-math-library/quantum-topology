/-
Every Heegaard splitting has a marking whose generators have a basis with the sense of a boundary.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingBoundary
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingTorusChart
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingExists

/-!
# Existence of markings

A splitting of positive genus has a marking of the other part of the library on a positive torus, and a basis
over its generators with the sense of a boundary. In genus zero the surface less a point is a
plane.

## Main results

* `Bridge.exists_heegaardMarking_hasBoundaryBasis`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (RepresentsLoop fundamentalGroupMulEquivOfPath)
open Canon.SurfaceWord (orientableWord)
open Canon.CassonHeegaard (IsSideChart)

namespace Bridge

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ}
  [T2Space M] [ConnectedSpace M]

/-- In genus zero the generators of a marking have a basis with the sense of a boundary. -/
theorem hasBoundaryBasis_of_genus_zero (m : Canon.HeegaardMarking o.toOther 0 H₁ H₂) :
    HasBoundaryBasis o H₁ H₂ fun j => ![m.a j.1, m.b j.1] j.2 := by
  have hS := Canon.CassonHeegaard.isClosedTopologicalManifold_inter o.toOther m.splitting
  have := hS.compactSpace
  have : PathConnectedSpace ↥(H₁ ∩ H₂) :=
    isPathConnected_iff_pathConnectedSpace.1 m.splitting.isPathConnected_inter
  have : Subsingleton (FundamentalGroup ↥(H₁ ∩ H₂) m.base) := m.generators.surjective.subsingleton
  have : SimplyConnectedSpace ↥(H₁ ∩ H₂) := simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun x γ => by
      have := (fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath m.base x)).toEquiv.symm.subsingleton
      exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))))⟩
  obtain ⟨e⟩ := Canon.nonempty_homeomorph_sphere_of_simplyConnected hS.interior_eq_univ
  obtain ⟨φ, h, -⟩ := Canon.CassonHeegaard.exists_isSideChart o.toOther m.splitting m.base.2
  set y := boundaryPlane h 0
  have hpc := (pathConnectedSpace_compl m.splitting o y).1
  -- the surface less the point is a plane
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let E : ({y}ᶜ : Set ↥(H₁ ∩ H₂)) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((e.subtype (q := fun z => z ∈ ({e y}ᶜ : Set _)) fun z => by simp).trans
      ((Homeomorph.setCongr (stereographic'_source (n := 2) (e y)).symm).trans
        (stereographic' 2 (e y)).toHomeomorphSourceTarget)).trans
      ((Homeomorph.setCongr (stereographic'_target (n := 2) (e y))).trans
        (Homeomorph.Set.univ _))
  have := E.contractibleSpace
  let x : ({y}ᶜ : Set ↥(H₁ ∩ H₂)) := planeCircle (isOpenEmbedding_boundaryPlane h) rfl 1
  have : Unique (FundamentalGroup ({y}ᶜ : Set ↥(H₁ ∩ H₂)) x) := uniqueOfSubsingleton 1
  have : IsEmpty (Fin 0 × Fin 2) := ⟨fun j => j.1.elim0⟩
  let θ : FreeGroup (Fin 0 × Fin 2) ≃* FundamentalGroup ({y}ᶜ : Set ↥(H₁ ∩ H₂)) x :=
    MulEquiv.ofUnique
  refine ⟨φ, h, x, θ, PathConnectedSpace.somePath _ _, ?_, fun j => j.1.elim0⟩
  exact (congrArg (RepresentsLoop · _) (Subsingleton.elim _ (θ (orientableWord 0)))).mp
    (FundamentalGroup.representsLoop_circleClass _)

/-- A splitting has a marking of the other part of the library whose generators have a basis with the sense
of a boundary. -/
theorem exists_heegaardMarking_hasBoundaryBasis (hs : Canon.IsHeegaardSplitting g H₁ H₂) :
    ∃ m : Canon.HeegaardMarking o.toOther g H₁ H₂,
      HasBoundaryBasis o H₁ H₂ fun j => ![m.a j.1, m.b j.1] j.2 := by
  rcases g.eq_zero_or_pos with rfl | hg
  · obtain ⟨m⟩ := Canon.CassonHeegaard.nonempty_heegaardMarking o.toOther hs
    exact ⟨m, hasBoundaryBasis_of_genus_zero m⟩
  obtain ⟨ι, hι, hpos, a, b, hab, hpq, hout, -⟩ := exists_positive_torusGenerators (o := o) hs hg
  obtain ⟨eU⟩ := hs.isHandlebody_left.nonempty_mulEquiv_freeGroup
    (Set.inclusion inter_subset_left (ι Canon.CassonHeegaard.torusBase))
  obtain ⟨eV⟩ := hs.isHandlebody_right.nonempty_mulEquiv_freeGroup
    (Set.inclusion inter_subset_right (ι Canon.CassonHeegaard.torusBase))
  exact ⟨⟨hs, _, a, b, hab, exists_crossing_of_torus hs hι hpos hpq, eU, eV⟩,
    hasBoundaryBasis_of_torus hs hg hι hpos hab hpq hout⟩

end Bridge
