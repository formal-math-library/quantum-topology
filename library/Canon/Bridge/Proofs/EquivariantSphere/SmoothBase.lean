/-
A finite triangulation of a compact three-manifold smooth for some smooth structure.
-/
import Canon.Manifold3.VirtualFibringCriterion.Proofs.EulerCount
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Smoothing

/-!
# Smooth finite triangulations of compact three-manifolds

A compact three-manifold, possibly with boundary, has a smooth structure and a finite geometric
complex mapped onto it by a piecewise smooth immersion which is a bijection of the space of the
complex.

## Main results

* `Manifold3.exists_finite_smoothImmersion`
-/

noncomputable section

open Set Topology
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

namespace Manifold3

/-- A compact three-manifold has a smooth structure and a finite complex which triangulates it by a
piecewise smooth immersion. -/
theorem exists_finite_smoothImmersion {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [Nonempty M] (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ (cs : ChartedSpace (EuclideanHalfSpace 3) M) (n : ℕ)
      (K : SimplicialComplex ℝ (Fin n → ℝ)) (f : (Fin n → ℝ) → M),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ M ∧ K.faces.Finite ∧ BijOn f K.space univ ∧
        ContinuousOn f K.space ∧ K.IsPiecewiseSmoothImmersion (𝓡∂ 3) fun x : K.space => f x := by
  classical
  have := hM.t2Space
  have := hM.secondCountableTopology
  have := hM.toOther.locallyCompactSpace
  obtain ⟨T⟩ := nonempty_triangulationB hM
  let T' : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  set K := T'.geometricComplex
  have hKfin : K.faces.Finite := T'.finite_faces_geometricComplex
  have hsp : K.space = T.complex.stdRealization := T'.space_geometricComplex
  let f : (Fin T.numVertices → ℝ) → M := fun y =>
    if hy : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, hy⟩ else Classical.arbitrary M
  have hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y := fun y => dif_pos y.2
  have hcont : ContinuousOn f K.space := by
    rw [hsp, continuousOn_iff_continuous_domRestrict]
    exact T.toHomeomorph.continuous.congr fun y => (hf y).symm
  have hbij : BijOn f K.space univ := by
    rw [hsp]
    refine ⟨mapsTo_univ _ _, fun a ha b hb hab => ?_, fun p _ => ?_⟩
    · rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩] at hab
      exact congrArg Subtype.val (T.toHomeomorph.injective hab)
    · obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective p
      exact ⟨y, y.2, hf y⟩
  obtain ⟨R, W, P, side, hR, hWf, hWw, hP, hside, hb⟩ :=
    exists_vertexMaps hbij (fun s hs => hcont.mono (K.convexHull_subset_space hs))
      (fun C _ => hKfin.subset fun s hs => hs.1) hM.toOther.exists_chart
  have hRfin : R.faces.Finite := (hKfin.biUnion fun t ht => hR.2.2 t ht).subset fun σ hσ => by
    obtain ⟨t, ht, hσt⟩ := hR.2.1 σ hσ
    exact mem_iUnion₂.2 ⟨t, ht, hσ, hσt⟩
  have hcontR : ContinuousOn f R.space := hR.1.symm ▸ hcont
  obtain ⟨cs, hcs, himm⟩ := P.exists_smoothStructure_halfSpace_immersion hM
    (fun σ hσ => hcontR.mono (R.convexHull_subset_space hσ)) hWf hWw hP hside hb
  exact ⟨cs, _, R, f, hcs, hRfin, hR.1.symm ▸ hbij, hcontR, himm⟩

end Manifold3
