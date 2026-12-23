import Canon.Bridge.Proofs.Export.Waldhausen.CompactOrientable
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ClosedUniqueness
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PositionClosed
import Canon.Topology.Isotopy

/-!
# Disjoint homotopic surfaces in closed irreducible manifolds

A closed irreducible orientable 3-manifold has a smooth model in which spheres bound balls, and a
homeomorphism homotopic to the identity keeps every loop class along the track of a base point.
So the theorem on disjoint images of incompressible surfaces of the other part of the library applies.

## Main results

* `Export.isLoopTrack_evalAt`
* `Export.exists_isotopic_image_eq_of_disjoint`
-/

open Set Function Topology
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

noncomputable section

namespace Export

/-- The track of a homotopy from the identity takes every loop back to its class. -/
theorem isLoopTrack_evalAt {M : Type*} [TopologicalSpace M] {f : C(M, M)}
    (H : (ContinuousMap.id M).Homotopy f) (x : M) :
    Canon.IsLoopTrack f (qmk (H.evalAt x) : Quotient x (f x)) := fun γ => by
  rw [Canon.evalAt_trans_map H γ, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- In a closed connected orientable irreducible 3-manifold, let a homeomorphism homotopic to the
identity move a connected two-sided π₁-injective surface that is no sphere off itself. An isotopy
moves the image back onto the surface. -/
theorem exists_isotopic_image_eq_of_disjoint {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) (hor : Nonempty (TopManifold.Orientation 3 M))
    (hirr : Manifold3.IsIrreducible M) {S : Set M} (h2 : Manifold3.IsTwoSided S)
    (hS : TopManifold.IsClosedManifold 2 S) (hconn : IsConnected S)
    (hinj : Manifold3.IsPi1Injective S)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {g : M ≃ₜ M}
    (H : (ContinuousMap.id M).Homotopy (g : C(M, M))) (hd : Disjoint S (g '' S)) :
    ∃ φ : M ≃ₜ M, (Homeomorph.refl M).IsotopicB φ ∧ φ '' (g '' S) = S := by
  have hM' := hM.toOther
  have hS' := hS.toOther
  have := hM'.t2Space
  have := hM'.compactSpace
  have hMm : TopManifold.IsTopologicalManifold 3 M :=
    .ofOther hM'.isTopologicalManifoldWithBoundary
  have hSm : TopManifold.IsTopologicalManifold 2 S :=
    .ofOther hS'.isTopologicalManifoldWithBoundary
  have hirrO := hirr.toOther hMm
  have horO := isOrientableManifold_three_of_orientation hMm hor
  obtain ⟨N, hNc, ⟨e⟩, hB⟩ := hirrO.exists_smoothModel horO
    (Canon.manifoldBoundary_eq_empty_iff.2 hM'.interior_eq_univ)
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  let g' : N.carrier ≃ₜ N.carrier := e.symm.trans (g.trans e)
  obtain ⟨q, hq⟩ := (isLoopTrack_evalAt H x₀).exists_conj e (g := (g' : C(N.carrier, N.carrier)))
    fun x => congrArg (fun y => e (g y)) (e.symm_apply_apply x)
  let eS : S ≃ₜ ↥(e '' S) := e.image S
  have himg : g' '' (e '' S) = e '' (g '' S) := by
    rw [← image_comp, ← image_comp]
    exact image_congr fun x _ => congrArg (fun y => e (g y)) (e.symm_apply_apply x)
  obtain ⟨φ, hφ, hφS⟩ := Canon.exists_image_eq_of_disjoint (M := N.carrier)
    (horO.of_homeomorph e) hB (S := e '' S) ((h2.toOther hMm hSm).image e)
    ((isCompact_iff_compactSpace.2 hS'.compactSpace).image e.continuous)
    (by rw [← Canon.image_manifoldInterior eS, hS'.interior_eq_univ,
      image_univ_of_surjective eS.surjective])
    (hconn.image e e.continuous.continuousOn)
    ((show Canon.IsPi1Injective S from hinj).image e) ⟨fun k => hsph.false (eS.trans k)⟩ hq
    (by rw [himg, ← image_inter e.injective, hd.inter_eq, image_empty])
  refine ⟨e.trans (φ.trans e.symm), (hφ.conj e.symm).areIsotopic.isotopicB, ?_⟩
  rw [show ((e.trans (φ.trans e.symm) : M ≃ₜ M) : M → M) = e.symm ∘ φ ∘ e from rfl, image_comp,
    image_comp, ← himg, hφS, ← image_comp, e.symm_comp_self, image_id]

end Export
