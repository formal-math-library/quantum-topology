/-
Every integral class of a piece of space is the winding of a map to the circle.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ListClass
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.KillingClass
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Entry

/-!
# Maps to the circle of a piece of space

A polyhedral manifold piece of space is the carrier of a list of tetrahedra, and every
homomorphism of the group of a list to the integers is the winding of a map that is affine on its
members.  So every such homomorphism on the group of the piece is the winding of a map.

## Main results

* `LowDimensionalTopology.Tower.exists_circleMap_of_hom`
-/

open Set Topology Diagram
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)
open LowDimensionalTopology.ListedGroup
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Every integral class of a piece is a winding.** -/
theorem exists_circleMap_of_hom {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPolyhedronWith t X) (hman : TopManifold.IsTopologicalManifold 3 X)
    (hconn : IsConnected X) (x : X) (ψ : FundamentalGroup X x →* Multiplicative ℤ) :
    ∃ G : C(X, Circle), circleHom G x = ψ := by
  obtain ⟨d, V, P, -, -, -, -, -, -, hinj, himg, -, -⟩ := exists_triangulated_piece hX
    ((hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) X).congr
      fun y _ => rfl) continuousOn_const (subset_closure_interior_of_manifold hman)
  let f : C(tetrahedraSpace d, X) :=
    ⟨fun u => ⟨P u, himg.subset (mem_image_of_mem P u.2)⟩,
      (P.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
  have hf : Function.Bijective f :=
    ⟨fun u v huv => Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val huv)), fun y => by
      obtain ⟨u, hu, hy⟩ := himg.superset y.2
      exact ⟨⟨u, hu⟩, Subtype.ext hy⟩⟩
  have : CompactSpace (tetrahedraSpace d) := NormalSurfaces.compactSpace_tetrahedraSpace
  let e : tetrahedraSpace d ≃ₜ X :=
    f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hconn
  have := hman.pathConnectedSpace
  have : PathConnectedSpace (tetrahedraSpace d) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨m, hm, hu⟩ := mem_tetrahedraSpace.1 (e.symm x).2
  obtain ⟨i, hi⟩ : ∃ i, (e.symm x).1 i ≠ 0 := by
    by_contra! h
    simpa [h] using hu.1.2
  have ha : SameMember d i i :=
    ⟨by omega, by omega, m, hm, by_contra fun h => hi (hu.2 i h),
      by_contra fun h => hi (hu.2 i h)⟩
  let p : Path (e (labelVertex ha)) x := PathConnectedSpace.somePath _ _
  obtain ⟨z, hz, hzG⟩ := exists_cocycle_of_hom ha ((ψ.comp
    (fundamentalGroupMulEquivOfPath p).toMonoidHom).comp
      (FundamentalGroup.map (e : C(tetrahedraSpace d, X)) (labelVertex ha)))
  obtain ⟨G, hG⟩ := exists_affine_circleMap hz
  refine ⟨G.comp (e.symm : C(X, tetrahedraSpace d)), MonoidHom.ext fun v => ?_⟩
  obtain ⟨w, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective v
  obtain ⟨u, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e (labelVertex ha)).2 w
  refine (circleHom_mulEquivOfPath _ p _).trans ?_
  refine (circleHom_comp (G.comp (e.symm : C(X, tetrahedraSpace d)))
    (e : C(tetrahedraSpace d, X)) (labelVertex ha) u).symm.trans ?_
  refine Eq.trans ?_ (hzG G hG u)
  have key : ∀ H : C(tetrahedraSpace d, Circle), H = G →
      circleHom H (labelVertex ha) u = circleHom G (labelVertex ha) u := by rintro _ rfl; rfl
  exact key _ (ContinuousMap.ext fun y => congrArg G (e.symm_apply_apply y))

end LowDimensionalTopology.Tower
