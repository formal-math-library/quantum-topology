/-
Levels carried by homeomorphisms.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Orders
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Levels carried by homeomorphisms

A homeomorphism of a level onto a bounded polyhedron of space that carries frontier to frontier
carries the fibre to a fibre, so the polyhedron is a level with the same exceptional orders.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_of_homeomorph`: **the image is a level**.

This file contains auxiliary lemmas only.
-/

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath mapOfEq fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {t u : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- **The image of a level under a homeomorphism is a level** with the same orders. -/
theorem IsSeifertLevel.exists_of_homeomorph (hX : IsSeifertLevel t X h) (φ : X ≃ₜ Y)
    (hfr : ∀ x : X, (φ x : EuclideanSpace ℝ (Fin 3)) ∈ frontier Y ↔
      (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X)
    (hY : IsPolyhedronWith u Y)
    (htori : ∀ y ∈ frontier Y, Nonempty (connectedComponentIn (frontier Y) y ≃ₜ Circle × Circle)) :
    ∃ h' : ∀ y : Y, FundamentalGroup Y y, IsSeifertLevel u Y h' ∧
      fibreOrders h' = fibreOrders h ∧ ∀ x, mapOfEq (φ : C(X, Y)) rfl (h x) = h' (φ x) := by
  let f : C(X, Y) := φ
  let fi : C(Y, X) := φ.symm
  let h' : ∀ y, FundamentalGroup Y y := fun y =>
    mapOfEq f (φ.apply_symm_apply y) (h (φ.symm y))
  have hh' : ∀ (y : Y) (x : X) (e : f x = y), mapOfEq f e (h x) = h' y := fun y x e => by
    obtain rfl : φ.symm y = x := φ.symm_apply_eq.2 e.symm
    rfl
  have hinj : ∀ (x : X) (y : Y) (e : f x = y), Function.Injective (mapOfEq f e) :=
    fun x y e u v huv => by
      have key : ∀ u, mapOfEq fi (φ.symm_apply_eq.2 e.symm) (mapOfEq f e u) = u := fun u => by
        rw [NormalSurfaces.SeifertClass.mapOfEq_mapOfEq]
        exact (NormalSurfaces.SeifertClass.mapOfEq_congr (f := fi.comp f)
          (g := ContinuousMap.id X) (ContinuousMap.ext φ.symm_apply_apply) _ rfl u).trans
          ((NormalSurfaces.SeifertClass.mapOfEq_rfl (ContinuousMap.id X) u).trans
            (FundamentalGroup.map_id_apply x u))
      rw [← key u, huv, key]
  have hpath : IsPathConnected X := by
    have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
    exact isPathConnected_iff_pathConnectedSpace.2 hX.isManifold.pathConnectedSpace
  have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.1 hpath
  have : PathConnectedSpace Y := φ.surjective.pathConnectedSpace φ.continuous
  have hfib : IsFibreClass Y h' := by
    refine ⟨fun y z p => ?_, fun y hfin => ?_, fun y hy => ?_⟩
    · rw [← hh' y _ (φ.apply_symm_apply y), ← hh' z _ (φ.apply_symm_apply z),
        NormalSurfaces.SeifertClass.mulEquivOfPath_mapOfEq f _ _ (p.map φ.symm.continuous) p
          (fun s => (φ.apply_symm_apply (p s)).symm), hX.isFibreClass.natural]
    · exact hX.isFibreClass.infinite (φ.symm y) (((hinj _ _ _).isOfFinOrder_iff).1 hfin)
    · obtain ⟨l, hl, hsimple, hc⟩ := hX.isFibreClass.exists_loop (φ.symm y)
        ((hfr _).1 (by rwa [φ.apply_symm_apply]))
      refine ⟨(l.map φ.continuous).cast (φ.apply_symm_apply y).symm (φ.apply_symm_apply y).symm,
        fun s => (hfr _).2 (hl s), fun a ha b hb hab => hsimple ha hb (φ.injective hab), ?_⟩
      rw [← hh' y _ (φ.apply_symm_apply y), FundamentalGroup.mapOfEq_apply, ← hc]
      rfl
  refine ⟨h', ⟨hY, ?_, fun c hc =>
    Manifold3.forall_bicollar_exists_ball_of_homeomorph φ hX.isIrreducible c hc,
    hX.isManifold.of_homeomorph φ, htori, hfib⟩, ?_, fun x => hh' (φ x) x rfl⟩
  · exact isConnected_iff_connectedSpace.2 inferInstance
  · obtain ⟨x₁⟩ : Nonempty X := inferInstance
    refine (fibreOrders_eq_of_map f hfib (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
      (fun x => hh' (φ x) x rfl) (fun x => hinj x _ rfl) x₁ fun a k _ _ => ⟨1, ?_⟩).symm
    refine ⟨mapOfEq fi (φ.symm_apply_apply x₁) a, ?_⟩
    rw [one_mul, inv_one, mul_one, NormalSurfaces.SeifertClass.mapOfEq_mapOfEq]
    exact (NormalSurfaces.SeifertClass.mapOfEq_congr (f := f.comp fi) (g := ContinuousMap.id Y)
      (ContinuousMap.ext φ.apply_symm_apply) _ rfl a).trans
      ((NormalSurfaces.SeifertClass.mapOfEq_rfl (ContinuousMap.id Y) a).trans
        (FundamentalGroup.map_id_apply _ a))

end LowDimensionalTopology.Tower

end
