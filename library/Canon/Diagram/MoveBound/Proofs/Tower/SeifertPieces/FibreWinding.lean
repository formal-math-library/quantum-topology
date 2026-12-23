/-
A map to the circle that winds along the fibre of a level with one torus.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.OneTorus
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BoundaryClass

/-!
# A winding along the fibre

A toral level with one torus has a map to the circle without lift on the torus.  Its winding is a
homomorphism of the group of a disc with two cones, and such a homomorphism is trivial if it kills
the fibre.  So the map winds along the fibre at every point.

## Main results

* `LowDimensionalTopology.SeifertBordered.eq_one_of_fibre`: a homomorphism that kills the fibre.
* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_circleHom_fibre_ne_one`: the map.

This file contains auxiliary lemmas only.
-/

open Set Topology Diagram NormalSurfaces.SeifertClass
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology

/-- Over a disc with cones a homomorphism to the integers that kills the fibre is trivial. -/
theorem SeifertBordered.eq_one_of_fibre {r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hα : ∀ i, α i ≠ 0) (F : BorderedGroup true 0 1 α β →* Multiplicative ℤ)
    (hF : F fibre = 1) : F = 1 := by
  set f : Gen true 0 (r + 1) → ℤ := fun a => (F (PresentedGroup.of (some a))).toAdd with hf
  have hcone : ∀ i, f (cone (Fin.castAdd 1 i)) = 0 := fun i => by
    have h := congrArg (fun y => (F y).toAdd)
      (cone_pow_eq (ε := true) (g := 0) (n := 1) (α := α) (β := β) i)
    simpa [f, hF, hα i, liftWord, coneGen, PresentedGroup.of] using h
  have hperiph : f (cone (Fin.natAdd r 0)) = 0 := by
    have e := congrArg F (lift_baseWord_eq_one (ε := true) (g := 0) (n := 1) (α := α) (β := β))
    rw [map_one, baseWord, map_mul, map_list_prod, List.map_map] at e
    simp only [surfaceWord, List.finRange_zero, List.map_nil, List.prod_nil, map_one, mul_one,
      map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of] at e
    rw [← List.ofFn_eq_map, List.prod_ofFn] at e
    have e' := congrArg Multiplicative.toAdd e
    rw [toAdd_prod, Fin.sum_univ_add, toAdd_one] at e'
    simpa [f, hcone] using e'
  refine PresentedGroup.ext fun a => Multiplicative.toAdd.injective ?_
  rw [MonoidHom.one_apply, toAdd_one]
  rcases a with _ | (i | ⟨j, -⟩)
  · exact congrArg Multiplicative.toAdd hF
  · refine Fin.addCases (fun k => hcone k) (fun k => ?_) i
    rw [Fin.fin_one_eq_zero k]
    exact hperiph
  · exact j.elim0

namespace Tower.IsSeifertLevel

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- **A map that winds along the fibre** of a toral level with one torus, at every point. -/
theorem exists_circleHom_fibre_ne_one (hX : IsSeifertLevel t X h)
    (hc : IsConnected (frontier X)) (hT : IsToralPiece X)
    (S : Manifold3.SeifertFibration X) :
    ∃ Φ : C(X, Circle), ∀ x : X, circleHom Φ x (h x) ≠ 1 := by
  have := hT.compactSpace
  have := hT.connectedSpace
  have := hX.isManifold.pathConnectedSpace
  have := hX.isManifold.locallyPathConnectedSpace
  obtain ⟨hb, ⟨E⟩⟩ := hX.exists_boundary_homeomorph hc
  rw [← hX.isManifold.boundary_eq_other] at hb
  obtain ⟨Φ, hΦ⟩ := exists_circleMap_no_lift_boundary hX.isManifold
    (Export.nonempty_orientation_of_isOrientableManifold
      (isOrientableManifold_of_isClosed hX.polyhedron.isClosed hX.isManifold))
    hX.isIrreducible hb.nonempty fun x hx => ⟨fun φ => by
      rw [hb.isPreconnected.connectedComponentIn hx, hX.isManifold.boundary_eq_other] at φ
      exact Canon.isEmpty_sphere_homeomorph_torus.false (E.symm.trans φ)⟩
  refine ⟨Φ, fun x hfib => hΦ ?_⟩
  obtain ⟨α, β, -, -, e, q, hα, -, -, -, -, -, hq, he⟩ :=
    hX.exists_borderedGroup_fibre hc hT S x
  have hF : (circleHom Φ x).comp e.symm.toMonoidHom = 1 := by
    refine eq_one_of_fibre (fun i => by have := hα i; omega) _ ?_
    set v := (circleHom Φ x).comp e.symm.toMonoidHom fibre
    have h1 : v.toAdd * q = 0 := by
      have : v ^ q = 1 := by
        rw [← map_zpow, ← he]
        simpa using hfib
      simpa [mul_comm] using congrArg Multiplicative.toAdd this
    exact Multiplicative.toAdd.injective ((mul_eq_zero.1 h1).resolve_right hq)
  obtain ⟨l, hl⟩ := Circle.exists_lift_of_forall_map_eq_one Φ x fun u =>
    (Circle.fundamentalGroupEquiv _).injective (by
      rw [map_one]
      simpa using DFunLike.congr_fun hF (e u))
  exact ⟨l, l.continuous.continuousOn, fun y _ => hl y⟩

end Tower.IsSeifertLevel

end LowDimensionalTopology

end
