/-
Maps of closed 3-manifolds to the torus are null-bordant when closed 3-manifolds bound.
-/
import Canon.Lemmas.CassonGordon.Bordism.CircleEnd

/-!
# The third bordism group of the torus

If every closed oriented 3-manifold bounds, every map of one to the circle, and to the product of
two circles, is null-bordant: cut twice along the preimage of a point, filling the surfaces.

## Main results

* `BordismB.SingularBordismGroup.mk_eq_zero_of_circle`: maps to the circle.
* `BordismB.SingularBordismGroup.mk_eq_zero_of_torus`: maps to the product of two circles.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

/-- A map which extends over a manifold with an end still does so after composition. -/
theorem IsEndExtendable.comp_left {k : ℕ} {F : ClosedOrientedManifold k} {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] {u : C(F.carrier, Y)} (h : IsEndExtendable u)
    (g : C(Y, Z)) : IsEndExtendable (g.comp u) := by
  obtain ⟨Q, i₁, i₂, i₃, i₄, i₅, oQ, e, v, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨Q, i₁, i₂, i₃, i₄, i₅, oQ, e, g.comp v, h₁, h₂, h₃, h₄, h₅, fun p =>
    congrArg g (h₆ p)⟩

/-- Every map of a closed oriented surface to a point extends over a manifold with an end. -/
theorem isEndExtendable_punit (F : ClosedOrientedManifold 2) (u : C(F.carrier, PUnit.{1})) :
    IsEndExtendable u := by
  have h : u = (ContinuousMap.const Circle PUnit.unit).comp (ContinuousMap.const _ 1) :=
    ContinuousMap.ext fun x => Subsingleton.elim _ _
  rw [h]
  exact (isEndExtendable_circle F _).comp_left _

namespace SingularBordismGroup

variable (hpt : ∀ L : ClosedOrientedManifold 3,
  SingularBordismGroup.mk (ContinuousMap.const L.carrier PUnit.unit.{1}) = 0)

include hpt

/-- **Maps of closed 3-manifolds to the circle are null-bordant.** -/
theorem mk_eq_zero_of_circle {N : ClosedOrientedManifold 3} (ε : C(N.carrier, Circle)) :
    mk ε = 0 := by
  obtain ⟨L, φ', h⟩ := exists_isBordantMap_const_prodMk N isEndExtendable_punit ε
    (ContinuousMap.const _ PUnit.unit)
  calc mk ε = map ⟨Prod.fst, continuous_fst⟩
        (mk (ε.prodMk (ContinuousMap.const N.carrier PUnit.unit))) := by
          rw [map_mk]
          rfl
    _ = map (ContinuousMap.const PUnit.{1} 1) (mk (ContinuousMap.const L.carrier PUnit.unit)) := by
          rw [mk_eq_mk h, map_mk, map_mk]
          rfl
    _ = 0 := by rw [hpt, map_zero]

/-- **Maps of closed 3-manifolds to the product of two circles are null-bordant.** -/
theorem mk_eq_zero_of_torus {N : ClosedOrientedManifold 3}
    (f : C(N.carrier, Circle × Circle)) : mk f = 0 := by
  obtain ⟨L, φ', h⟩ := exists_isBordantMap_const_prodMk N isEndExtendable_circle
    ⟨fun x => (f x).1, f.continuous.fst⟩ ⟨fun x => (f x).2, f.continuous.snd⟩
  have hf : (ContinuousMap.mk _ f.continuous.fst).prodMk
      (ContinuousMap.mk _ f.continuous.snd) = f := ContinuousMap.ext fun _ => rfl
  rw [hf] at h
  rw [mk_eq_mk h, show (ContinuousMap.const L.carrier (1 : Circle)).prodMk φ' =
      ((ContinuousMap.const Circle (1 : Circle)).prodMk (ContinuousMap.id Circle)).comp φ' from
    ContinuousMap.ext fun _ => rfl, ← map_mk, mk_eq_zero_of_circle hpt, map_zero]

end SingularBordismGroup

end BordismB
