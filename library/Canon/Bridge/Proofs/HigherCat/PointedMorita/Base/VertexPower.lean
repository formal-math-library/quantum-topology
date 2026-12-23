/-
Components of powers of the objects.
-/
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Components of powers of the objects

## Main results

* `HigherCat.Bridge.π₀_vertexPower_one_eq`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- Pairs of points with components in the same path components are in one path component. -/
theorem π₀_vertexPower_one_eq {A : SSet.{u}} [SSet.KanComplex A]
    {q q' : ((vertexPower.obj (op ⦋1⦌)).obj A) _⦋0⦌}
    (h : ∀ v : Fin 2, SSet.π₀.mk (q v) = SSet.π₀.mk (q' v)) :
    SSet.π₀.mk q = SSet.π₀.mk q' := by
  have γ := fun v => (nonempty_edge_of_π₀_mk_eq A (h v)).some
  exact SSet.π₀.sound (SSet.Edge.mk (X := (vertexPower.obj (op ⦋1⦌)).obj A)
    (fun v => (γ v).edge) (funext fun v => (γ v).src_eq) (funext fun v => (γ v).tgt_eq))

end HigherCat.Bridge
