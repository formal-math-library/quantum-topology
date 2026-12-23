import Canon.AlgebraicTopology.TQFT.Extended.FramedAction

open ContinuousMap

universe u v w

/-- A coherent action of the loop space `ΩX = LoopSpace X x₀` on a space `Y`, given by its
delooping: a map `p : E → X` with the homotopy lifting property (every homotopy in `X` of a map
from a test space, starting at `p ∘ f`, lifts to a homotopy in `E` starting at `f`), together
with a homotopy equivalence from `Y` to the fibre `p⁻¹(x₀)`. Its homotopy fixed points are the
sections of `p`. Unlike `HomotopyAction`, it carries the coherences of an `A∞`-action at once. X deloops ΩX only when path-connected; this is not required here. Off the base component
sections are not fixed points; sections form a bare type, not a space.
Catalogue: qt-con-homotopy-action-of-x-on-the-fully-dualizable-objects. -/
structure CoherentLoopAction (X : Type u) [TopologicalSpace X] (x₀ : X) (Y : Type v)
    [TopologicalSpace Y] where
  /-- The total space `E` of the fibration. -/
  Total : Type w
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace Total]
  /-- The projection `p : E → X`. -/
  proj : C(Total, X)
  /-- The homotopy lifting property of `p` against every test space of the universe of `E`. -/
  lift : ∀ (Z : Type w) [TopologicalSpace Z] (f : C(Z, Total)) (F : C(unitInterval × Z, X)),
    (∀ z, F (0, z) = proj (f z)) →
      ∃ F' : C(unitInterval × Z, Total), (∀ q, proj (F' q) = F q) ∧ ∀ z, F' (0, z) = f z
  /-- The fibre `p⁻¹(x₀)` over the base point is homotopy equivalent to `Y`. -/
  fibreEquiv : ContinuousMap.HomotopyEquiv Y {e : Total // proj e = x₀}

attribute [instance] CoherentLoopAction.topologicalSpace

namespace CoherentLoopAction

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y]

/-- The homotopy fixed points of a coherent action of `ΩX`: the sections `s : X → E` of its
fibration, `p ∘ s = id`. X deloops ΩX only when path-connected; not asked, users carry it; off the base component
sections are not fixed points; sections form a bare type, not a space.
Catalogue: none; auxiliary to qt-con-homotopy-action-of-x-on-the-fully-dualizable-objects. -/
def HomotopyFixedPoints (a : CoherentLoopAction X x₀ Y) :=
  {s : C(X, a.Total) // ∀ x, a.proj (s x) = x}

end CoherentLoopAction
