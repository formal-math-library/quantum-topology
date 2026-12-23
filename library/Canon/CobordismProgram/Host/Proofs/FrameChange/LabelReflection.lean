import Canon.CobordismGeneral.Values.Proofs.FrameChange.LabelReflection
import Canon.CobordismProgram.Host.Proofs.Basic

/-!
# The reflection of labelled bordisms, in a host

Reflecting a position coordinate, negating one vector of the frames and reading the labels in the
new frames is a symmetry of labelled bordisms. In frame coordinates it changes the sign of one
coordinate, which is an isometry, so it keeps each step of the filtration by index. This is shown
here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherCat

open CobordismLow

open CobordismLow.Opens (value fieldBord fieldBordMap)

open CobordismGeneral.Generation (Coord)

open scoped ContDiff Topology Matrix

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {n : ℕ}

/-- **The reflection of a class of a host in another coordinate.** -/
def criticalReflection {Q : ℕ} (j : ℕ) (r : Fin (n + 1)) (hj : j ≠ n + 1)
    (hr : r ≠ Fin.last n) : (criticalSub (n := n) Q).toDiagram ⟶ (criticalSub (n := n) Q).toDiagram
        :=
  Local.Sub.restrictMap (frameReflection j r) _ _ fun z hz ↦ Host.reflection j hj hr z hz

/-- The reflection of a class is that of all labelled bordisms. -/
theorem criticalReflection_ι {Q : ℕ} (j : ℕ) (r : Fin (n + 1)) (hj : j ≠ n + 1)
    (hr : r ≠ Fin.last n) :
    criticalReflection (Q := Q) j r hj hr ≫ (criticalSub Q).ι =
      (criticalSub Q).ι ≫ frameReflection j r :=
  rfl

end CobordismProgram.Host
