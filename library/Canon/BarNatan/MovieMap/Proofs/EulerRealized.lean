/-
The Euler characteristics of elementary cobordisms.
-/
import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.Bridge.Proofs.BarNatan.CircleValue
import Canon.Bridge.Proofs.Knot.Movie.SaddleEuler
import Canon.Bridge.Proofs.Knot.Movie.TraceEuler

/-!
# The Euler characteristics of elementary cobordisms

An elementary cobordism has the Euler characteristic of its kind, and so the Euler degree of a
movie is the Euler characteristic of every cobordism that it presents.

## Main results

* `Knot.MovieStep.IsRealizedBy.eulerCharacteristic_eq`;
* `BarNatan.Movie.eulerDegree_eq_eulerCharacteristic_of_represents`.
-/

noncomputable section

open scoped Manifold

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- An elementary cobordism has the Euler characteristic of its kind. -/
theorem MovieStep.IsRealizedBy.eulerCharacteristic_eq (h : s.IsRealizedBy F G E) :
    AlgebraicTopology.eulerCharacteristic E.surface = s.kind.degree := by
  unfold MovieStep.IsRealizedBy at h
  split at h <;> rename_i hk <;> rw [hk] <;> exact h.eulerCharacteristic_eq

end Knot

namespace BarNatan

/-- The Euler degree of a movie is the Euler characteristic of every cobordism that it
presents. -/
theorem Movie.eulerDegree_eq_eulerCharacteristic_of_represents
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (F : Knot.Frame X.toCode)
    (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) (G : Knot.Frame Y.toCode)
    (S : Knot.LinkCobordism F.link G.link) (h : m.toKnot.Represents F J G S) :
    m.eulerDegree = AlgebraicTopology.eulerCharacteristic S.surface :=
  m.eulerDegree_eq_eulerCharacteristic
    (fun _ _ _ _ hE => hE.eulerCharacteristic_eq) F J G S h

end BarNatan

end
