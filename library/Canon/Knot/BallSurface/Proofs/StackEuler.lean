/-
The Euler characteristic of a reversed cobordism.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.Knot.Cobordism.Reverse

/-!
# The Euler characteristic of a reversed cobordism

The reflection of the time carries a surface to that of the reversed cobordism, so turning a
cobordism round keeps its Euler characteristic.

## Main results

* `FarFloer.HaydenSundberg.eulerCharacteristic_reverse_surface`.
-/

noncomputable section

open scoped Manifold
open AlgebraicTopology (eulerCharacteristic)
open Knot Knot.LinkCobordism

namespace FarFloer.HaydenSundberg

/-- Turning a cobordism round keeps its Euler characteristic. -/
theorem eulerCharacteristic_reverse_surface {a b : ℕ}
    {A : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) a}
    {B : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) b}
    (S : Knot.LinkCobordism A B) :
    eulerCharacteristic S.reverse.surface = eulerCharacteristic S.surface :=
  AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    ((timeFlip.image S.surface).trans (Homeomorph.setCongr S.reverse_surface.symm)).symm

end FarFloer.HaydenSundberg

end
