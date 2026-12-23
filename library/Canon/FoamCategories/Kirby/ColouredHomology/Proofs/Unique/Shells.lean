/-
Shells over the generators of a cabling functor that have one map.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Compose

/-!
# Shells of the generators with one map

A cabling functor sends each generator to the map of some shell over a pair birth, a pair death or
a handled cylinder.  An algebra may give all shells of each kind between the same cables one map.

## Main results

* `FoamCat.KirbyColour.HasUniqueGeneratorShells A T`: shells of each kind have one map.
* `FoamCat.KirbyColour.IsShellImage.eq_of_totalMap_eq`: diagrams with equal maps give a class
  equal images.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {k : Type} [Field k] [CharZero k]

/-- Any two shells over pair births with the same places have the same map, as have any two over
pair deaths and any two over handled cylinders with the handle on the same parallel. -/
structure HasUniqueGeneratorShells (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L) : Prop where
  /-- Shells over pair births. -/
  birth : ∀ m i j S S',
    ∀ E E' : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i)),
    IsPairBirth T m i j S → E.IsShellOver S → IsPairBirth T m i j S' → E'.IsShellOver S' →
      A.totalMap E = A.totalMap E'
  /-- Shells over pair deaths. -/
  death : ∀ m i j S S',
    ∀ E E' : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T m),
    IsPairDeath T m i j S → E.IsShellOver S → IsPairDeath T m i j S' → E'.IsShellOver S' →
      A.totalMap E = A.totalMap E'
  /-- Shells over handled cylinders. -/
  handle : ∀ m a S S',
    ∀ E E' : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
    IsHandledCylinder T m a S → E.IsShellOver S → IsHandledCylinder T m a S' → E'.IsShellOver S' →
      A.totalMap E = A.totalMap E'

variable {A : Lasagna.Theory.{0} k 2} {K K' : Lasagna.SphereLink}
  {E E' : Lasagna.Diagram (fun _ : Unit => K) K'}

omit [CharZero k] in
/-- The image of a class in a shell, through the map on all bidegrees together. -/
theorem IsShellImage.totalMap_of_eq {p q : ℤ × ℤ} {x : A.space K p} {y : A.space K' q}
    (h : IsShellImage E x y) :
    A.totalMap E (DirectSum.of (fun r => A.space K r) p x) =
      DirectSum.of (fun r => A.space K' r) q y :=
  (A.totalMap_of E p x).trans h

omit [CharZero k] in
/-- Diagrams with equal maps give a class equal images. -/
theorem IsShellImage.eq_of_totalMap_eq {p q : ℤ × ℤ} {x : A.space K p} {y y' : A.space K' q}
    (hE : A.totalMap E = A.totalMap E') (h : IsShellImage E x y) (h' : IsShellImage E' x y') :
    y = y' :=
  DirectSum.of_injective (β := fun r => A.space K' r) q
    (h.totalMap_of_eq.symm.trans ((LinearMap.congr_fun hE _).trans h'.totalMap_of_eq))

end FoamCat.KirbyColour

end
