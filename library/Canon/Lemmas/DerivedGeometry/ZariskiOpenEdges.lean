import Canon.DerivedGeometry.ZariskiOpen

/-!
# Zariski opens contain pushforwards

A Zariski open subprestack contains the target of every edge out of one of its points, as the
points pushed forward from it lie over the whole spectrum of their algebra.

## Main results

* `DerivedGeometry.IsZariskiOpen.mem_of_edge`.
-/

universe u

open CategoryTheory Simplicial SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A Zariski open contains the target of every edge out of one of its points. -/
theorem IsZariskiOpen.mem_of_edge {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
    {p : X ⟶ B} {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P) {x y : X _⦋0⦌} (e : Edge x y)
    (hx : x ∈ P) : y ∈ P := by
  obtain ⟨W, hW⟩ := hP x
  have hid : pointMap π p (Edge.id x) = 𝟙 (pointRing π p x) := by
    rw [pointMap, Edge.map_id]
    exact nerve.homEquiv_id _
  refine (hW y e).2 fun q _ => (hW x (Edge.id x)).1 hx ⟨q, ?_⟩
  rw [hid]
  rfl

end DerivedGeometry
