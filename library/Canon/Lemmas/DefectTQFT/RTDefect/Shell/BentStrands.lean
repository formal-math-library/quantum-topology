/-
The strands along the walls of a sphere, with the lower row bent up.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Bend
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Duals

/-!
# Strands along walls on the equator

When the lower row of a decorated sphere is bent up, all punctures are in one row, and the lower
lines are replaced by their duals.

## Main definitions

* `DefectTQFT.RTDefect.MappingCylinder.endAct`: the action of a wall on the object at the place of a
  puncture.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions.RTDefect

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect.MappingCylinder

section Bend

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  [LeftRigidCategory B] {ι : Type w} (V : ι → B)

/-- A wall acts on the object at the end of a strand with the sign `s`.  If the strand comes from
the lower row and is bent up, the wall acts on the dual object: its strand passes this object and is
joined to the strand behind the bend.  Behind the row the strand is turned once more. -/
def bentAct (θ : 𝟭 B ≅ 𝟭 B) (behind : Bool) (s : ℤˣ) {A : B} :
    ∀ e : Bool × ι, (A ⊗ V e.2 ⟶ V e.2) → (A ⊗ endObj V e ⟶ endObj V e)
  | (true, _), a => a
  | (false, x), a => dualAct (Y := HasLeftDual.leftDual (V x)) θ s
      (if behind then conjAct (turnIso θ (V x)) a else a)

end Bend

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} (d : SphereDrawing P E)
  [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- The action of a wall on the object at the place of a puncture on the equator. -/
def endAct (behind : Bool) (s : ℤˣ) (q : Puncture d.marks)
    {A : (regionProduct E d.regions).carrier}
    (a : A ⊗ (d.strand q.1 q.2).obj ⟶ (d.strand q.1 q.2).obj) :
    A ⊗ endObj StrandLabel.obj (ends d (place q)) ⟶ endObj StrandLabel.obj (ends d (place q)) :=
  conjAct (eqToIso (congrArg (endObj StrandLabel.obj) (ends_place q).symm))
    (bentAct StrandLabel.obj (regionProduct E d.regions).twist behind s (q.1, d.strand q.1 q.2) a)

end DefectTQFT.RTDefect.MappingCylinder

end
