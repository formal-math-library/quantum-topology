import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# The first direction read backwards

A bisimplicial space read with its first direction reversed has the edges and triangles of the
given one, read backwards.

## Main definitions and results

* `HigherCat.Bridge.reverseFirst`
* `HigherCat.Bridge.edgeOf_reverseFirst`, `HigherCat.Bridge.triangleOf_reverseFirst`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- A bisimplicial space with the first direction read backwards. -/
def reverseFirst :
    SimplicialObject (SimplicialObject SSet.{u}) ⥤ SimplicialObject (SimplicialObject SSet.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj SimplexCategory.rev.op

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- An edge read backwards. -/
theorem edgeOf_reverseFirst {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) {a b : Fin (n + 1)} (h : a ≤ b) :
    edgeOf (reverseFirst.obj Y) ω a b = edgeOf Y ω b.rev a.rev := by
  refine congrArg (fun θ => ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (x : Fin 2) => ?_)))
  match x with
  | 0 =>
    show (a ⊔ b).rev = b.rev
    rw [sup_of_le_right h]
  | 1 =>
    show a.rev = b.rev ⊔ a.rev
    rw [sup_of_le_right (Fin.rev_le_rev.2 h)]

/-- A triangle read backwards. -/
theorem triangleOf_reverseFirst {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) {a b c : Fin (n + 1)}
    (h : a ≤ b) (h' : b ≤ c) :
    triangleOf (reverseFirst.obj Y) ω a b c = triangleOf Y ω c.rev b.rev a.rev := by
  refine congrArg (fun θ => ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (x : Fin 3) => ?_)))
  match x with
  | 0 =>
    show (a ⊔ b ⊔ c).rev = c.rev
    rw [sup_of_le_right h, sup_of_le_right h']
  | 1 =>
    show (a ⊔ b).rev = c.rev ⊔ b.rev
    rw [sup_of_le_right h, sup_of_le_right (Fin.rev_le_rev.2 h')]
  | 2 =>
    show a.rev = c.rev ⊔ b.rev ⊔ a.rev
    rw [sup_of_le_right (Fin.rev_le_rev.2 h'), sup_of_le_right (Fin.rev_le_rev.2 h)]

end HigherCat.Bridge
