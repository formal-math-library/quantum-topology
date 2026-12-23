/-
An assignment of fields in which all fields are isomorphic, in one way.
-/
import Canon.FieldTheory.FieldAssignment
import Canon.Lemmas.LocalFields.FiberSquare
import Canon.Lemmas.LocalFields.OverPoint
import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# Fields that are all isomorphic

Let every closed manifold have one field and every spacetime the same groupoid of fields `G`, with
exactly one isomorphism between any two of them.  Then `G` is equivalent to a point, and any two
functors from `G` to itself can be the restrictions to the pieces of a glued bordism.

## Main definition

* `BordismB.contractibleFields`.
-/

open CategoryTheory FurtherNotions

universe w

namespace BordismB

/-- The assignment of one field to every closed manifold and of the groupoid `G` to every spacetime,
where any two objects of `G` are isomorphic in exactly one way, with the restrictions `r` and `r'`
to the two pieces of a glued bordism. -/
def contractibleFields {m : ℕ} (𝒢 : SpacetimeClass.{w} m) {G : Type} [Groupoid.{0} G] [Nonempty G]
    [Quiver.IsThin G] (h : ∀ a b : G, Nonempty (a ⟶ b)) (r r' : G ⥤ G) :
    FieldAssignment 𝒢 (⊥ : GrothendieckTopology (Discrete PUnit.{1})) where
  boundaryFields _ := overPoint (Discrete PUnit.{1})
  fields _ := overPoint G
  isStack_boundaryFields _ := isStackInGroupoids_bot _
  isStack_fields _ := isStackInGroupoids_bot _
  source _ := overPointMap (Functor.star G)
  target _ := overPointMap (Functor.star G)
  restrictLeft _ := overPointMap r
  restrictRight _ := overPointMap r'
  seam _ := overPointSquare (Functor.punitExt _ _)
  isEquivalence_toFiberProduct _ := by
    have hG (a b : G) : Subsingleton (a ⟶ b) := inferInstance
    have hP (a b : Discrete PUnit.{1}) : Subsingleton (a ⟶ b) := inferInstance
    let e (a b : G) : a ≅ b := (Groupoid.isoEquivHom a b).symm (h a b).some
    exact {
      faithful := ⟨fun {a b} _ _ _ => (hG a b).elim _ _⟩
      full := ⟨fun {a b} _ => ⟨(h a b).some,
        Subtype.ext (Prod.ext ((hG _ _).elim _ _) ((hG _ _).elim _ _))⟩⟩
      essSurj := ⟨fun Y => ⟨Classical.arbitrary G, ⟨isoMk (e _ _) (e _ _) ((hP _ _).elim _ _)⟩⟩⟩ }
  source_restriction _ :=
    ⟨overPointIso (G := G) (H := Discrete PUnit.{1}) (Functor.punitExt _ _)⟩
  target_restriction _ :=
    ⟨overPointIso (G := G) (H := Discrete PUnit.{1}) (Functor.punitExt _ _)⟩

end BordismB
