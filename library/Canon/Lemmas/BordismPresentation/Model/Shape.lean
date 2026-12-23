/-
Shapes of bordisms between bordisms: topological spaces with four face maps.
-/
import Canon.Bordism.TwoClass
import Canon.Lemmas.Manifold.HalfLine

/-!
# Shapes of 2-cells

A shape of a 2-cell from the bordism `S` to the bordism `T`, both from `M` to `N`, is a
topological space with four maps into it: of the source, of the target, and of the two sides,
read on `[0, 1] × M` and `[0, 1] × N`.  A class has a shape when some bordism in it is
homeomorphic to the space by a map which carries the four faces to the four maps.  Corners play
no part, so a shape may be given by any convenient model.

## Main definitions

* `BordismPresentation.Model.CellShape S T`: the shapes.
* `BordismPresentation.Model.IsShapeOf W Q`: the bordism `W` has the shape `Q`.
* `BordismPresentation.Model.HasShape a Q`: the class `a` has the shape `Q`.

## Main results

* `BordismPresentation.Model.HasShape.of_homeomorph`: shapes may be changed by homeomorphisms.
-/

open scoped Manifold ContDiff
open Set Manifold BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- A shape of a 2-cell from `S` to `T`: a space with a map of the source, a map of the target and
maps of the two sides, read on `[0, 1] × M` and `[0, 1] × N`. -/
structure CellShape (S T : BordismB M N) where
  /-- The points of the shape. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  /-- The source face. -/
  src : S.carrier → carrier
  /-- The target face. -/
  tgt : T.carrier → carrier
  /-- The side over `M`. -/
  inSide : Icc (0 : ℝ) 1 × M.carrier → carrier
  /-- The side over `N`. -/
  outSide : Icc (0 : ℝ) 1 × N.carrier → carrier

instance (Q : CellShape S T) : TopologicalSpace Q.carrier := Q.topologicalSpace

/-- The shape of a bordism between bordisms: its space and its four faces. -/
def shapeOf (W : TwoBordism S T) : CellShape S T where
  carrier := W.carrier
  src p := W.sourceCollar (halfLineMk 0, p)
  tgt q := W.targetCollar (halfLineMk 0, q)
  inSide c := W.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm c)
  outSide c := W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm c)

/-- The bordism `W` has the shape `Q`: a homeomorphism carries its four faces to the four maps of
`Q`. -/
def IsShapeOf (W : TwoBordism S T) (Q : CellShape S T) : Prop :=
  ∃ h : W.carrier ≃ₜ Q.carrier,
    (∀ p, h (W.sourceCollar (halfLineMk 0, p)) = Q.src p) ∧
    (∀ q, h (W.targetCollar (halfLineMk 0, q)) = Q.tgt q) ∧
    (∀ c, h (W.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm c)) = Q.inSide c) ∧
    ∀ c, h (W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm c)) = Q.outSide c

/-- The class `a` has the shape `Q`: some bordism in it has. -/
def HasShape (a : Class S T) (Q : CellShape S T) : Prop :=
  ∃ W : TwoBordism S T, Class.mk W = a ∧ IsShapeOf W Q

/-- A bordism has its own shape. -/
theorem isShapeOf_shapeOf (W : TwoBordism S T) : IsShapeOf W (shapeOf W) :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A homeomorphism of shapes which matches the four maps carries a shape to a shape. -/
theorem IsShapeOf.of_homeomorph {W : TwoBordism S T} {Q Q' : CellShape S T} (hW : IsShapeOf W Q)
    (g : Q.carrier ≃ₜ Q'.carrier) (hs : ∀ p, g (Q.src p) = Q'.src p)
    (ht : ∀ q, g (Q.tgt q) = Q'.tgt q) (hi : ∀ c, g (Q.inSide c) = Q'.inSide c)
    (ho : ∀ c, g (Q.outSide c) = Q'.outSide c) : IsShapeOf W Q' := by
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := hW
  exact ⟨h.trans g, fun p => (congrArg g (h₁ p)).trans (hs p),
    fun q => (congrArg g (h₂ q)).trans (ht q), fun c => (congrArg g (h₃ c)).trans (hi c),
    fun c => (congrArg g (h₄ c)).trans (ho c)⟩

/-- A homeomorphism of shapes which matches the four maps carries a shape of a class to a shape
of the class. -/
theorem HasShape.of_homeomorph {a : Class S T} {Q Q' : CellShape S T} (ha : HasShape a Q)
    (g : Q.carrier ≃ₜ Q'.carrier) (hs : ∀ p, g (Q.src p) = Q'.src p)
    (ht : ∀ q, g (Q.tgt q) = Q'.tgt q) (hi : ∀ c, g (Q.inSide c) = Q'.inSide c)
    (ho : ∀ c, g (Q.outSide c) = Q'.outSide c) : HasShape a Q' := by
  obtain ⟨W, hW, hQ⟩ := ha
  exact ⟨W, hW, hQ.of_homeomorph g hs ht hi ho⟩

end BordismPresentation.Model
