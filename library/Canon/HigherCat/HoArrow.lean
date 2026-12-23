import Canon.HigherCat.SegalSpace

/-!
# Arrows of the homotopy category of a simplicial space

The homotopy category of a Segal space `X` has the points of `X_0` as objects and the path
components of the spaces of arrows as morphisms. This file packages a morphism together with
its source and target, so that morphisms between varying objects can be compared, composed and
transported along maps of simplicial spaces. It also names the edges and triangles of a simplex
in the first direction of a bisimplicial space.

## Main definitions

* `HigherCat.HoArrow X`: the arrows of the homotopy category of a simplicial space.
* `HigherCat.HoArrow.IsComposite`, `HigherCat.HoArrow.IsIso`: composition and invertibility.
* `HigherCat.HoArrow.map`: the image of an arrow under a map of simplicial spaces.
* `HigherCat.edgeOf`, `HigherCat.triangleOf`: edges and triangles of a simplex.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section HoArrow

variable {X X' : SimplicialObject SSet.{u}}

/-- The map between spaces of arrows induced by a map `φ` of simplicial spaces: an arrow of `X`
from `x` to `y`, with its two paths, goes to its image, an arrow of `X'` from `φ x` to `φ y`. -/
noncomputable def mapSpace.map (φ : X ⟶ X') (x y : (X _⦋0⦌) _⦋0⦌) :
    mapSpace X x y ⟶
      mapSpace X' ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) :=
  hoPullback.map (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))
    (by ext : 1 <;> simp)
    (by ext : 1 <;> simp [SSet.const_comp])

variable (X) in
/-- The arrows of the homotopy category of a simplicial space `X`: a source `x` and a target
`y`, both points of `X_0`, together with a path component of the space of arrows from `x`
to `y`. -/
def HoArrow : Type u :=
  Σ x y : (X _⦋0⦌) _⦋0⦌, SSet.π₀ (mapSpace X x y)

/-- The source of an arrow of the homotopy category. -/
def HoArrow.src (u : HoArrow X) : (X _⦋0⦌) _⦋0⦌ := u.1

/-- The target of an arrow of the homotopy category. -/
def HoArrow.tgt (u : HoArrow X) : (X _⦋0⦌) _⦋0⦌ := u.2.1

/-- The identity arrow of a point `x` of `X_0` in the homotopy category: the class of the
degenerate arrow on `x`. -/
noncomputable def HoArrow.id (x : (X _⦋0⦌) _⦋0⦌) : HoArrow X :=
  ⟨x, x, SSet.π₀.mk (mapSpace.idPoint X x)⟩

/-- The image of an arrow of the homotopy category under a map of simplicial spaces. -/
noncomputable def HoArrow.map (φ : X ⟶ X') (u : HoArrow X) : HoArrow X' :=
  ⟨_, _, SSet.mapπ₀ (mapSpace.map φ u.1 u.2.1) u.2.2⟩

/-- Composition of arrows of the homotopy category, as a relation: `w` is a composite of `u`
followed by `v` when the target of `u` is the source of `v`, the arrow `w` goes from the source
of `u` to the target of `v`, and the class of `w` is a composite of the classes of `u`
and `v`. -/
def HoArrow.IsComposite (u v w : HoArrow X) : Prop :=
  ∃ (x y z : (X _⦋0⦌) _⦋0⦌) (u' : SSet.π₀ (mapSpace X x y)) (v' : SSet.π₀ (mapSpace X y z))
    (w' : SSet.π₀ (mapSpace X x z)),
    HigherCat.IsComposite X u' v' w' ∧ u = ⟨x, y, u'⟩ ∧ v = ⟨y, z, v'⟩ ∧ w = ⟨x, z, w'⟩

/-- An arrow `u` of the homotopy category is invertible when it has an inverse on each side:
some arrow `v` such that `u` followed by `v` is the identity of the source of `u`, and some
arrow `v'` such that `v'` followed by `u` is the identity of the target of `u`. -/
def HoArrow.IsIso (u : HoArrow X) : Prop :=
  (∃ v : HoArrow X, HoArrow.IsComposite u v (HoArrow.id u.src)) ∧
    ∃ v' : HoArrow X, HoArrow.IsComposite v' u (HoArrow.id u.tgt)

end HoArrow

section Simplex

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- The edge from the vertex `a` to the vertex `b` of an `n`-simplex `ω` in the first direction
of a bisimplicial space `Y`, a point of `Y_{1,0}`; it is meant for `a ≤ b`, and for `a = b` it is
degenerate. So that every pair of vertices is allowed, the edge ends at the larger of `a`
and `b`. -/
def edgeOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b : Fin (n + 1)) : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  ((Y.map (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω

/-- The triangle on the vertices `a ≤ b ≤ c` of an `n`-simplex `ω` in the first direction of a
bisimplicial space `Y`, a point of `Y_{2,0}`; repeated vertices give degenerate triangles. So
that every triple of vertices is allowed, the second vertex is the larger of `a` and `b` and the
third is the largest of the three. -/
def triangleOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b c : Fin (n + 1)) :
    ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌ :=
  ((Y.map (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
    le_sup_left).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω

end Simplex

end HigherCat
