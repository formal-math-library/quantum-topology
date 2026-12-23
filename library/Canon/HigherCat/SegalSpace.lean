import Canon.Lemmas.HigherCat.HomotopyPullback
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Segal spaces

A simplicial space is a simplicial object in simplicial sets. It is a Segal space when its levels
are Kan complexes and its level `m + n` is the homotopy fibre product of the levels `m` and `n`
over level `0`. The vertices of level `0` are then the objects of an `(∞, 1)`-category, with a
space of arrows between any two of them; composition is defined up to homotopy through level `2`,
and the arrows that are invertible up to homotopy form a subspace of level `1`. Completeness of
a Segal space is defined in `Canon.HigherCat.CompleteSegalSpace`.

## Main definitions

* `HigherCat.IsSegalSpace X`: the Segal condition on a simplicial space.
* `HigherCat.mapSpace X x y`: the space of arrows from `x` to `y`.
* `HigherCat.IsComposite X u v w`: composition of homotopy classes of arrows, as a relation.
* `HigherCat.IsInvertible X e`: the arrow `e` is invertible up to homotopy.
* `HigherCat.invSpace X`: the space of invertible arrows.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable (X : SimplicialObject SSet.{u})

/-- A simplicial space `X` is a Segal space when its levels are spaces, that is, Kan complexes,
and, for all `m` and `n`, the square with corner `X_{m+n}`, sides `X_m` (restriction to the
vertices `0, …, m`) and `X_n` (restriction to the vertices `m, …, m + n`) and base `X_0` (the
last vertex of the first, the first vertex of the second) is a homotopy pullback square.

Between simplicial spaces with Kan complexes as levels the condition is invariant under levelwise
weak equivalences (`HigherCat.isSegalSpace_iff_of_isWeakEquivalence`). If the levels are discrete,
it says that the simplicial set is strict Segal, as the nerve of a category is
(`HigherCat.isSegalSpace_comp_discrete_iff_isStrictSegal`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.4
Convention: a space is a Kan complex, as in Definition 1.2 of the source, so the levels of a Segal space are required to be Kan complexes. -/
def IsSegalSpace : Prop :=
  (∀ n : ℕ, SSet.KanComplex (X _⦋n⦌)) ∧ ∀ m n : ℕ, IsHomotopyPullback
    (X.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
    (X.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)

/-- The source of an arrow of a simplicial space: the vertex `0` of a point of `X_1`. -/
abbrev edgeSource (e : (X _⦋1⦌) _⦋0⦌) : (X _⦋0⦌) _⦋0⦌ :=
  (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) e

/-- The target of an arrow of a simplicial space: the vertex `1` of a point of `X_1`. -/
abbrev edgeTarget (e : (X _⦋1⦌) _⦋0⦌) : (X _⦋0⦌) _⦋0⦌ :=
  (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) e

/-- The space of arrows from `x` to `y` in a simplicial space `X`, for two points `x` and `y` of
`X_0`: the homotopy fibre `{x} ×^h_{X_0} X_1 ×^h_{X_0} {y}` over `(x, y)` of the map
`X_1 ⟶ X_0 × X_0` sending an arrow to its source and target
(`HigherCat.nonempty_mapSpace_iso_hoPullback`). A point of it is a point of `X_1` with a path in
`X_0` from its source to `x` and a path from its target to `y`.

In the source `X` is a Segal space, so its levels are Kan complexes, and then every model of the
homotopy fibre gives this space (`HigherCat.exists_isWeakEquivalence_mapSpace_fibre`). The levels
are Kan complexes as well wherever completeness, adjoints and duals are read off from spaces of
arrows (`HigherCat.IsCompleteNFoldSegal.kanComplex_cells`,
`HigherCat.IsSymmetricMonoidalComplete.kanComplex_cells_deloopingSpace`). Only the homotopy category
is formed for other simplicial spaces too, and it does not change when their levels are replaced by
Kan complexes (`HigherCat.hoCat.isEquivalence_map_of_levelwise`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.5
Convention: the homotopy fibre is the path-space model `hoPullback`, with both paths running from the end points of the arrow to the chosen points `x` and `y`. This is the source's space of arrows if the levels of `X` are Kan complexes. -/
noncomputable def mapSpace (x y : (X _⦋0⦌) _⦋0⦌) : SSet.{u} :=
  hoPullback
    (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌)

/-- A point `e` of `X_1` lies over the point `(source of e, target of e)` of `X_0 × X_0`. -/
theorem mapSpace.ofEdge_comm (e : (X _⦋1⦌) _⦋0⦌) :
    (SSet.const e : Δ[0] ⟶ X _⦋1⦌) ≫
        lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 Δ[0] ≫ lift (SSet.const (edgeSource X e)) (SSet.const (edgeTarget X e)) := by
  ext : 1 <;> simp [SSet.const_comp]

/-- The point of the space of arrows from the source to the target of `e` given by `e` itself,
with constant paths. -/
noncomputable def mapSpace.ofEdge (e : (X _⦋1⦌) _⦋0⦌) :
    (mapSpace X (edgeSource X e) (edgeTarget X e)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.const e) (mapSpace.ofEdge_comm X e))

/-- The degenerate point of `X_1` on a point `x` of `X_0` lies over the point `(x, x)` of
`X_0 × X_0`. -/
theorem mapSpace.idPoint_comm (x : (X _⦋0⦌) _⦋0⦌) :
    (SSet.const ((X.σ 0).app (op ⦋0⦌) x) : Δ[0] ⟶ X _⦋1⦌) ≫
        lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const x) := by
  have h : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
    fun j => Subsingleton.elim _ _
  ext : 1 <;> simp [SSet.const_comp, SimplicialObject.σ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, h]

/-- The identity arrow of `x`, as a point of the space of arrows from `x` to `x`: the degenerate
point of `X_1` on `x`, with constant paths. -/
noncomputable def mapSpace.idPoint (x : (X _⦋0⦌) _⦋0⦌) : (mapSpace X x x) _⦋0⦌ :=
  SSet.yonedaEquiv
    (hoPullback.lift (a := SSet.const ((X.σ 0).app (op ⦋0⦌) x)) (mapSpace.idPoint_comm X x))

/-- The space of composition witnesses over three points `x`, `y`, `z` of `X_0`: the homotopy
fibre over `(x, y, z)` of the map `X_2 ⟶ X_0 × X_0 × X_0` sending a triangle to its three
vertices. -/
noncomputable def compSpace (x y z : (X _⦋0⦌) _⦋0⦌) : SSet.{u} :=
  hoPullback
    (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
    (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
      Δ[0] ⟶ X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌))

/-- The projection of a triple of points of `X_0` to its first two entries sends `(x, y, z)`
to `(x, y)`. -/
theorem compSpace.first_comm (x y z : (X _⦋0⦌) _⦋0⦌) :
    (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
          Δ[0] ⟶ X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌)) ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const y) := by
  ext : 1 <;> simp

/-- The projection of a triple of points of `X_0` to its last two entries sends `(x, y, z)`
to `(y, z)`. -/
theorem compSpace.second_comm (x y z : (X _⦋0⦌) _⦋0⦌) :
    (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
          Δ[0] ⟶ X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌)) ≫ snd _ _ =
      𝟙 Δ[0] ≫ lift (SSet.const y) (SSet.const z) := by
  ext : 1 <;> simp

/-- The projection of a triple of points of `X_0` to its first and last entries sends
`(x, y, z)` to `(x, z)`. -/
theorem compSpace.composite_comm (x y z : (X _⦋0⦌) _⦋0⦌) :
    (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
          Δ[0] ⟶ X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌)) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const z) := by
  ext : 1 <;> simp

/-- The first arrow of a composition witness: the edge of the triangle from vertex `0` to
vertex `1`. -/
noncomputable def compSpace.first (x y z : (X _⦋0⦌) _⦋0⦌) :
    compSpace X x y z ⟶ mapSpace X x y :=
  hoPullback.map (X.δ 2) _ (lift (fst _ _) (snd _ _ ≫ fst _ _))
    (by
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (compSpace.first_comm X x y z)

/-- The second arrow of a composition witness: the edge of the triangle from vertex `1` to
vertex `2`. -/
noncomputable def compSpace.second (x y z : (X _⦋0⦌) _⦋0⦌) :
    compSpace X x y z ⟶ mapSpace X y z :=
  hoPullback.map (X.δ 0) _ (snd _ _)
    (by
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (compSpace.second_comm X x y z)

/-- The composite arrow of a composition witness: the edge of the triangle from vertex `0` to
vertex `2`. -/
noncomputable def compSpace.composite (x y z : (X _⦋0⦌) _⦋0⦌) :
    compSpace X x y z ⟶ mapSpace X x z :=
  hoPullback.map (X.δ 1) _ (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (by
      ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (compSpace.composite_comm X x y z)

/-- Composition in the homotopy category of a simplicial space, as a relation between path
components of spaces of arrows: `w` is a composite of `u` (from `x` to `y`) and `v` (from `y` to
`z`) when some composition witness over `(x, y, z)` has first arrow in `u`, second arrow in `v`
and composite arrow in `w`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.5
Convention: composition is given by its graph, a relation between classes, `w` being a composite of `u` and `v` when the three are the sides of one triangle; the source's composition map is induced by the same triangles through the Segal equivalence. -/
def IsComposite {x y z : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X x y))
    (v : SSet.π₀ (mapSpace X y z)) (w : SSet.π₀ (mapSpace X x z)) : Prop :=
  ∃ t : (compSpace X x y z) _⦋0⦌,
    SSet.π₀.mk ((compSpace.first X x y z).app (op ⦋0⦌) t) = u ∧
    SSet.π₀.mk ((compSpace.second X x y z).app (op ⦋0⦌) t) = v ∧
    SSet.π₀.mk ((compSpace.composite X x y z).app (op ⦋0⦌) t) = w

/-- An arrow `e` of a simplicial space, a point of `X_1` with source `x` and target `y`, is
invertible when its class in the homotopy category has a left inverse and a right inverse: a
class `g` from `y` to `x` whose composite with `e` is the class of the identity of `x`, and a
class `h` from `y` to `x` such that `e` composed with `h` is the class of the identity of `y`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.7 -/
def IsInvertible (e : (X _⦋1⦌) _⦋0⦌) : Prop :=
  (∃ g : SSet.π₀ (mapSpace X (edgeTarget X e) (edgeSource X e)),
      IsComposite X (SSet.π₀.mk (mapSpace.ofEdge X e)) g
        (SSet.π₀.mk (mapSpace.idPoint X (edgeSource X e)))) ∧
    ∃ h : SSet.π₀ (mapSpace X (edgeTarget X e) (edgeSource X e)),
      IsComposite X h (SSet.π₀.mk (mapSpace.ofEdge X e))
        (SSet.π₀.mk (mapSpace.idPoint X (edgeTarget X e)))

/-- The space of invertible arrows of a simplicial space: the simplicial subset of `X_1` of the
simplices all of whose vertices are invertible arrows.

See more: calaque-scheimbauer-infinity-n-cobordisms p.7
Convention: taken as the full simplicial subset on the invertible points; when the levels are Kan complexes it is a union of path components of `X_1`, as in the source, because invertibility is then constant on path components. -/
def invSpace : (X _⦋1⦌).Subcomplex where
  obj n := {s | ∀ i : Fin (n.unop.len + 1),
    IsInvertible X ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ n.unop i).op s)}
  map {n m} f s hs i := by
    have h := hs (f.unop.toOrderHom i)
    rw [← SimplexCategory.const_comp, op_comp, Functor.map_comp_apply] at h
    exact h

end HigherCat
