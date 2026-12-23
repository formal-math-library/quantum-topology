/-
The diagram on the cube of dimension one that a correspondence determines.
-/
import Canon.Burnside.Bicategory
import Canon.Lemmas.Bicategory.PosetLax
import Canon.Lemmas.Burnside.CubeOrder

/-!
# The diagram of a correspondence on the cube of dimension one

The cube category `2^1` has the vertices `1` and `0` and one morphism `1 ⟶ 0` besides the
identities, so it has no pair of composable morphisms without an identity.  A strictly unitary
lax functor from `2^1` to the Burnside category is therefore the same as two finite sets and a
correspondence between them: there is no composition 2-morphism to choose.

## Main definitions

* `Burnside.cubeArrowFunctor A`: the functor on `2^1` with the source of the correspondence
  `A` at the vertex `1`, its target at the vertex `0`, and `A` on the morphism `1 ⟶ 0`.
-/

universe u

open CategoryTheory Bicategory

namespace Burnside

variable {X Y : FiniteSet.{u}}

/-- The sets of the diagram of a correspondence from `X` to `Y` on the cube `2^1`: the set `X`
at the vertex `1` and the set `Y` at the vertex `0`. -/
def cubeArrowObj (X Y : FiniteSet.{u}) (v : Cube 1) : FiniteSet.{u} :=
  bif v.vertex 0 then X else Y

/-- The correspondence `A` from `X` to `Y`, as a family over the pairs of a coordinate `p` and
a smaller coordinate `q`: the only such pair is `p = 1` and `q = 0`. -/
def cubeArrowMap (A : X ⟶ Y) :
    ∀ p q : Bool, q < p → ((bif p then X else Y) ⟶ (bif q then X else Y))
  | true, false, _ => A
  | true, true, h => absurd h (lt_irrefl _)
  | false, q, h => absurd h (by revert q; decide)

attribute [local instance] Cube.homOrder in
/-- In the order of the cube category `2^1`, a vertex is strictly below another exactly if its
coordinate is the larger one: the morphisms run from `1` to `0`. -/
theorem Cube.lt_iff_one {a b : Cube 1} : a < b ↔ b.vertex 0 < a.vertex 0 := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge]
  change ((∀ i, b.vertex i ≤ a.vertex i) ∧ ¬ ∀ i, a.vertex i ≤ b.vertex i) ↔ _
  rw [Fin.forall_fin_one, Fin.forall_fin_one]

attribute [local instance] Cube.homOrder in
/-- The cube category `2^1` has no pair of composable morphisms without an identity. -/
theorem Cube.not_lt_of_lt_one {a b c : Cube 1} (h₁ : a < b) (h₂ : b < c) : False := by
  have h₁' := Cube.lt_iff_one.1 h₁
  have h₂' := Cube.lt_iff_one.1 h₂
  revert h₁' h₂'
  generalize a.vertex 0 = p
  generalize b.vertex 0 = q
  generalize c.vertex 0 = r
  revert p q r
  decide

attribute [local instance] Cube.homOrder in
/-- The data of the diagram of a correspondence on the cube `2^1`: there are no composable
pairs of strict inequalities, so the sets and the correspondence are all of it. -/
def cubeArrowData (A : X ⟶ Y) : PosetLax.Data (Cube 1) FiniteSet.{u} where
  obj := cubeArrowObj X Y
  map {a b} h := cubeArrowMap A (a.vertex 0) (b.vertex 0) (Cube.lt_iff_one.1 h)
  mapComp h₁ h₂ := (Cube.not_lt_of_lt_one h₁ h₂).elim
  assoc h₁ h₂ _ := (Cube.not_lt_of_lt_one h₁ h₂).elim

attribute [local instance] Cube.homOrder in
/-- The diagram of a correspondence `A` from `X` to `Y` on the cube `2^1`: the strictly unitary
lax functor to the Burnside category with the set `X` at the vertex `1`, the set `Y` at the
vertex `0` and the correspondence `A` on the morphism `1 ⟶ 0`. -/
noncomputable def cubeArrowFunctor (A : X ⟶ Y) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{u} :=
  (cubeArrowData A).toFunctor

/-- The diagram of a correspondence from `X` to `Y` has the set `X` at the vertex `1`. -/
theorem cubeArrowFunctor_obj_one (A : X ⟶ Y) :
    (cubeArrowFunctor A).obj ⟨⟨fun _ => true⟩⟩ = X :=
  rfl

/-- The diagram of a correspondence from `X` to `Y` has the set `Y` at the vertex `0`. -/
theorem cubeArrowFunctor_obj_zero (A : X ⟶ Y) :
    (cubeArrowFunctor A).obj ⟨⟨fun _ => false⟩⟩ = Y :=
  rfl

attribute [local instance] Cube.homOrder in
/-- The diagram of a correspondence `A` sends the morphism `1 ⟶ 0` of the cube to `A`. -/
theorem cubeArrowFunctor_map (A : X ⟶ Y)
    (f : (⟨⟨fun _ => true⟩⟩ : LocallyDiscrete (Cube 1)) ⟶ ⟨⟨fun _ => false⟩⟩) :
    (cubeArrowFunctor A).map f = A :=
  (cubeArrowData A).toFunctor_map_of_lt f (Cube.lt_iff_one.2 (by decide))

end Burnside
