import Canon.HigherCat.EquivariantContinuousMaps
import Canon.Lemmas.HigherCat.EquivariantContinuousValues
import Mathlib.Algebra.Group.Action.End
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order

/-!
# Tests of the simplicial set of continuous equivariant maps

* Its vertices are the continuous equivariant maps, and a continuous family of them is a simplex.
* For the permutations of the booleans negation is a vertex, no constant map is, and there are
  exactly two vertices.
* Out of a locally compact space they form the singular complex of the space of equivariant maps
  with the compact-open topology, and out of the group the singular complex of the target.
* Out of the line, a free contractible space for the integers, into a space with the trivial
  action the vertices are the loops, the homotopy fixed points of a trivial action.
* Passing to singular complexes composes simplices with the map, pointwise in the parameter; it
  is injective in every dimension, and out of the group itself bijective.
-/

namespace HigherCat

namespace EquivariantContinuousMapsSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord

universe u

/-- The extended simplex of dimension zero is a point. -/
theorem subsingleton_extSimplex_zero (s t : ExtSimplex 0) : s = t := by
  refine Subtype.ext (funext fun i => ?_)
  have hs := s.2
  have ht := t.2
  rw [Fin.sum_univ_one] at hs ht
  obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
  rw [hs, ht]

/-- The vertices are the continuous equivariant maps. -/
theorem bijective_vertices (G P Y : Type u) [Group G] [TopologicalSpace P] [TopologicalSpace Y]
    [MulAction G P] [MulAction G Y] :
    Function.Bijective fun f : {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p} =>
      (⟨f.1.comp ContinuousMap.fst, fun g p _ => f.2 g p⟩ :
        (equivariantContinuousMaps G P Y).obj (op ⦋0⦌)) := by
  constructor
  · intro f f' h
    refine Subtype.ext (ContinuousMap.ext fun p => ?_)
    exact congrArg (fun x : (equivariantContinuousMaps G P Y).obj (op ⦋0⦌) =>
      x.1 (p, ExtSimplex.vertex 0)) h
  · intro x
    refine ⟨⟨x.1.comp ((ContinuousMap.id P).prodMk (ContinuousMap.const P (ExtSimplex.vertex 0))),
      fun g p => x.2 g p _⟩, Subtype.ext (ContinuousMap.ext fun ⟨p, s⟩ => ?_)⟩
    show x.1 (p, ExtSimplex.vertex 0) = x.1 (p, s)
    rw [subsingleton_extSimplex_zero s (ExtSimplex.vertex 0)]

/-- For the trivial group every continuous family is a simplex. -/
theorem mem_of_trivial (P Y : Type u) [TopologicalSpace P] [TopologicalSpace Y]
    [MulAction PUnit.{u + 1} P] [MulAction PUnit.{u + 1} Y] (n : SimplexCategoryᵒᵖ)
    (f : C(P × ExtSimplex n.unop.len, Y)) :
    ∃ x : (equivariantContinuousMaps PUnit.{u + 1} P Y).obj n, x.1 = f :=
  ⟨⟨f, fun g p s => by rw [show g = 1 from rfl, one_smul, one_smul]⟩, rfl⟩

/-- Negation commutes with the permutations of the booleans, and no constant map does: there are
vertices and none of them is constant. -/
theorem bool_vertices :
    Nonempty ((equivariantContinuousMaps (Equiv.Perm Bool) Bool Bool).obj (op ⦋0⦌)) ∧
      ∀ x : (equivariantContinuousMaps (Equiv.Perm Bool) Bool Bool).obj (op ⦋0⦌),
        ∀ s : ExtSimplex 0, x.1 (true, s) ≠ x.1 (false, s) := by
  refine ⟨⟨⟨(⟨not, continuous_of_discreteTopology⟩ : C(Bool, Bool)).comp ContinuousMap.fst,
    fun g p _ => ?_⟩⟩, fun x s h => ?_⟩
  · show (!(g p)) = g (!p)
    have h : g (!p) ≠ g p := g.injective.ne (by cases p <;> decide)
    revert h
    cases g (!p) <;> cases g p <;> decide
  · have h' := x.2 (Equiv.swap true false) true s
    rw [show (Equiv.swap true false) • true = false from Equiv.swap_apply_left true false,
      ← h] at h'
    revert h'
    cases x.1 (true, s) <;> simp

/-- Passing to singular complexes, a family sends a simplex of the source along an operator `b`
to its values on the simplex and on the image of the parameter under `b`. -/
theorem toEquivariantHom_app (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (P Y : Type u) [TopologicalSpace P] [TopologicalSpace Y] [MulAction G P] [MulAction G Y]
    [ContinuousSMul G P] [ContinuousSMul G Y] {n c : SimplexCategoryᵒᵖ}
    (f : (equivariantContinuousMaps G P Y).obj n) (b : n ⟶ c)
    (σ : C(ExtSimplex c.unop.len, P)) (s : ExtSimplex c.unop.len) :
    (show C(ExtSimplex c.unop.len, Y) from
      ((equivariantContinuousMaps.toEquivariantHom G P Y).app n f).1.app c b σ) s =
      f.1 (σ s, extSimplexMap b.unop s) :=
  rfl

/-- For the permutations of the booleans there are exactly two vertices, the identity and
negation, of the four continuous maps. -/
theorem bool_card_vertices :
    Nat.card ((equivariantContinuousMaps (Equiv.Perm Bool) Bool Bool).obj (op ⦋0⦌)) = 2 := by
  have e := Equiv.ofBijective _ (bijective_vertices (Equiv.Perm Bool) Bool Bool)
  have hf : {φ : C(Bool, Bool) // ∀ (g : Equiv.Perm Bool) (p : Bool), φ (g • p) = g • φ p} ≃
      {φ : Bool → Bool // ∀ (g : Equiv.Perm Bool) (p : Bool), φ (g p) = g (φ p)} :=
    { toFun := fun φ => ⟨φ.1, φ.2⟩
      invFun := fun φ => ⟨⟨φ.1, continuous_of_discreteTopology⟩, φ.2⟩ }
  refine (Nat.card_congr e).symm.trans ?_
  rw [Nat.card_congr hf, Nat.card_eq_fintype_card]
  decide

/-- Out of a point the vertices are the fixed points of the target, and the permuted booleans
have none. -/
theorem isEmpty_point :
    IsEmpty ((equivariantContinuousMaps (Equiv.Perm Bool) (Fin 0 → Bool) Bool).obj
      (op ⦋0⦌)) := by
  refine ⟨fun x => ?_⟩
  have h := x.2 (Equiv.swap true false) Fin.elim0 (ExtSimplex.vertex 0)
  rw [show (Equiv.swap true false) • (Fin.elim0 : Fin 0 → Bool) = Fin.elim0 from
    funext fun i => i.elim0] at h
  revert h
  cases x.1 (Fin.elim0, ExtSimplex.vertex 0) <;> simp

/-- For a locally compact source the simplicial set is the singular complex of the space of
equivariant maps with the compact-open topology: the exponential law of the convention. -/
theorem iso_singular (G P Y : Type u) [Group G] [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace Y] [MulAction G P] [MulAction G Y] :
    Nonempty (equivariantContinuousMaps G P Y ≅ ContinuousMap.yonedaPresheaf extSimplexTop
      {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p}) :=
  equivariantContinuousMaps.nonempty_iso_singular G P Y

/-- Out of the group itself, by evaluation at `1`, it is the singular complex of the target. -/
theorem iso_singular_self (G Y : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    Nonempty (equivariantContinuousMaps G G Y ≅ ContinuousMap.yonedaPresheaf extSimplexTop Y) :=
  equivariantContinuousMaps.nonempty_iso_singular_self G Y

/-- The integers translate the line. -/
local instance : MulAction (Multiplicative ℤ) ℝ where
  smul g t := (g.toAdd : ℝ) + t
  one_smul t := by show ((0 : ℤ) : ℝ) + t = t; simp
  mul_smul g h t := by
    show ((g.toAdd + h.toAdd : ℤ) : ℝ) + t = (g.toAdd : ℝ) + ((h.toAdd : ℝ) + t)
    push_cast
    ring

/-- The line is a free contractible space for the integers, so into a space with the trivial
action the vertices are the homotopy fixed points of the source: the loops. -/
theorem vertices_line (Y : Type) [TopologicalSpace Y] :
    let _ : MulAction (Multiplicative ℤ) Y :=
      { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    Nonempty ((equivariantContinuousMaps (Multiplicative ℤ) ℝ Y).obj (op ⦋0⦌) ≃
      C(AddCircle (1 : ℝ), Y)) := by
  intro _
  have hper : ∀ φ : {φ : C(ℝ, Y) // ∀ (g : Multiplicative ℤ) (t : ℝ), φ (g • t) = g • φ t},
      Function.Periodic φ.1 1 := fun φ t => by
    have h := φ.2 (Multiplicative.ofAdd 1) t
    change φ.1 (((1 : ℤ) : ℝ) + t) = φ.1 t at h
    rwa [Int.cast_one, add_comm] at h
  exact ⟨(Equiv.ofBijective _ (bijective_vertices (Multiplicative ℤ) ℝ Y)).symm.trans
    { toFun := fun φ => ⟨(hper φ).lift, continuous_quot_lift _ φ.1.continuous⟩
      invFun := fun l => ⟨l.comp ⟨((↑) : ℝ → AddCircle (1 : ℝ)), continuous_quot_mk⟩,
        fun g t => by
          show l (((g.toAdd : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) = l (t : AddCircle (1 : ℝ))
          refine congrArg l ?_
          rw [AddCircle.coe_add, add_eq_right, AddCircle.coe_eq_zero_iff]
          exact ⟨g.toAdd, by simp⟩⟩
      left_inv := fun φ => Subtype.ext (ContinuousMap.ext fun t => rfl)
      right_inv := fun l => ContinuousMap.ext fun x => by
        induction x using QuotientAddGroup.induction_on
        rfl }⟩

/-- Passing to singular complexes is injective in every dimension. -/
theorem injective_toEquivariantHom (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (P Y : Type u) [TopologicalSpace P] [TopologicalSpace Y]
    [MulAction G P] [MulAction G Y] [ContinuousSMul G P] [ContinuousSMul G Y]
    (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((equivariantContinuousMaps.toEquivariantHom G P Y).app n) :=
  equivariantContinuousMaps.toEquivariantHom_app_injective G P Y n

/-- Out of the group itself passing to singular complexes is bijective in every dimension. -/
theorem bijective_toEquivariantHom_self (G Y : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((equivariantContinuousMaps.toEquivariantHom G G Y).app n) :=
  equivariantContinuousMaps.toEquivariantHom_app_bijective_self G Y n

end EquivariantContinuousMapsSanity

end HigherCat
