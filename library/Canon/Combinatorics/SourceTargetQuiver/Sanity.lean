import Canon.Combinatorics.SourceTargetQuiver
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FinCases

/-!
# Tests for quivers given by source and target maps

Examples: the Kronecker quiver (two parallel arrows), the Jordan quiver (one loop), the linear
quiver of type `A` and the quiver `∗ ⇒ ∗` that indexes quivers themselves; the sets of vertices and
arrows may be infinite or empty. Arrow counts, and the translation to and from Mathlib's `Quiver`,
which loses nothing in either direction.
-/

namespace SourceTargetQuiver

universe u v

/-- The Kronecker quiver: two vertices `0`, `1` and two arrows, both from `0` to `1`. -/
abbrev kronecker : SourceTargetQuiver where
  I₀ := Fin 2
  I₁ := Fin 2
  s _ := 0
  t _ := 1

/-- The Jordan quiver: one vertex and one arrow, a loop. -/
abbrev jordan : SourceTargetQuiver where
  I₀ := Unit
  I₁ := Unit
  s _ := ()
  t _ := ()

/-- The linear quiver `0 → 1 → ⋯ → n` of type `A_{n+1}`: the arrow `i` goes from `i` to `i + 1`. -/
abbrev linear (n : ℕ) : SourceTargetQuiver where
  I₀ := Fin (n + 1)
  I₁ := Fin n
  s := Fin.castSucc
  t := Fin.succ

/-- The two arrows of the Kronecker quiver are distinct and have the same source and target. -/
theorem kronecker_parallel :
    (0 : kronecker.I₁) ≠ 1 ∧ kronecker.s 0 = kronecker.s 1 ∧ kronecker.t 0 = kronecker.t 1 :=
  ⟨by decide, rfl, rfl⟩

/-- Distinct arrows may share their source and their target. -/
theorem exists_parallel_arrows :
    ∃ Q : SourceTargetQuiver.{0, 0}, ∃ e₁ e₂ : Q.I₁, e₁ ≠ e₂ ∧ Q.s e₁ = Q.s e₂ ∧ Q.t e₁ = Q.t e₂ :=
  ⟨kronecker, 0, 1, kronecker_parallel⟩

/-- An arrow may be a loop. -/
theorem exists_loop : ∃ Q : SourceTargetQuiver.{0, 0}, ∃ e : Q.I₁, Q.s e = Q.t e :=
  ⟨jordan, (), rfl⟩

/-- A quiver may have a vertex that no arrow touches and, with the same vertices, no arrow at
all. -/
theorem exists_isolated_vertex :
    ∃ Q : SourceTargetQuiver.{0, 0}, ∃ a : Q.I₀, ∀ e : Q.I₁, Q.s e ≠ a ∧ Q.t e ≠ a :=
  ⟨⟨Unit, Empty, Empty.elim, Empty.elim⟩, (), fun e => e.elim⟩

/-- A quiver may be infinite: the ray `0 → 1 → 2 → ⋯` has infinitely many vertices and arrows. -/
theorem exists_infinite : ∃ Q : SourceTargetQuiver.{0, 0}, Infinite Q.I₀ ∧ Infinite Q.I₁ :=
  ⟨⟨ℕ, ℕ, id, Nat.succ⟩, inferInstanceAs (Infinite ℕ), inferInstanceAs (Infinite ℕ)⟩

/-- The empty quiver: the sets of vertices and of arrows may be empty. -/
theorem exists_isEmpty : ∃ Q : SourceTargetQuiver.{0, 0}, IsEmpty Q.I₀ ∧ IsEmpty Q.I₁ :=
  ⟨⟨Empty, Empty, id, id⟩, inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩

/-- The source and the target of an arrow are unrelated data: the Kronecker quiver and its
opposite have the same vertices and arrows, and differ. -/
theorem kronecker_ne_swap :
    kronecker ≠ ⟨kronecker.I₀, kronecker.I₁, kronecker.t, kronecker.s⟩ := by
  intro h
  have h0 : kronecker.s = kronecker.t := by
    injection h
  exact absurd (congrFun h0 (0 : Fin 2)) (by decide)

/-- No arrow of the linear quiver is a loop. -/
theorem linear_s_ne_t (n : ℕ) (e : (linear n).I₁) : (linear n).s e ≠ (linear n).t e :=
  (Fin.castSucc_lt_succ (i := e)).ne

/-- In the linear quiver the target of an arrow is the source of the next one. -/
theorem linear_t_castSucc (n : ℕ) (e : Fin n) :
    (linear (n + 1)).t e.castSucc = (linear (n + 1)).s e.succ :=
  Fin.ext rfl

/-- An arrow of the linear quiver is determined by its source. -/
theorem linear_s_injective (n : ℕ) : Function.Injective (linear n).s :=
  Fin.castSucc_injective n

instance (Q : SourceTargetQuiver.{u, v}) [Fintype Q.I₁] [DecidableEq Q.I₀] (a b : Q.I₀) :
    Fintype (Q.Hom a b) :=
  inferInstanceAs (Fintype {e : Q.I₁ // Q.s e = a ∧ Q.t e = b})

/-- The Kronecker quiver has two arrows from `0` to `1`. -/
theorem card_kronecker_hom_zero_one : Fintype.card (kronecker.Hom 0 1) = 2 := by
  decide

/-- The Kronecker quiver has no arrow from `1` to `0`, and no loop. -/
theorem card_kronecker_hom_other :
    Fintype.card (kronecker.Hom 1 0) = 0 ∧ Fintype.card (kronecker.Hom 0 0) = 0 ∧
      Fintype.card (kronecker.Hom 1 1) = 0 := by
  decide

/-- The Jordan quiver has exactly one arrow, from its vertex to itself. -/
theorem card_jordan_hom : Fintype.card (jordan.Hom () ()) = 1 := by
  decide

/-- The linear quiver `0 → 1 → 2` has one arrow from `0` to `1`, one from `1` to `2`, none from
`0` to `2` and none backwards. -/
theorem card_linear_two_hom :
    Fintype.card ((linear 2).Hom 0 1) = 1 ∧ Fintype.card ((linear 2).Hom 1 2) = 1 ∧
      Fintype.card ((linear 2).Hom 0 2) = 0 ∧ Fintype.card ((linear 2).Hom 1 0) = 0 := by
  decide

/-- Every arrow lies in exactly one of the types `Q.Hom a b`: the arrows of `Q` are the disjoint
union of these types over all pairs of vertices. -/
def arrowEquivSigma (Q : SourceTargetQuiver.{u, v}) : Q.I₁ ≃ Σ a b : Q.I₀, Q.Hom a b where
  toFun e := ⟨Q.s e, Q.t e, e, rfl, rfl⟩
  invFun x := x.2.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a, b, e, rfl, rfl⟩
    rfl

/-- Under `arrowEquivSigma`, the source and target maps are the two projections. -/
theorem arrowEquivSigma_fst (Q : SourceTargetQuiver.{u, v}) (e : Q.I₁) :
    (Q.arrowEquivSigma e).1 = Q.s e ∧ (Q.arrowEquivSigma e).2.1 = Q.t e :=
  ⟨rfl, rfl⟩

/-- The quadruple of a Mathlib quiver on `V`: the vertices are `V`, the arrows are the triples of
`Quiver.Total V`, that is a source, a target and an arrow between them. -/
def ofQuiver (V : Type u) [Quiver.{v} V] : SourceTargetQuiver.{u, max u v} where
  I₀ := V
  I₁ := Quiver.Total V
  s e := e.left
  t e := e.right

/-- The arrows `a ⟶ b` of the Mathlib quiver of `Q` are the arrows of `Q` from `a` to `b`. -/
theorem toQuiver_hom (Q : SourceTargetQuiver.{u, v}) (a b : Q.I₀) :
    @Quiver.Hom Q.I₀ Q.toQuiver a b = Q.Hom a b :=
  rfl

/-- For a Mathlib quiver on `V`, the arrows from `a` to `b` of its quadruple are the arrows
`a ⟶ b`. -/
def ofQuiverHomEquiv (V : Type u) [Quiver.{v} V] (a b : V) : (ofQuiver V).Hom a b ≃ (a ⟶ b) where
  toFun x := Quiver.homOfEq x.1.hom x.2.1 x.2.2
  invFun f := ⟨⟨a, b, f⟩, rfl, rfl⟩
  left_inv := by
    rintro ⟨⟨a', b', f⟩, rfl, rfl⟩
    rfl
  right_inv _ := rfl

/-- Going from a quadruple to a Mathlib quiver and back gives the same vertices, and between any
two of them arrows in bijection with the original ones. -/
def ofQuiverToQuiverHomEquiv (Q : SourceTargetQuiver.{u, v}) (a b : Q.I₀) :
    (@ofQuiver Q.I₀ Q.toQuiver).Hom a b ≃ Q.Hom a b :=
  @ofQuiverHomEquiv Q.I₀ Q.toQuiver a b

/-- The vertices of the quadruple of a Mathlib quiver on `V` are `V`, and an arrow `f : a ⟶ b`
has source `a` and target `b`. -/
theorem ofQuiver_s_t (V : Type u) [Quiver.{v} V] (a b : V) (f : a ⟶ b) :
    (ofQuiver V).I₀ = V ∧ (ofQuiver V).s ⟨a, b, f⟩ = a ∧ (ofQuiver V).t ⟨a, b, f⟩ = b :=
  ⟨rfl, rfl, rfl⟩

end SourceTargetQuiver
