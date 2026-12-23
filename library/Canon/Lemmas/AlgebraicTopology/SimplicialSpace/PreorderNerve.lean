/-
The nerve of a preorder as a simplicial space with discrete levels.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.DiscreteLevels
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.TwoCell
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The nerve of a preorder as a simplicial space

The nerve of a preorder `P`, each of its levels with the discrete topology, is a simplicial
space in whose levels every path is constant.  It is a Segal space, its invertible edges are the
pairs `a ≤ b` with `b ≤ a`, and it is complete exactly when `P` is antisymmetric.

## Main statements

* `CategoryTheory.SimplicialObject.isSegalSpace_preorderNerveSpace`
* `CategoryTheory.SimplicialObject.isComplete_preorderNerveSpace_iff`
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace CategoryTheory.SimplicialObject

variable (P : Type u) [Preorder P]

/-- The nerve of a preorder, each level with the discrete topology, as a simplicial space. -/
abbrev preorderNerveSpace : SimplicialObject TopCat.{u} :=
  discreteSpace (nerve P)

namespace preorderNerveSpace

variable {P}

/-- A simplex of the nerve: a chain of the preorder. -/
def chain {k : ℕ} (v : (preorderNerveSpace P) _⦋k⦌) : Fin (k + 1) ⥤ P := v

/-- A chain of the preorder as a simplex of the nerve. -/
def ofMonotone {k : ℕ} {F : Fin (k + 1) → P} (hF : Monotone F) : (preorderNerveSpace P) _⦋k⦌ :=
  (hF.functor : Fin (k + 1) ⥤ P)

/-- A simplex of the nerve is determined by its vertices. -/
theorem ext {k : ℕ} {s t : (preorderNerveSpace P) _⦋k⦌}
    (h : ∀ j, (chain s).obj j = (chain t).obj j) : s = t :=
  (CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _ : chain s = chain t)

end preorderNerveSpace

open preorderNerveSpace

variable {P}

/-- The nerve of a preorder with discrete levels is a Segal space. -/
theorem isSegalSpace_preorderNerveSpace : (preorderNerveSpace P).IsSegalSpace :=
  isSegalSpace_discreteSpace_of_isStrictSegal (nerve P)

/-- The nerve of a preorder with discrete levels is complete exactly when the preorder is
antisymmetric: its invertible edges are the pairs `a ≤ b` with `b ≤ a`. -/
theorem isComplete_preorderNerveSpace_iff :
    (preorderNerveSpace P).IsComplete ↔ ∀ a b : P, a ≤ b → b ≤ a → a = b := by
  constructor
  · intro hX a b hab hba
    have hmono₂ : ∀ x y : P, x ≤ y → Monotone ![x, y] := fun x y hxy =>
      Fin.monotone_iff_le_succ.2 fun i => by
        fin_cases i
        exact hxy
    have hmono₃ : ∀ x y : P, x ≤ y → y ≤ x → Monotone ![x, y, x] := fun x y hxy hyx =>
      Fin.monotone_iff_le_succ.2 fun i => by
        fin_cases i
        · exact hxy
        · exact hyx
    have hinv : (preorderNerveSpace P).IsInvertible (ofMonotone (hmono₂ a b hab)) := by
      refine isInvertible_of_faces (g := ofMonotone (hmono₂ b a hba)) ?_ ?_
        (ofMonotone (hmono₃ a b hab hba)) (ofMonotone (hmono₃ b a hba hab)) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals exact ext fun j => by fin_cases j <;> rfl
    obtain ⟨x, hx⟩ := exists_σ_eq_of_isComplete discreteSpace.eq_of_joined hX hinv
    have h0 := congrArg (fun v : (preorderNerveSpace P) _⦋1⦌ => (chain v).obj 0) hx
    have h1 := congrArg (fun v : (preorderNerveSpace P) _⦋1⦌ => (chain v).obj 1) hx
    exact h0.symm.trans h1
  · intro hP
    refine isComplete_of_forall_joined_eq discreteSpace.eq_of_joined fun f hf => ?_
    obtain ⟨g, h₁, h₀⟩ := exists_reverse_of_isInvertible discreteSpace.eq_of_joined hf
    have e₁ : (chain g).obj 0 = (chain f).obj 1 := congrArg (fun v => (chain v).obj 0) h₁
    have e₀ : (chain g).obj 1 = (chain f).obj 0 := congrArg (fun v => (chain v).obj 0) h₀
    have hf01 : (chain f).obj 0 ≤ (chain f).obj 1 := (chain f).monotone (by decide)
    have hg01 : (chain g).obj 0 ≤ (chain g).obj 1 := (chain g).monotone (by decide)
    rw [e₁, e₀] at hg01
    have heq := hP _ _ hf01 hg01
    refine ⟨(preorderNerveSpace P).δ 1 f, ext fun j => ?_⟩
    fin_cases j
    · rfl
    · exact heq

end CategoryTheory.SimplicialObject
