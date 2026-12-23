/-
The L∞ relations of a weighted algebra.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Elliptic
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Leibniz

/-!
# The L∞ relations of a weighted algebra

There are only brackets with one and two arguments, so the relations say that the linear bracket
squares to zero and is a derivation of the other, which satisfies the Jacobi identity.

## Main results

* `BVTheory.WeightedAlgebra.coderivationSquare_bracket`
-/

open Finset (antidiagonal)
open scoped Manifold ContDiff
open FurtherNotions.PolyDifferential FurtherTheory.BVExamples

noncomputable section

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra (n + 1))

/-- The linear bracket squares to zero. -/
theorem bracket_one_applyFirst_one {s : Kernel A.fields 1} (hs : ContDiff ℝ ∞ s) :
    A.bracket 1 (applyFirst (k := 1) (l := 0) (A.bracket 1) s) = 0 := by
  have hu : ContDiff ℝ ∞ fun (x : Rn (n + 1)) (a : Fin A.size) => s (fun _ => x) fun _ => a :=
    contDiff_pi.2 fun a => (contDiff_pi.1 hs _).comp (contDiff_pi.2 fun _ => contDiff_id)
  refine Eq.trans ?_ (A.isEllipticComplex_bracket.apply_apply _ hu.contMDiff)
  have e : ∀ {α : Type} (x : Fin 1 → α) (y : Fin 0 → α),
      (Fin.append x y : Fin (1 + 0) → α) = fun _ => x 0 := fun x y =>
    (Fin.append_right_nil x y rfl).trans (funext fun _ => congrArg x (Subsingleton.elim _ _))
  show A.bracket 1 _ = A.bracket 1 _
  refine congrArg _ (funext fun y => funext fun γ => ?_)
  show A.bracket 1 _ _ _ = A.bracket 1 _ _ _
  refine congrFun (congrFun (congrArg _ (funext fun x => funext fun α => ?_)) _) _
  rw [e, e]

/-- A bracket of a bracket vanishes unless both have one or two arguments. -/
theorem bracket_applyFirst_eq_zero {k l : ℕ} (h : k = 0 ∨ 3 ≤ k ∨ 2 ≤ l)
    (t : Kernel A.fields (k + l)) : A.bracket (1 + l) (applyFirst (A.bracket k) t) = 0 := by
  rcases h with rfl | h | h
  · exact A.bracket_zero_array _
  · rw [A.bracket_eq_zero_of_le h]
    exact A.bracket_zero_array _
  · rw [A.bracket_eq_zero_of_le (k := 1 + l) (by omega)]
    rfl

/-- **The L∞ relations.** -/
theorem coderivationSquare_bracket (m : ℕ) {s : Kernel A.fields m} (hs : IsSmoothKernel s) :
    coderivationSquare A.bracket m s = 0 := by
  have h0 (p : antidiagonal m) (hp : p.1.1 = 0 ∨ 3 ≤ p.1.1 ∨ 2 ≤ p.1.2) :
      ∑ π ∈ shuffles p.1.1 p.1.2, A.bracket (1 + p.1.2) (applyFirst (A.bracket p.1.1)
        (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm s))) = 0 :=
    Finset.sum_eq_zero fun π _ => A.bracket_applyFirst_eq_zero hp _
  have hs' := isSmoothKernel_iff_contDiff.1 hs
  unfold coderivationSquare
  match m with
  | 0 => exact Finset.sum_eq_zero fun p _ => h0 p (by have := Finset.mem_antidiagonal.mp p.2; omega)
  | 1 =>
    have hu : (Finset.univ : Finset (antidiagonal 1)) =
      {⟨(0, 1), by decide⟩, ⟨(1, 0), by decide⟩} := by decide
    have h10 : ∑ π ∈ shuffles 1 0, A.bracket 1 (applyFirst (k := 1) (l := 0) (A.bracket 1)
        (reindex π s)) = 0 := by
      rw [show shuffles 1 0 = {1} by decide, Finset.sum_singleton, reindex_one]
      exact A.bracket_one_applyFirst_one hs'
    rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]
    exact (congrArg₂ (· + ·) (h0 _ (by simp)) h10).trans (add_zero 0)
  | 2 =>
    have hu : (Finset.univ : Finset (antidiagonal 2)) =
      {⟨(0, 2), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 0), by decide⟩} := by decide
    have h11 : ∑ π ∈ shuffles 1 1, A.bracket 2 (applyFirst (k := 1) (l := 1) (A.bracket 1)
        (reindex π s)) + ∑ π ∈ shuffles 2 0, A.bracket 1 (applyFirst (k := 2) (l := 0)
          (A.bracket 2) (reindex π s)) = 0 := by
      rw [show shuffles 1 1 = {1, Equiv.swap 0 1} by decide, show shuffles 2 0 = {1} by decide,
        Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton, reindex_one]
      exact funext fun x => funext fun a => A.leibniz hs' x a
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    exact (congrArg₂ (· + ·) (h0 _ (by simp)) h11).trans (add_zero 0)
  | 3 =>
    have hu : (Finset.univ : Finset (antidiagonal 3)) = {⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩,
      ⟨(2, 1), by decide⟩, ⟨(3, 0), by decide⟩} := by decide
    have h21 : ∑ π ∈ shuffles 2 1, A.bracket 2 (applyFirst (k := 2) (l := 1) (A.bracket 2)
        (reindex π s)) = 0 := by
      rw [show shuffles 2 1 = {1, Equiv.swap 1 2, (finRotate 3).symm} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        reindex_one]
      exact funext fun x => funext fun e => A.jacobi hs' x e
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    exact (congrArg₂ (· + ·) (h0 _ (by simp)) (congrArg₂ (· + ·) (h0 _ (by simp))
      (congrArg₂ (· + ·) h21 (h0 _ (by simp))))).trans (by simp)
  | m + 4 =>
    exact Finset.sum_eq_zero fun p _ => h0 p (by have := Finset.mem_antidiagonal.mp p.2; omega)

end BVTheory.WeightedAlgebra
