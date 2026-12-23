/-
Formal functionals on tuples of entries.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Linear
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Contraction

/-!
# Formal functionals on tuples

* `BVBFV.formalFunctionals_ofFn_cons`: any entry of a tuple may be moved to the front.
* `BVBFV.entryMultilinear`: a formal functional as a multilinear map of its first entries.
-/

open Finset Function

universe u w

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}}

/-- The sum of the degrees of a tuple. -/
theorem listDegree_ofFn {k : ℕ} (v : Fin k → W.Point) :
    W.listDegree (List.ofFn v) = ∑ i, W.degree (v i).1 := by
  simp [GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn]

/-- The degree before an entry depends only on the parts of the entries. -/
theorem listDegree_take_congr {k : ℕ} {v v' : Fin k → W.Point}
    (h : ∀ i, W.degree (v i).1 = W.degree (v' i).1) (j : ℕ) :
    W.listDegree ((List.ofFn v).take j) = W.listDegree ((List.ofFn v').take j) := by
  simp [GradedSpace.listDegree, List.map_take, List.map_ofFn, Function.comp_def, h]

/-- **Any entry of a tuple may be moved to the front.** -/
theorem formalFunctionals_ofFn_cons {R : Type w} [CommRing R] [Algebra ℝ R] :
    ∀ {k : ℕ} {f : List W.Point → R}, f ∈ formalFunctionals W R →
      ∀ (v : Fin (k + 1) → W.Point) (i : Fin (k + 1)) (c : List W.Point),
        f (List.ofFn v ++ c) =
          koszulSign R (W.listDegree ((List.ofFn v).take (i : ℕ))) (W.degree (v i).1) *
            f (v i :: (List.ofFn (fun j => v (i.succAbove j)) ++ c))
  | k, f, hf, v, i, c => by
    refine i.cases ?_ fun i => ?_
    · simp [GradedSpace.listDegree, List.ofFn_succ]
    · cases k with
      | zero => exact i.elim0
      | succ k =>
        have hrec := formalFunctionals_ofFn_cons (insertion_mem hf (v 0))
          (fun j => v j.succ) i c
        simp only [insertion] at hrec
        rw [List.ofFn_succ, List.cons_append, hrec,
          show f (v 0 :: v i.succ :: (List.ofFn (fun j => v (i.succAbove j).succ) ++ c)) =
            koszulSign R (W.degree (v 0).1) (W.degree (v i.succ).1) *
              f (v i.succ :: v 0 :: (List.ofFn (fun j => v (i.succAbove j).succ) ++ c)) from
            hf.2.2 [] _ _ _, Fin.val_succ, List.take_succ_cons, listDegree_cons,
          koszulSign_add_left, List.ofFn_succ (f := fun j => v (i.succ.succAbove j))]
        simp only [Fin.succ_succAbove_succ, Fin.succAbove_of_castSucc_lt i.succ 0 (by simp [Fin.lt_def]),
          Fin.castSucc_zero, List.cons_append]
        ring

/-- A formal functional as a multilinear map of the first entries. -/
def entryMultilinear {k : ℕ} {B : Fin k → Type*} [∀ i, AddCommGroup (B i)]
    [∀ i, Module ℝ (B i)] {f : List W.Point → ℂ} (hf : f ∈ formalFunctionals W ℂ)
    (idx : Fin k → W.Index) (e : ∀ i, B i →ₗ[ℝ] W.space (idx i)) (c : List W.Point) :
    MultilinearMap ℝ B ℂ :=
  haveI key : ∀ [DecidableEq (Fin k)] (m : ∀ i, B i) (i : Fin k) (x : B i),
      ∃ (a : ℂ) (r : List W.Point), ∀ y, f ((List.ofFn fun j =>
        (⟨idx j, e j (update m i y j)⟩ : W.Point)) ++ c) = a * f (⟨idx i, e i y⟩ :: r) := by
    intro _ m i _
    cases k with
    | zero => exact i.elim0
    | succ k =>
      refine ⟨koszulSign ℂ (W.listDegree ((List.ofFn fun j =>
          (⟨idx j, e j (m j)⟩ : W.Point)).take (i : ℕ))) (W.degree (idx i)),
        (List.ofFn fun j => (⟨idx (i.succAbove j), e _ (m (i.succAbove j))⟩ : W.Point)) ++ c,
        fun y => ?_⟩
      rw [formalFunctionals_ofFn_cons hf _ i, update_self]
      simp only [update_of_ne (Fin.succAbove_ne i _)]
      refine congrArg (· * _) (congrArg (koszulSign ℂ · _) ?_)
      exact listDegree_take_congr (v := fun j => (⟨idx j, e j (update m i y j)⟩ : W.Point))
        (v' := fun j => (⟨idx j, e j (m j)⟩ : W.Point)) (fun _ => rfl) _
  { toFun := fun J => f ((List.ofFn fun j => (⟨idx j, e j (J j)⟩ : W.Point)) ++ c)
    map_update_add' := fun m i x y => by
      obtain ⟨a, r, h⟩ := key m i x
      rw [h, h, h, map_add, ← mul_add]
      exact congrArg _ (hf.1 [] r _ _ _)
    map_update_smul' := fun m i s x => by
      obtain ⟨a, r, h⟩ := key m i x
      rw [h, h, map_smul, ← mul_smul_comm]
      exact congrArg _ (hf.2.1 [] r _ s _) }

/-- The product with a linear functional commutes with finite linear combinations. -/
theorem mul_linear_sum {R : Type w} [CommRing R] {L : List W.Point → R} {m : ℤ}
    (hL : IsLinearFunctional L m) {σ : Type*} (s : Finset σ) (a : σ → R)
    (g : σ → List W.Point → R) (l : List W.Point) :
    mul L (fun k => ∑ t ∈ s, a t * g t k) l = ∑ t ∈ s, a t * mul L (g t) l := by
  induction l generalizing g with
  | nil => simp [mul_linear_nil hL]
  | cons y l ih =>
    simp only [mul_linear_cons hL, mul_add, sum_add_distrib, mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => mul_left_comm _ _ _) ?_
    rw [show (insertion y fun k => ∑ t ∈ s, a t * g t k) =
      fun k => ∑ t ∈ s, a t * insertion y (g t) k from rfl, ih, mul_sum]
    exact sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- A linear functional vanishes on the entries of the other parity. -/
theorem IsLinearFunctional.apply_eq_zero_or_parity {L : List W.Point → ℂ} {m : ℤ}
    (hL : IsLinearFunctional L m) (y : W.Point) :
    L [y] = 0 ∨ ∀ b, koszulSign ℂ b (W.degree y.1) = koszulSign ℂ b m := by
  refine or_iff_not_imp_left.2 fun hne b => mul_right_cancel₀ hne ?_
  have h := congrFun (hL.2 b) [y]
  simpa [twist, GradedSpace.listDegree] using h

/-- The product with a linear functional at a list uses the other factor only on lists shorter by
one and of the parity left. -/
theorem mul_linear_congr_degree {L : List W.Point → ℂ} {m : ℤ}
    (hL : IsLinearFunctional L m) {g g' : List W.Point → ℂ} (l : List W.Point)
    (h : ∀ k : List W.Point, k.length + 1 = l.length →
      (∀ b, koszulSign ℂ b (W.listDegree k) = koszulSign ℂ b (W.listDegree l + m)) → g k = g' k) :
    mul L g l = mul L g' l := by
  induction l generalizing g g' with
  | nil => simp [mul_linear_nil hL]
  | cons y l ih =>
    simp only [mul_linear_cons hL]
    refine congrArg₂ (· + ·) ?_
      (congrArg _ (ih fun k hk hdeg => h (y :: k) (by simp [hk]) fun b => ?_))
    · rcases hL.apply_eq_zero_or_parity y with hy | hy
      · simp [hy]
      · refine congrArg _ (h l rfl fun b => ?_)
        rw [listDegree_cons, koszulSign_add_right, koszulSign_add_right, hy b, mul_right_comm,
          koszulSign_mul_self, one_mul]
    · rw [listDegree_cons, koszulSign_add_right, hdeg b, listDegree_cons, add_assoc,
        koszulSign_add_right b (W.degree y.1)]

end BVBFV
