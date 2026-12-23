/-
Products with linear functionals, and quadratic functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal
import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear and quadratic functionals

A functional supported on lists of one entry is linear; multiplied by another functional it is
the signed sum over the entries.  The derivatives of an even quadratic functional are linear, and
this determines its exponential entry by entry.

## Main results

* `BVBFV.mul_linear_cons`, `BVBFV.mul_linear_append`, `BVBFV.mul_linear_ofFn`.
* `BVBFV.exp_cons_append`: one step of the exponential of a quadratic functional.
* `BVBFV.exp_eq_zero_of_isotropic`: the exponential on isotropic entries.
-/

universe u w

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R]

/-- The functional `L` is linear and of parity `m`. -/
def IsLinearFunctional (L : List W.Point → R) (m : ℤ) : Prop :=
  (∀ l, l.length ≠ 1 → L l = 0) ∧ ∀ b, twist b L = koszulSign R b m • L

/-- The product of a linear functional with another at the empty list. -/
theorem mul_linear_nil {L : List W.Point → R} {m : ℤ} (hL : IsLinearFunctional L m)
    (g : List W.Point → R) : mul L g [] = 0 := by
  rw [mul_nil, hL.1 [] (by simp), zero_mul]

/-- The product of a linear functional with another on a longer list. -/
theorem mul_linear_cons {L : List W.Point → R} {m : ℤ} (hL : IsLinearFunctional L m)
    (g : List W.Point → R) (y : W.Point) (l : List W.Point) :
    mul L g (y :: l) =
      L [y] * g l + koszulSign R m (W.degree y.1) * mul L (insertion y g) l := by
  have h : insertion y L = L [y] • (one : List W.Point → R) := by
    funext k
    rcases k with _ | ⟨z, k⟩
    · simp [insertion, one]
    · simp [insertion, one, hL.1 (y :: z :: k) (by simp)]
  rw [mul_cons, h, smul_mul', one_mul', hL.2, smul_mul', koszulSign_comm]
  rfl

/-- **The product of a linear functional with another on two lists joined.** -/
theorem mul_linear_append {L : List W.Point → R} {m : ℤ} (hL : IsLinearFunctional L m)
    (g : List W.Point → R) (A B : List W.Point) :
    mul L g (A ++ B) = mul L (fun l => g (l ++ B)) A +
      koszulSign R m (W.listDegree A) * mul L (fun l => g (A ++ l)) B := by
  induction A generalizing g with
  | nil => simp [mul_linear_nil hL, GradedSpace.listDegree]
  | cons y A ih =>
    rw [List.cons_append, mul_linear_cons hL, mul_linear_cons hL, ih, listDegree_cons,
      koszulSign_add_right,
      show (fun l => insertion y g (l ++ B)) = insertion y (fun l => g (l ++ B)) from rfl,
      show (fun l => insertion y g (A ++ l)) = fun l => g (y :: A ++ l) from rfl]
    ring

/-- **The product of a linear functional with another, as a sum over the entries.** -/
theorem mul_linear_ofFn {L : List W.Point → R} {m : ℤ} (hL : IsLinearFunctional L m)
    (g : List W.Point → R) :
    ∀ {k : ℕ} (v : Fin (k + 1) → W.Point), mul L g (List.ofFn v) =
      ∑ i : Fin (k + 1), koszulSign R m (W.listDegree ((List.ofFn v).take (i : ℕ))) *
        (L [v i] * g (List.ofFn fun j => v (i.succAbove j)))
  | 0, v => by
    simp [List.ofFn_succ, mul_linear_cons hL, mul_linear_nil hL, GradedSpace.listDegree]
  | k + 1, v => by
    rw [List.ofFn_succ, mul_linear_cons hL, mul_linear_ofFn hL (insertion (v 0) g) fun j => v j.succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, Fin.val_succ, List.take_succ_cons, listDegree_cons,
      koszulSign_add_right, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by simp [GradedSpace.listDegree]) (Finset.sum_congr rfl fun i _ => ?_)
    rw [mul_assoc]
    refine congrArg (fun z : R => _ * (_ * (_ * z))) ?_
    rw [List.ofFn_succ (f := fun j => v (i.succ.succAbove j))]
    simp [insertion, Fin.succ_succAbove_succ]

/-- A linear functional vanishing on the entries of a list kills the product there. -/
theorem mul_linear_eq_zero {L : List W.Point → R} {m : ℤ} (hL : IsLinearFunctional L m)
    (g : List W.Point → R) {l : List W.Point} (h : ∀ y ∈ l, L [y] = 0) : mul L g l = 0 := by
  induction l generalizing g with
  | nil => exact mul_linear_nil hL g
  | cons y l ih =>
    rw [mul_linear_cons hL, h y (by simp), ih _ fun z hz => h z (List.mem_cons_of_mem _ hz)]
    ring

/-- The product with a linear functional depends only on its values on the entries. -/
theorem mul_linear_congr {L L' : List W.Point → R} {m m' : ℤ} (hL : IsLinearFunctional L m)
    (hL' : IsLinearFunctional L' m') (g : List W.Point → R) {l : List W.Point}
    (h : ∀ y ∈ l, L [y] = L' [y]) (hm : ∀ a, koszulSign R m a = koszulSign R m' a) :
    mul L g l = mul L' g l := by
  induction l generalizing g with
  | nil => rw [mul_linear_nil hL, mul_linear_nil hL']
  | cons y l ih =>
    rw [mul_linear_cons hL, mul_linear_cons hL', h y (by simp), hm,
      ih _ fun z hz => h z (List.mem_cons_of_mem _ hz)]

/-- A linear functional read through a map of lists which respects degrees. -/
theorem mul_linear_map {W' : GradedSpace.{u}} {L : List W.Point → R} {L' : List W'.Point → R}
    {m : ℤ} (hL : IsLinearFunctional L m) (hL' : IsLinearFunctional L' m)
    (φ : W'.Point → W.Point) (hφ : ∀ y, W.degree (φ y).1 = W'.degree y.1)
    (g : List W.Point → R) {l : List W'.Point} (h : ∀ y ∈ l, L [φ y] = L' [y]) :
    mul L g (l.map φ) = mul L' (fun k => g (k.map φ)) l := by
  induction l generalizing g with
  | nil => rw [List.map_nil, mul_linear_nil hL, mul_linear_nil hL']
  | cons y l ih =>
    rw [List.map_cons, mul_linear_cons hL, mul_linear_cons hL', h y (by simp), hφ,
      ih _ fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

variable [Algebra ℝ R]

variable (W R) in
/-- The even formal functionals supported on lists of two entries. -/
def IsQuadratic (S : List W.Point → R) : Prop :=
  S ∈ formalFunctionals W R ∧ (∀ b, twist b S = S) ∧ ∀ l, l.length ≠ 2 → S l = 0

/-- A derivative of a quadratic functional is linear. -/
theorem IsQuadratic.isLinearFunctional {S : List W.Point → R} (hS : IsQuadratic W R S)
    (x : W.Point) : IsLinearFunctional (insertion x S) (W.degree x.1) :=
  ⟨fun l hl => hS.2.2 (x :: l) (by simpa using hl), fun b => by
    simpa using twist_insertion_of_twist (m := 0)
      (fun c => by rw [hS.2.1 c, koszulSign_zero_right, one_smul]) x b⟩

/-- **The exponential of a quadratic functional on two lists joined**, one entry inserted. -/
theorem exp_cons_append {S : List W.Point → R} (hS : IsQuadratic W R S) (x : W.Point)
    (A B : List W.Point) :
    exp S (x :: (A ++ B)) = mul (insertion x S) (fun l => exp S (l ++ B)) A +
      koszulSign R (W.degree x.1) (W.listDegree A) *
        mul (insertion x S) (fun l => exp S (A ++ l)) B := by
  rw [exp_cons hS.2.1, mul_linear_append (hS.isLinearFunctional x)]

/-- The exponential of a quadratic functional vanishes on entries that pair to zero. -/
theorem exp_eq_zero_of_isotropic {S : List W.Point → R} (hS : IsQuadratic W R S)
    {l : List W.Point} (hl : l ≠ []) (h : ∀ x ∈ l, ∀ y ∈ l, S [x, y] = 0) : exp S l = 0 := by
  rcases l with _ | ⟨x, l⟩
  · exact absurd rfl hl
  · rw [exp_cons hS.2.1]
    exact mul_linear_eq_zero (hS.isLinearFunctional x) _ fun y hy =>
      h x (by simp) y (List.mem_cons_of_mem _ hy)

end BVBFV
