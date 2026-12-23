/-
Formal functions whose coefficients are bounded by a weight of the list.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Functional
import Mathlib.Algebra.DirectSum.Algebra

/-!
# Formal functions bounded by a weight

Let a field be filtered by subspaces whose indices add in products, such as the Laurent series by
their orders, and let every homogeneous part of a graded space have a weight.  A formal function is
bounded by the weight when its coefficient on a list lies in the subspace of the weight of the list,
up to a shift.  Products add the shifts, exponentials of functions without shift have none, and a
contraction adds the weights of the two lines.

## Main definitions

* `weight w l`: the weight of a list.
* `IsWeighted F w a f`: the coefficients of `f` are bounded by the weight, up to the shift `a`.

## Main results

* `IsWeighted.mul`, `IsWeighted.exp`, `IsWeighted.iterate_wickContraction`.
-/

open BVBFV

noncomputable section

namespace Supplements.FibreIntegral

variable {K : Type*} [Field K] [Algebra ℂ K] {F : ℤ → Submodule ℂ K} {W : GradedSpace.{0}}
  {w : W.Index → ℤ} {a c : ℤ} {f g : List W.Point → K}

/-- The weight of a list of vectors: the sum of the weights of the entries. -/
def weight (w : W.Index → ℤ) (l : List W.Point) : ℤ :=
  (l.map fun x => w x.1).sum

/-- The coefficients of the function `f` lie in the steps of the filtration `F` given by the weights
of the lists, up to the shift `a`. -/
def IsWeighted (F : ℤ → Submodule ℂ K) (w : W.Index → ℤ) (a : ℤ) (f : List W.Point → K) : Prop :=
  ∀ l, f l ∈ F (a + weight w l)

/-- A derivative of a bounded function is bounded, with the weight of the vector as shift. -/
theorem IsWeighted.insertion (hf : IsWeighted F w a f) (x : W.Point) :
    IsWeighted F w (a + w x.1) (insertion x f) := fun l => by
  rw [add_assoc]
  exact hf (x :: l)

/-- Signs keep a function bounded. -/
theorem IsWeighted.twist (hf : IsWeighted F w a f) (n : ℤ) : IsWeighted F w a (twist n f) :=
  fun l => by
    rcases Int.units_eq_one_or (n * W.listDegree l).negOnePow with h | h <;>
      simp [BVBFV.twist, koszulSign, h, hf l]

variable [SetLike.GradedMonoid F]

/-- **The shifts of a product add.** -/
theorem IsWeighted.mul (hf : IsWeighted F w a f) (hg : IsWeighted F w c g) :
    IsWeighted F w (a + c) (mul f g) := fun l => by
  induction l generalizing f g a c with
  | nil =>
    rw [mul_nil]
    simpa [weight] using SetLike.mul_mem_graded (hf []) (hg [])
  | cons x l ih =>
    have h1 := ih (hf.insertion x) hg
    have h2 := ih (hf.twist (W.degree x.1)) (hg.insertion x)
    rw [mul_cons]
    refine Submodule.add_mem _ ?_ ?_
    · convert h1 using 2
      simp only [weight, List.map_cons, List.sum_cons]
      ring
    · convert h2 using 2
      simp only [weight, List.map_cons, List.sum_cons]
      ring

/-- Powers of a function without shift have none. -/
theorem IsWeighted.pow (hf : IsWeighted F w 0 f) (m : ℕ) : IsWeighted F w 0 (pow f m) := by
  induction m with
  | zero =>
    rintro (_ | ⟨x, l⟩)
    · simpa [BVBFV.pow, one, weight] using SetLike.one_mem_graded F
    · simp [BVBFV.pow, one]
  | succ m ih => exact add_zero (0 : ℤ) ▸ hf.mul ih

/-- **The exponential of a function without shift** has none. -/
theorem IsWeighted.exp (hf : IsWeighted F w 0 f) : IsWeighted F w 0 (exp f) := fun l => by
  have h : IsWeighted F w 0 fun k : List W.Point => if k.length = 0 then 0 else f k := fun k => by
    dsimp only
    split_ifs
    exacts [Submodule.zero_mem _, hf k]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_of_tower_mem _ _ (h.pow m l)

omit [SetLike.GradedMonoid F] in
/-- **Contractions add the weights of two lines each.** -/
theorem IsWeighted.iterate_wickContraction {m : ℕ} {deg : Fin m → ℤ}
    {q : Matrix (Fin m) (Fin m) ℝ} {w : (W.prod (lineSpace deg)).Index → ℤ} {d : ℤ}
    (hw : ∀ r, w (Sum.inr r) = d) {g : List (W.prod (lineSpace deg)).Point → K}
    (hg : IsWeighted F w a g) (k : ℕ) :
    IsWeighted F w (a + k * (2 * d)) ((wickContraction deg q W)^[k] g) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine fun l => Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
      Submodule.smul_of_tower_mem _ _ ?_
    convert ih (⟨Sum.inr r, (1 : ℝ)⟩ :: ⟨Sum.inr s, (1 : ℝ)⟩ :: l) using 2
    simp only [weight, List.map_cons, List.sum_cons]
    push_cast
    linear_combination -(hw r) - hw s

end Supplements.FibreIntegral
