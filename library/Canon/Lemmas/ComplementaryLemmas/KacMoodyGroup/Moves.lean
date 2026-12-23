import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Matrix entries and weights

The basis vectors of a free module have weights. For a relation `r` between weights we study the
operators whose nonzero matrix entries lead only from weights `y` to weights `y'` with `r y y'`.
-/

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

variable {R B Y : Type*} [CommRing R]

/-- The coordinates of the image of a vector. -/
lemma apply_eq_sum (x : Module.End R (B →₀ R)) (v : B →₀ R) (b' : B) :
    x v b' = v.sum fun b a ↦ a * x (single b 1) b' := by
  conv_lhs => rw [← sum_single v, Finsupp.sum, map_sum, coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← smul_single_one, map_smul, smul_apply, smul_eq_mul]

/-- The diagonal operator with given eigenvalues. -/
noncomputable def diag (c : B → R) : Module.End R (B →₀ R) :=
  linearCombination R fun b ↦ single b (c b)

/-- The diagonal operator on basis vectors. -/
lemma diag_single (c : B → R) (b : B) (a : R) : diag c (single b a) = single b (a * c b) := by
  rw [diag, linearCombination_single, smul_single, smul_eq_mul]

/-- The coordinates of the image under a diagonal operator. -/
lemma diag_apply (c : B → R) (v : B →₀ R) (b : B) : diag c v b = c b * v b := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, coe_zero, Pi.zero_apply, mul_zero]
  | add v w hv hw => rw [map_add, add_apply, hv, hw, add_apply, mul_add]
  | single b' a =>
    rw [diag_single, single_apply, single_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]

/-- The matrix entries of the product of an operator and a diagonal operator. -/
lemma mul_diag_single (x : Module.End R (B →₀ R)) (c : B → R) (b : B) :
    (x * diag c) (single b 1) = c b • x (single b 1) := by
  rw [Module.End.mul_apply, diag_single, one_mul, ← smul_single_one b (c b), map_smul]

/-- Diagonal operators commute. -/
lemma commute_diag (c d : B → R) : Commute (diag c) (diag d) :=
  LinearMap.ext fun v ↦ Finsupp.ext fun b ↦ by
    rw [Module.End.mul_apply, Module.End.mul_apply, diag_apply, diag_apply, diag_apply, diag_apply,
      mul_left_comm]

variable (wt : B → Y) (r : Y → Y → Prop)

/-- The nonzero matrix entries of the operator lead only from weights `y` to weights `y'` with
`r y y'`. -/
def Moves (x : Module.End R (B →₀ R)) : Prop :=
  ∀ b b', x (single b 1) b' ≠ 0 → r (wt b) (wt b')

namespace Moves

variable {wt r} {r' r'' : Y → Y → Prop} {x y : Module.End R (B →₀ R)}

lemma mono (h : Moves wt r x) (hr : ∀ a b, r a b → r' a b) : Moves wt r' x :=
  fun b b' hb ↦ hr _ _ (h b b' hb)

lemma zero : Moves wt r (0 : Module.End R (B →₀ R)) := fun _ _ h ↦ absurd rfl h

lemma add (hx : Moves wt r x) (hy : Moves wt r y) : Moves wt r (x + y) := fun b b' h ↦ by
  by_cases h' : x (single b 1) b' = 0
  · refine hy b b' fun h'' ↦ h ?_
    rw [LinearMap.add_apply, add_apply, h', h'', add_zero]
  · exact hx b b' h'

lemma smul (hx : Moves wt r x) (c : R) : Moves wt r (c • x) := fun b b' h ↦
  hx b b' fun h' ↦ h (by rw [LinearMap.smul_apply, smul_apply, h', smul_zero])

lemma neg (hx : Moves wt r x) : Moves wt r (-x) := fun b b' h ↦
  hx b b' fun h' ↦ h (by rw [LinearMap.neg_apply, neg_apply, h', neg_zero])

lemma sub (hx : Moves wt r x) (hy : Moves wt r y) : Moves wt r (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma diag (hr : ∀ a, r a a) (c : B → R) : Moves wt r (diag c) := fun b b' h ↦ by
  by_cases hb : b' = b
  · exact hb ▸ hr _
  · exact absurd (by rw [diag_single, single_eq_of_ne hb]) h

lemma one (hr : ∀ a, r a a) : Moves wt r (1 : Module.End R (B →₀ R)) := fun b b' h ↦ by
  by_cases hb : b' = b
  · exact hb ▸ hr _
  · exact absurd (single_eq_of_ne hb) h

/-- The coordinates of the image of a vector lead from the weights in its support. -/
lemma exists_of_apply (hx : Moves wt r x) {v : B →₀ R} {b' : B} (h : x v b' ≠ 0) :
    ∃ b, v b ≠ 0 ∧ x (single b 1) b' ≠ 0 ∧ r (wt b) (wt b') := by
  rw [apply_eq_sum] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨b, left_ne_zero_of_mul hb, right_ne_zero_of_mul hb, hx b b' (right_ne_zero_of_mul hb)⟩

lemma mul (hx : Moves wt r x) (hy : Moves wt r' y) (h : ∀ a b c, r' a b → r b c → r'' a c) :
    Moves wt r'' (x * y) := fun b b' hb ↦ by
  obtain ⟨c, hc, -, hr⟩ := hx.exists_of_apply hb
  exact h _ _ _ (hy b c hc) hr

end Moves

end ComplementaryLemmas.KacMoodyGroup
