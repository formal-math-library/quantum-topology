import Canon.Lemmas.BMW.Spanning
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Perm.Basic

/-!
# A model of the Birman–Murakami–Wenzl relations at the Brauer point

For types `X` of sites and `Λ` of labels, `Λ` finite, the functions on the labellings `X → Λ`
are the tensor power of the free module on `Λ` indexed by `X`. On it act the permutations of the
sites (`permOp`), the contraction followed by the creation of a pair at two sites (`capOp`), and
the matrix units at one site (`unitOp`). For `lam` with `lam * lam = -1` the operators
`lam • permOp (swap p q)`, `-lam • permOp (swap p q)` and `-capOp p q` at neighbouring sites
satisfy the relations of a Birman–Murakami–Wenzl family with twist parameter `-lam`, skein
parameter `0` and loop value `-card Λ`: the Brauer point (`BMWAlgebraB.Brauer.isFamily`).
-/

namespace BMWAlgebraB

namespace Brauer

open Function

variable (k : Type*) [CommRing k] {X Λ : Type*} [DecidableEq X] [Fintype Λ] [DecidableEq Λ]

/-- The operator on functions of labellings that permutes the sites: the value of `permOp k σ φ`
at a labelling `f` is the value of `φ` at `f ∘ σ`. -/
def permOp (σ : Equiv.Perm X) : Module.End k ((X → Λ) → k) where
  toFun φ f := φ (f ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The contraction–creation operator at the sites `p` and `q`: the value of `capOp k p q φ` at a
labelling `f` is `0` unless `f p = f q`, and then it is the sum of the values of `φ` at the
labellings obtained from `f` by putting a common label at `p` and `q`. -/
def capOp (p q : X) : Module.End k ((X → Λ) → k) where
  toFun φ f := if f p = f q then ∑ c, φ (update (update f p c) q c) else 0
  map_add' φ ψ := by
    funext f
    by_cases h : f p = f q <;> simp [h, Finset.sum_add_distrib]
  map_smul' r φ := by
    funext f
    by_cases h : f p = f q <;> simp [h, Finset.mul_sum]

/-- The matrix unit at the site `s`: the value of `unitOp k s c d φ` at a labelling `f` is `0`
unless `f s = c`, and then it is the value of `φ` at `f` with the label `d` put at `s`. -/
def unitOp (s : X) (c d : Λ) : Module.End k ((X → Λ) → k) where
  toFun φ f := if f s = c then φ (update f s d) else 0
  map_add' φ ψ := by
    funext f
    by_cases h : f s = c <;> simp [h]
  map_smul' r φ := by
    funext f
    by_cases h : f s = c <;> simp [h]

variable {k}

omit [DecidableEq X] [Fintype Λ] [DecidableEq Λ] in
/-- The value of `permOp`. -/
@[simp] theorem permOp_apply (σ : Equiv.Perm X) (φ : (X → Λ) → k) (f : X → Λ) :
    permOp k σ φ f = φ (f ∘ σ) := rfl

/-- The value of `capOp`. -/
@[simp] theorem capOp_apply (p q : X) (φ : (X → Λ) → k) (f : X → Λ) :
    capOp k p q φ f = if f p = f q then ∑ c, φ (update (update f p c) q c) else 0 := rfl

omit [Fintype Λ] in
/-- The value of `unitOp`. -/
@[simp] theorem unitOp_apply (s : X) (c d : Λ) (φ : (X → Λ) → k) (f : X → Λ) :
    unitOp k s c d φ f = if f s = c then φ (update f s d) else 0 := rfl

/-! ### Permutations -/

omit [DecidableEq X] [Fintype Λ] [DecidableEq Λ] in
/-- The identity permutation acts as the identity. -/
theorem permOp_one : permOp k (1 : Equiv.Perm X) = (1 : Module.End k ((X → Λ) → k)) := rfl

omit [DecidableEq X] [Fintype Λ] [DecidableEq Λ] in
/-- `permOp` is multiplicative. -/
theorem permOp_mul (σ τ : Equiv.Perm X) :
    permOp k (σ * τ) = (permOp k σ * permOp k τ : Module.End k ((X → Λ) → k)) := rfl

omit [Fintype Λ] [DecidableEq Λ] in
/-- The operator of a transposition is an involution. -/
theorem permOp_swap_mul_self (p q : X) :
    permOp k (Equiv.swap p q) * permOp k (Equiv.swap p q) =
      (1 : Module.End k ((X → Λ) → k)) := by
  rw [← permOp_mul, Equiv.swap_mul_self, permOp_one]

/-! ### The contraction–creation operators -/

/-- `capOp` is symmetric in the two sites. -/
theorem capOp_comm (p q : X) : (capOp k p q : Module.End k ((X → Λ) → k)) = capOp k q p := by
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  · ext φ f
    rw [capOp_apply, capOp_apply]
    by_cases h : f p = f q
    · rw [if_pos h, if_pos h.symm]
      exact Finset.sum_congr rfl fun c _ => by rw [update_comm hpq]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- The square of a contraction–creation operator. -/
theorem capOp_mul_self {p q : X} (h : p ≠ q) :
    capOp k p q * capOp k p q =
      (Fintype.card Λ : k) • (capOp k p q : Module.End k ((X → Λ) → k)) := by
  ext φ f
  simp only [Module.End.mul_apply, capOp_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hf : f p = f q
  · simp only [if_pos hf, update_self, update_of_ne h, update_idem, update_comm h, if_true]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simp [hf]

/-- A permutation of the sites carries the contraction–creation operator at `p`, `q` to the one at
the images of `p` and `q`. -/
theorem permOp_mul_capOp (σ : Equiv.Perm X) (p q : X) :
    permOp k σ * capOp k p q =
      (capOp k (σ p) (σ q) * permOp k σ : Module.End k ((X → Λ) → k)) := by
  ext φ f
  simp only [Module.End.mul_apply, permOp_apply, capOp_apply, comp_apply]
  by_cases h : f (σ p) = f (σ q)
  · rw [if_pos h, if_pos h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← update_comp_eq_of_injective _ σ.injective, ← update_comp_eq_of_injective _ σ.injective]
  · rw [if_neg h, if_neg h]

/-- A transposition is absorbed by the contraction–creation operator at the same sites. -/
theorem permOp_swap_mul_capOp (p q : X) :
    permOp k (Equiv.swap p q) * capOp k p q = (capOp k p q : Module.End k ((X → Λ) → k)) := by
  ext φ f
  simp only [Module.End.mul_apply, permOp_apply, capOp_apply, comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases h : f p = f q
  · rw [if_pos h, if_pos h.symm]
    refine Finset.sum_congr rfl fun c _ => congrArg φ (funext fun w => ?_)
    by_cases hwq : w = q
    · subst hwq; simp
    · by_cases hwp : w = p
      · subst hwp; simp [hwq]
      · simp [hwq, hwp, Equiv.swap_apply_of_ne_of_ne hwp hwq]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- A contraction–creation operator absorbs the transposition at the same sites. -/
theorem capOp_mul_permOp_swap (p q : X) :
    capOp k p q * permOp k (Equiv.swap p q) = (capOp k p q : Module.End k ((X → Λ) → k)) := by
  have h := permOp_mul_capOp (k := k) (Λ := Λ) (Equiv.swap p q) q p
  rw [Equiv.swap_apply_right, Equiv.swap_apply_left, capOp_comm q p, permOp_swap_mul_capOp] at h
  exact h.symm

/-- Two contraction–creation operators with one common site. -/
theorem capOp_mul_capOp {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    capOp k p q * capOp k q r =
      (capOp k p q * permOp k (Equiv.swap p r) : Module.End k ((X → Λ) → k)) := by
  ext φ f
  simp only [Module.End.mul_apply, permOp_apply, capOp_apply]
  by_cases h : f p = f q
  · simp only [if_pos h, update_self, update_of_ne hqr.symm, update_of_ne hpr.symm, update_idem]
    rw [Finset.sum_ite_eq' Finset.univ (f r), if_pos (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => congrArg φ (funext fun w => ?_)
    by_cases hwr : w = r
    · rw [hwr]; simp [hpq]
    · by_cases hwq : w = q
      · rw [hwq]; simp [hqr, Equiv.swap_apply_of_ne_of_ne hpq.symm hqr]
      · by_cases hwp : w = p
        · rw [hwp]; simp [hpr, hpr.symm, hpq, hqr.symm]
        · simp [hwr, hwq, hwp, Equiv.swap_apply_of_ne_of_ne hwp hwr]
  · simp [h]

/-- Contraction–creation operators at disjoint pairs of sites commute. -/
theorem capOp_commute {p q r s : X} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    Commute (capOp k p q : Module.End k ((X → Λ) → k)) (capOp k r s) := by
  ext φ f
  simp only [Module.End.mul_apply, capOp_apply, update_of_ne hpr.symm, update_of_ne hps.symm,
    update_of_ne hqr.symm, update_of_ne hqs.symm, update_of_ne hpr, update_of_ne hps,
    update_of_ne hqr, update_of_ne hqs]
  by_cases h1 : f p = f q
  · by_cases h2 : f r = f s
    · simp only [if_pos h1, if_pos h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      refine congrArg φ (funext fun w => ?_)
      simp only [update_apply]
      split_ifs <;> simp_all
    · simp [h1, h2]
  · simp [h1]

/-! ### The matrix units at a site -/

omit [Fintype Λ] in
/-- A matrix unit at a site commutes with a permutation that fixes the site. -/
theorem unitOp_commute_permOp {s : X} (c d : Λ) {σ : Equiv.Perm X} (h : σ s = s) :
    Commute (unitOp k s c d : Module.End k ((X → Λ) → k)) (permOp k σ) := by
  ext φ f
  simp only [Module.End.mul_apply, unitOp_apply, permOp_apply, comp_apply, h]
  by_cases hf : f s = c
  · rw [if_pos hf, if_pos hf]
    congr 1
    conv_lhs => rw [← h]
    rw [update_comp_eq_of_injective _ σ.injective]
  · rw [if_neg hf, if_neg hf]

/-- A matrix unit at a site commutes with the contraction–creation operators at other sites. -/
theorem unitOp_commute_capOp {s p q : X} (c d : Λ) (hp : s ≠ p) (hq : s ≠ q) :
    Commute (unitOp k s c d : Module.End k ((X → Λ) → k)) (capOp k p q) := by
  ext φ f
  simp only [Module.End.mul_apply, unitOp_apply, capOp_apply, update_of_ne hp.symm,
    update_of_ne hq.symm, update_of_ne hp, update_of_ne hq]
  by_cases h1 : f s = c
  · by_cases h2 : f p = f q
    · simp only [if_pos h1, if_pos h2]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [update_comm hp, update_comm hq]
    · simp [h1, h2]
  · simp [h1]

/-- The diagonal matrix units at a site sum to the identity. -/
theorem sum_unitOp_self (s : X) :
    ∑ c, unitOp k s c c = (1 : Module.End k ((X → Λ) → k)) := by
  ext φ f
  simp only [LinearMap.sum_apply, Finset.sum_apply, unitOp_apply, Module.End.one_apply]
  rw [Finset.sum_ite_eq Finset.univ (f s), if_pos (Finset.mem_univ _), update_eq_self]

omit [Fintype Λ] in
/-- The product of two matrix units at a site. -/
theorem unitOp_mul_unitOp (s : X) (c d e : Λ) :
    unitOp k s c d * unitOp k s d e = (unitOp k s c e : Module.End k ((X → Λ) → k)) := by
  ext φ f
  simp only [Module.End.mul_apply, unitOp_apply, update_self, if_true, update_idem]

/-- The partial trace over the site `s` of the transposition of `p` and `s` is the identity. -/
theorem sum_unitOp_mul_permOp_mul_unitOp {p s : X} (h : p ≠ s) :
    ∑ c, ∑ d, unitOp k s c d * permOp k (Equiv.swap p s) * unitOp k s d c =
      (1 : Module.End k ((X → Λ) → k)) := by
  ext φ f
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, unitOp_apply,
    permOp_apply, Module.End.one_apply, comp_apply, Equiv.swap_apply_right, update_of_ne h]
  rw [Finset.sum_eq_single (f s) (fun c _ hc => by simp [Ne.symm hc]) (by simp),
    Finset.sum_eq_single (f p) (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
  simp only [if_true]
  refine congrArg φ (funext fun w => ?_)
  by_cases hws : w = s
  · rw [hws]; simp
  · by_cases hwp : w = p
    · rw [hwp]; simp [h]
    · simp [hws, Equiv.swap_apply_of_ne_of_ne hwp hws]

/-- The partial trace over the site `s` of the contraction–creation operator at `p` and `s` is
the identity. -/
theorem sum_unitOp_mul_capOp_mul_unitOp {p s : X} (h : p ≠ s) :
    ∑ c, ∑ d, unitOp k s c d * capOp k p s * unitOp k s d c =
      (1 : Module.End k ((X → Λ) → k)) := by
  ext φ f
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, unitOp_apply,
    capOp_apply, Module.End.one_apply, update_self, update_of_ne h, update_idem]
  rw [Finset.sum_eq_single (f s) (fun c _ hc => by simp [Ne.symm hc]) (by simp),
    Finset.sum_eq_single (f p) (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
  simp only [if_true]
  rw [Finset.sum_eq_single (f p) (fun e _ he => by simp [he]) (by simp)]
  simp only [if_true]
  refine congrArg φ (funext fun w => ?_)
  by_cases hws : w = s
  · rw [hws]; simp
  · by_cases hwp : w = p
    · rw [hwp]; simp [h]
    · simp [hws, hwp]

/-! ### The trace -/

section Trace

/-- For an operator `w` that commutes with the matrix units at the site `s`, the trace of `w * y`
is the trace of `w` times the partial trace of `y` over `s`, up to the number of labels. -/
theorem card_smul_trace_mul {s : X} {w : Module.End k ((X → Λ) → k)}
    (hw : ∀ c d, Commute w (unitOp k s c d)) (y : Module.End k ((X → Λ) → k)) :
    (Fintype.card Λ : k) * LinearMap.trace k _ (w * y) =
      LinearMap.trace k _ (w * ∑ c, ∑ d, unitOp k s c d * y * unitOp k s d c) := by
  have key : ∀ c d, LinearMap.trace k _ (w * (unitOp k s c d * y * unitOp k s d c)) =
      LinearMap.trace k _ (w * y * unitOp k s d d) := by
    intro c d
    rw [← mul_assoc, ← mul_assoc, (hw c d).eq, mul_assoc, mul_assoc, LinearMap.trace_mul_comm,
      mul_assoc, mul_assoc, unitOp_mul_unitOp, ← mul_assoc]
  have key' : ∑ d, LinearMap.trace k _ (w * y * unitOp k s d d) =
      LinearMap.trace k _ (w * y) := by
    rw [← map_sum, ← Finset.mul_sum, sum_unitOp_self, mul_one]
  simp only [Finset.mul_sum, map_sum, key, key']
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Trace

/-! ### Relations at three sites -/

omit [Fintype Λ] [DecidableEq Λ] in
/-- Transpositions of disjoint pairs of sites commute. -/
theorem permOp_swap_commute {p q r s : X} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) :
    Commute (permOp k (Equiv.swap p q) : Module.End k ((X → Λ) → k))
      (permOp k (Equiv.swap r s)) := by
  change permOp k (Equiv.swap p q) * permOp k (Equiv.swap r s) =
    permOp k (Equiv.swap r s) * permOp k (Equiv.swap p q)
  rw [← permOp_mul, ← permOp_mul, Equiv.mul_swap_eq_swap_mul,
    Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm, Equiv.swap_apply_of_ne_of_ne hps.symm hqs.symm]

/-- A transposition commutes with the contraction–creation operator at a disjoint pair. -/
theorem permOp_swap_commute_capOp {p q r s : X} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) :
    Commute (permOp k (Equiv.swap p q) : Module.End k ((X → Λ) → k)) (capOp k r s) := by
  change permOp k (Equiv.swap p q) * capOp k r s = capOp k r s * permOp k (Equiv.swap p q)
  rw [permOp_mul_capOp, Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm,
    Equiv.swap_apply_of_ne_of_ne hps.symm hqs.symm]

omit [Fintype Λ] [DecidableEq Λ] in
/-- The braid relation of the transpositions of `p`, `q` and of `q`, `r`. -/
theorem permOp_swap_braid {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    permOp k (Equiv.swap p q) * permOp k (Equiv.swap q r) * permOp k (Equiv.swap p q) =
      (permOp k (Equiv.swap q r) * permOp k (Equiv.swap p q) * permOp k (Equiv.swap q r) :
        Module.End k ((X → Λ) → k)) := by
  rw [← permOp_mul, ← permOp_mul, ← permOp_mul, ← permOp_mul,
    Equiv.swap_mul_swap_mul_swap hpq hpr, Equiv.swap_comm p q, Equiv.swap_comm q r,
    Equiv.swap_mul_swap_mul_swap hqr.symm hpr.symm, Equiv.swap_comm]

/-- Three contraction–creation operators at the pairs `p`, `q` and `q`, `r`. -/
theorem capOp_mul_capOp_mul_capOp {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    capOp k p q * capOp k q r * capOp k p q = (capOp k p q : Module.End k ((X → Λ) → k)) := by
  rw [capOp_mul_capOp hpq hpr hqr, mul_assoc, permOp_mul_capOp, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hpq.symm hqr, capOp_comm r q, ← mul_assoc,
    capOp_mul_capOp hpq hpr hqr, mul_assoc, permOp_swap_mul_self, mul_one]

/-- Two transpositions over a contraction–creation operator. -/
theorem permOp_mul_permOp_mul_capOp {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    permOp k (Equiv.swap p q) * permOp k (Equiv.swap q r) * capOp k p q =
      (capOp k q r * capOp k p q : Module.End k ((X → Λ) → k)) := by
  rw [mul_assoc, permOp_mul_capOp (Equiv.swap q r), Equiv.swap_apply_of_ne_of_ne hpq hpr,
    Equiv.swap_apply_left, ← mul_assoc, permOp_mul_capOp, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm, capOp_comm q r, capOp_comm p q,
    capOp_mul_capOp hqr.symm hpr.symm hpq.symm, mul_assoc, ← permOp_mul,
    Equiv.swap_mul_eq_mul_swap (Equiv.swap q r) p q, Equiv.swap_inv,
    Equiv.swap_apply_of_ne_of_ne hpq hpr, Equiv.swap_apply_left, permOp_mul, ← mul_assoc,
    Equiv.swap_comm q r, capOp_mul_permOp_swap, Equiv.swap_comm p r]

/-- A contraction–creation operator over two transpositions. -/
theorem capOp_mul_permOp_mul_permOp {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    capOp k p q * permOp k (Equiv.swap q r) * permOp k (Equiv.swap p q) =
      (capOp k p q * capOp k q r : Module.End k ((X → Λ) → k)) := by
  rw [capOp_mul_capOp hpq hpr hqr, mul_assoc, ← permOp_mul,
    Equiv.swap_mul_eq_mul_swap (Equiv.swap p q) q r, Equiv.swap_inv, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm, permOp_mul, ← mul_assoc,
    capOp_mul_permOp_swap]

/-- A transposition between two equal contraction–creation operators. -/
theorem capOp_mul_permOp_mul_capOp {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    capOp k p q * permOp k (Equiv.swap q r) * capOp k p q =
      (capOp k p q : Module.End k ((X → Λ) → k)) := by
  rw [mul_assoc, permOp_mul_capOp, Equiv.swap_apply_of_ne_of_ne hpq hpr, Equiv.swap_apply_left,
    ← mul_assoc, capOp_comm p q, capOp_mul_capOp hpq.symm hqr hpr, mul_assoc,
    permOp_swap_mul_self, mul_one]

/-- A contraction–creation operator between two equal transpositions. -/
theorem permOp_mul_capOp_mul_permOp {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    permOp k (Equiv.swap q r) * capOp k p q * permOp k (Equiv.swap q r) =
      (permOp k (Equiv.swap p q) * capOp k q r * permOp k (Equiv.swap p q) :
        Module.End k ((X → Λ) → k)) := by
  rw [permOp_mul_capOp, Equiv.swap_apply_of_ne_of_ne hpq hpr, Equiv.swap_apply_left, mul_assoc,
    permOp_swap_mul_self, mul_one, permOp_mul_capOp, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm, mul_assoc, permOp_swap_mul_self, mul_one]

/-- A transposition over two contraction–creation operators. -/
theorem permOp_mul_capOp_mul_capOp {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    permOp k (Equiv.swap q r) * capOp k p q * capOp k q r =
      (permOp k (Equiv.swap p q) * capOp k q r : Module.End k ((X → Λ) → k)) := by
  rw [permOp_mul_capOp, Equiv.swap_apply_of_ne_of_ne hpq hpr, Equiv.swap_apply_left, mul_assoc,
    permOp_swap_mul_capOp, permOp_mul_capOp (Equiv.swap p q), Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm, capOp_comm q r,
    capOp_mul_capOp hpr hpq hqr.symm]

/-- Two contraction–creation operators over a transposition. -/
theorem capOp_mul_capOp_mul_permOp {p q r : X} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    capOp k q r * capOp k p q * permOp k (Equiv.swap q r) =
      (capOp k q r * permOp k (Equiv.swap p q) : Module.End k ((X → Λ) → k)) := by
  rw [capOp_comm q r, capOp_comm p q, capOp_mul_capOp hqr.symm hpr.symm hpq.symm, mul_assoc,
    ← permOp_mul, Equiv.swap_mul_eq_mul_swap (Equiv.swap q r) r p, Equiv.swap_inv,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpq hpr, permOp_mul, ← mul_assoc,
    Equiv.swap_comm q r, capOp_mul_permOp_swap, Equiv.swap_comm q p]

/-! ### The family at neighbouring sites -/

section Family

/-- Families of Brauer type: if involutions `S i` and elements `C i` of an algebra satisfy the
relations of the transpositions and of the contraction–creation operators at neighbouring sites,
with `C i * C i = N • C i`, and `lam * lam = -1`, then `lam • S i`, `-lam • S i` and `-C i` form
a family with twist parameter `-lam`, skein parameter `0` and loop value `-N`. -/
theorem isFamily_of_brauer {A : Type*} [Ring A] [Algebra k A] {L : ℕ} {S C : ℕ → A} {N lam : k}
    {a : kˣ} (ha : (a : k) = -lam) (hlam : lam * lam = -1)
    (hSS : ∀ i, i < L → S i * S i = 1)
    (hS : ∀ i j, i + 2 ≤ j → j < L → S i * S j = S j * S i)
    (hSC : ∀ i j, i + 2 ≤ j → j < L → S i * C j = C j * S i)
    (hCS : ∀ i j, i + 2 ≤ j → j < L → C i * S j = S j * C i)
    (hC : ∀ i j, i + 2 ≤ j → j < L → C i * C j = C j * C i)
    (hbraid : ∀ i, i + 1 < L → S i * S (i + 1) * S i = S (i + 1) * S i * S (i + 1))
    (hSC' : ∀ i, i < L → S i * C i = C i) (hCS' : ∀ i, i < L → C i * S i = C i)
    (hCC : ∀ i, i < L → C i * C i = N • C i)
    (h1 : ∀ i j, j = i + 1 ∨ i = j + 1 → i < L → j < L → C i * C j * C i = C i)
    (h2 : ∀ i j, j = i + 1 ∨ i = j + 1 → i < L → j < L → S i * S j * C i = C j * C i)
    (h3 : ∀ i j, j = i + 1 ∨ i = j + 1 → i < L → j < L → C i * S j * S i = C i * C j)
    (h4 : ∀ i j, j = i + 1 ∨ i = j + 1 → i < L → j < L → C i * S j * C i = C i)
    (h5 : ∀ i j, j = i + 1 ∨ i = j + 1 → i < L → j < L → S j * C i * S j = S i * C j * S i)
    (h6 : ∀ i j, j = i + 1 ∨ i = j + 1 → i < L → j < L → S j * C i * C j = S i * C j)
    (h7 : ∀ i j, j = i + 1 ∨ i = j + 1 → i < L → j < L → C j * C i * S j = C j * S i) :
    IsFamily a 0 (-N) L (fun i => lam • S i) (fun i => -lam • S i) (fun i => -C i) := by
  have hainv : ((a⁻¹ : kˣ) : k) = lam :=
    Units.inv_eq_of_mul_eq_one_right (by rw [ha, neg_mul, hlam, neg_neg])
  have hlam' : -lam * -lam = -1 := by rw [neg_mul_neg, hlam]
  have hlam'' : lam * -lam = 1 := by rw [mul_neg, hlam, neg_neg]
  have hlam''' : -lam * lam = 1 := by rw [neg_mul, hlam, neg_neg]
  refine
    { g_mul_h := fun i hi => ?_
      h_mul_g := fun i hi => ?_
      skein := fun i _ => ?_
      g_comm := fun i j hij hj => ?_
      g_e_comm := fun i j hij hj => ?_
      e_g_comm := fun i j hij hj => ?_
      e_comm := fun i j hij hj => ?_
      braid := fun i hi => ?_
      g_mul_e := fun i hi => ?_
      e_mul_g := fun i hi => ?_
      e_mul_e := fun i hi => ?_
      e_e_e := fun i j hij hi hj => ?_
      g_g_e := fun i j hij hi hj => ?_
      e_g_g := fun i j hij hi hj => ?_
      e_g_e := fun i j hij hi hj => ?_
      g_e_g := fun i j hij hi hj => ?_
      g_e_e := fun i j hij hi hj => ?_
      e_e_g := fun i j hij hi hj => ?_ }
  · rw [smul_mul_smul_comm, hlam'', hSS i hi, one_smul]
  · rw [smul_mul_smul_comm, hlam''', hSS i hi, one_smul]
  · rw [neg_smul, add_neg_cancel, zero_smul]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, hS i j hij hj]
  · rw [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, hSC i j hij hj]
  · rw [mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul, hCS i j hij hj]
  · rw [neg_mul_neg, neg_mul_neg, hC i j hij hj]
  · simp only [smul_mul_smul_comm]
    rw [hbraid i hi]
  · rw [hainv, smul_mul_assoc, mul_neg, hSC' i hi]
  · rw [hainv, mul_smul_comm, neg_mul, hCS' i hi]
  · rw [neg_mul_neg, hCC i hi, smul_neg, neg_smul, neg_neg]
  · rw [neg_mul_neg, mul_neg, h1 i j hij hi hj]
  · rw [smul_mul_smul_comm, hlam, neg_one_smul, neg_mul_neg, neg_mul_neg, h2 i j hij hi hj]
  · simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul, neg_neg,
      hlam, neg_smul, one_smul, h3 i j hij hi hj]
  · simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg, neg_neg, ha, neg_smul,
      h4 i j hij hi hj]
  · simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul, neg_neg,
      hlam, neg_smul, one_smul, h5 i j hij hi hj]
  · simp only [neg_mul, mul_neg, smul_mul_assoc, neg_neg, neg_smul, h6 i j hij hi hj]
  · simp only [neg_mul, mul_neg, mul_smul_comm, smul_neg, neg_neg, neg_smul, h7 i j hij hi hj]

variable (site : ℕ → X) (lam : k)

/-- The crossing of the model at the sites `site i` and `site (i + 1)`. -/
def gOp (i : ℕ) : Module.End k ((X → Λ) → k) :=
  lam • permOp k (Equiv.swap (site i) (site (i + 1)))

/-- The inverse crossing of the model at the sites `site i` and `site (i + 1)`. -/
def hOp (i : ℕ) : Module.End k ((X → Λ) → k) :=
  -lam • permOp k (Equiv.swap (site i) (site (i + 1)))

/-- The cup–cap of the model at the sites `site i` and `site (i + 1)`. -/
def eOp (i : ℕ) : Module.End k ((X → Λ) → k) :=
  -capOp k (site i) (site (i + 1))

/-- The operators of the model at neighbouring sites form a family with twist parameter `-lam`,
skein parameter `0` and loop value `-card Λ`. -/
theorem isFamily {L : ℕ} (hsite : ∀ i j, i ≤ L → j ≤ L → site i = site j → i = j)
    {a : kˣ} (ha : (a : k) = -lam) (hlam : lam * lam = -1) :
    IsFamily (A := Module.End k ((X → Λ) → k)) a 0 (-(Fintype.card Λ : k)) L
      (gOp (Λ := Λ) site lam) (hOp site lam) (eOp site) := by
  have hne : ∀ i j, i ≤ L → j ≤ L → i ≠ j → site i ≠ site j :=
    fun i j hi hj hij h => hij (hsite i j hi hj h)
  refine isFamily_of_brauer (S := fun i => permOp k (Equiv.swap (site i) (site (i + 1))))
    (C := fun i => capOp k (site i) (site (i + 1))) ha hlam
    (fun i _ => permOp_swap_mul_self _ _)
    (fun i j hij hj => (permOp_swap_commute (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega))).eq)
    (fun i j hij hj => (permOp_swap_commute_capOp (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega))).eq)
    (fun i j hij hj => (permOp_swap_commute_capOp (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega))).eq.symm)
    (fun i j hij hj => (capOp_commute (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega))).eq)
    (fun i hi => permOp_swap_braid (hne _ _ (by omega) (by omega) (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) (by omega) (by omega)))
    (fun i _ => permOp_swap_mul_capOp _ _) (fun i _ => capOp_mul_permOp_swap _ _)
    (fun i hi => capOp_mul_self (hne _ _ (by omega) (by omega) (by omega)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    have h3 : ∀ i, i + 1 < L → site i ≠ site (i + 1) ∧ site i ≠ site (i + 1 + 1) ∧
        site (i + 1) ≠ site (i + 1 + 1) := fun i hi =>
      ⟨hne _ _ (by omega) (by omega) (by omega), hne _ _ (by omega) (by omega) (by omega),
        hne _ _ (by omega) (by omega) (by omega)⟩
    rintro i j (rfl | rfl) hi hj
  · exact capOp_mul_capOp_mul_capOp (h3 i hj).1 (h3 i hj).2.1 (h3 i hj).2.2
  · rw [capOp_comm (site (j + 1)) (site (j + 1 + 1)), capOp_comm (site j) (site (j + 1))]
    exact capOp_mul_capOp_mul_capOp (h3 j hi).2.2.symm (h3 j hi).2.1.symm (h3 j hi).1.symm
  · exact permOp_mul_permOp_mul_capOp (h3 i hj).1 (h3 i hj).2.1 (h3 i hj).2.2
  · rw [capOp_comm (site (j + 1)) (site (j + 1 + 1)), capOp_comm (site j) (site (j + 1)),
      Equiv.swap_comm (site (j + 1)) (site (j + 1 + 1)), Equiv.swap_comm (site j) (site (j + 1))]
    exact permOp_mul_permOp_mul_capOp (h3 j hi).2.2.symm (h3 j hi).2.1.symm (h3 j hi).1.symm
  · exact capOp_mul_permOp_mul_permOp (h3 i hj).1 (h3 i hj).2.1 (h3 i hj).2.2
  · rw [capOp_comm (site (j + 1)) (site (j + 1 + 1)), capOp_comm (site j) (site (j + 1)),
      Equiv.swap_comm (site (j + 1)) (site (j + 1 + 1)), Equiv.swap_comm (site j) (site (j + 1))]
    exact capOp_mul_permOp_mul_permOp (h3 j hi).2.2.symm (h3 j hi).2.1.symm (h3 j hi).1.symm
  · exact capOp_mul_permOp_mul_capOp (h3 i hj).1 (h3 i hj).2.1 (h3 i hj).2.2
  · rw [capOp_comm (site (j + 1)) (site (j + 1 + 1)),
      Equiv.swap_comm (site j) (site (j + 1))]
    exact capOp_mul_permOp_mul_capOp (h3 j hi).2.2.symm (h3 j hi).2.1.symm (h3 j hi).1.symm
  · exact permOp_mul_capOp_mul_permOp (h3 i hj).1 (h3 i hj).2.1 (h3 i hj).2.2
  · rw [capOp_comm (site (j + 1)) (site (j + 1 + 1)), capOp_comm (site j) (site (j + 1)),
      Equiv.swap_comm (site (j + 1)) (site (j + 1 + 1)), Equiv.swap_comm (site j) (site (j + 1))]
    exact permOp_mul_capOp_mul_permOp (h3 j hi).2.2.symm (h3 j hi).2.1.symm (h3 j hi).1.symm
  · exact permOp_mul_capOp_mul_capOp (h3 i hj).1 (h3 i hj).2.1 (h3 i hj).2.2
  · rw [capOp_comm (site (j + 1)) (site (j + 1 + 1)), capOp_comm (site j) (site (j + 1)),
      Equiv.swap_comm (site (j + 1)) (site (j + 1 + 1)), Equiv.swap_comm (site j) (site (j + 1))]
    exact permOp_mul_capOp_mul_capOp (h3 j hi).2.2.symm (h3 j hi).2.1.symm (h3 j hi).1.symm
  · exact capOp_mul_capOp_mul_permOp (h3 i hj).1 (h3 i hj).2.1 (h3 i hj).2.2
  · rw [capOp_comm (site (j + 1)) (site (j + 1 + 1)), capOp_comm (site j) (site (j + 1)),
      Equiv.swap_comm (site (j + 1)) (site (j + 1 + 1)), Equiv.swap_comm (site j) (site (j + 1))]
    exact capOp_mul_capOp_mul_permOp (h3 j hi).2.2.symm (h3 j hi).2.1.symm (h3 j hi).1.symm

end Family

end Brauer

end BMWAlgebraB
