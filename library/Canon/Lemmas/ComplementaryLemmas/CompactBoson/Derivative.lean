import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Correlator
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The change of the correlators with the radius

The derivative of the correlators of the free boson on a circle of radius `exp t` with respect to
`t`.
-/

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.CompactBoson

variable {l : List (Label × ℂ)} {t : ℝ}

/-- The derivative of a sum over pairings in the one-body term. -/
theorem hasDerivAt_wick {ι : Type*} [DecidableEq ι] {G : ι → ι → ℂ} (hG : ∀ a b, G a b = G b a)
    {P : ℝ → ι → ℂ} {P' : ι → ℂ} (h : ∀ a, HasDerivAt (fun u => P u a) (P' a) t) (X : Finset ι) :
    HasDerivAt (fun u => wick G (P u) X) (∑ a ∈ X, P' a * wick G (P t) (X.erase a)) t := by
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simpa using hasDerivAt_const t (1 : ℂ)
    obtain ⟨Y, hzY, rfl⟩ : ∃ Y, z ∉ Y ∧ insert z Y = X :=
      ⟨X.erase z, Finset.notMem_erase z X, Finset.insert_erase hz⟩
    have h1 : ∀ Z ⊆ Y, HasDerivAt (fun u => wick G (P u) Z)
        (∑ a ∈ Z, P' a * wick G (P t) (Z.erase a)) t := fun Z hZ =>
      ih Z (hZ.trans_ssubset (Finset.ssubset_insert hzY))
    have h2 := ((h z).mul (h1 Y subset_rfl)).add (HasDerivAt.fun_sum fun a (_ : a ∈ Y) =>
      (h1 _ (Finset.erase_subset a Y)).const_mul (G z a))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u =>
      wick_insert hG hzY)
    have h3 : ∀ b ∈ Y, P' b * wick G (P t) ((insert z Y).erase b) =
        P t z * (P' b * wick G (P t) (Y.erase b)) +
          ∑ a ∈ Y.erase b, G z a * (P' b * wick G (P t) ((Y.erase a).erase b)) := fun b hb => by
      have h4 : z ≠ b := fun h => hzY (h ▸ hb)
      rw [Finset.erase_insert_of_ne h4, wick_insert hG fun h => hzY (Finset.mem_of_mem_erase h),
        mul_add, Finset.mul_sum, mul_left_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.erase_right_comm, mul_left_comm]
    rw [Finset.sum_insert hzY, Finset.erase_insert hzY, Finset.sum_congr rfl h3,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_erase_comm]
    simp only [Finset.mul_sum, add_assoc]

/-- The derivative of the left momentum is minus the right one. -/
theorem hasDerivAt_momenta_fst (f : Label) (t : ℝ) :
    HasDerivAt (fun u => (momenta (Real.exp u) f).1) (-(momenta (Real.exp t) f).2) t := by
  have h1 := (Real.hasDerivAt_exp t)
  have h2 := (h1.fun_inv (Real.exp_ne_zero t)).const_mul ((charge f).1 : ℝ)
  have h3 := (h1.const_mul ((charge f).2 : ℝ)).div_const 2
  refine (h2.add h3).congr_deriv ?_
  have := Real.exp_ne_zero t
  simp only [momenta, FreeBoson.momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  field_simp
  ring

/-- The derivative of the right momentum is minus the left one. -/
theorem hasDerivAt_momenta_snd (f : Label) (t : ℝ) :
    HasDerivAt (fun u => (momenta (Real.exp u) f).2) (-(momenta (Real.exp t) f).1) t := by
  have h1 := (Real.hasDerivAt_exp t)
  have h2 := (h1.fun_inv (Real.exp_ne_zero t)).const_mul ((charge f).1 : ℝ)
  have h3 := (h1.const_mul ((charge f).2 : ℝ)).div_const 2
  refine (h2.sub h3).congr_deriv ?_
  have := Real.exp_ne_zero t
  simp only [momenta, FreeBoson.momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  field_simp
  ring

/-- The derivative of the mean of a current. -/
theorem hasDerivAt_current {p : ℝ → Label → ℝ} {p' : Label → ℝ}
    (h : ∀ f, HasDerivAt (fun u => p u f) (-(p' f)) t) (l : List (Label × ℂ)) (z : ℂ) :
    HasDerivAt (fun u => current (p u) l z) (-(current p' l z)) t := by
  induction l with
  | nil => simpa [current] using hasDerivAt_const t (0 : ℂ)
  | cons q l ih =>
    have h1 := ((h q.1).ofReal_comp.div_const (z - q.2)).add ih
    simp only [current, List.map_cons, List.sum_cons] at h1 ⊢
    refine h1.congr_deriv ?_
    push_cast
    ring

/-- The derivative of the part of the holomorphic currents. -/
theorem hasDerivAt_currentPart {p : ℝ → Label → ℝ} {p' : Label → ℝ}
    (h : ∀ f, HasDerivAt (fun u => p u f) (-(p' f)) t) (l : List (Label × ℂ)) :
    HasDerivAt (fun u => currentPart (p u) l) (-∑ a ∈ marginalPoints l,
      current p' l a * wick propagator (current (p t) l) ((marginalPoints l).erase a)) t := by
  refine (hasDerivAt_wick propagator_comm (hasDerivAt_current h l) _).congr_deriv ?_
  simp only [neg_mul, Finset.sum_neg_distrib]

/-- The logarithmic derivative of a product over a list. -/
theorem hasDerivAt_list_prod {α : Type*} {f : ℝ → α → ℂ} {g : α → ℂ} {l : List α}
    (h : ∀ a ∈ l, HasDerivAt (fun u => f u a) (f t a * g a) t) :
    HasDerivAt (fun u => (l.map (f u)).prod) ((l.map (f t)).prod * (l.map g).sum) t := by
  induction l with
  | nil => simpa using hasDerivAt_const t (1 : ℂ)
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ((h a List.mem_cons_self).mul
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))).congr_deriv ?_
    ring

/-- The logarithmic derivative of a product over the pairs of a list. -/
theorem hasDerivAt_pairProd {α : Type*} {e : ℝ → α → α → ℂ} {g : α → α → ℂ} {l : List α}
    (hg : ∀ a, g a a = 0)
    (h : l.Pairwise fun a b => HasDerivAt (fun u => e u a b) (e t a b * (g a b + g b a)) t) :
    HasDerivAt (fun u => pairProd (e u) l)
      (pairProd (e t) l * (l.map fun a => (l.map (g a)).sum).sum) t := by
  induction l with
  | nil => simpa [pairProd] using hasDerivAt_const t (1 : ℂ)
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    refine ((hasDerivAt_list_prod h.1).mul (ih h.2)).congr_deriv ?_
    simp only [pairProd, List.map_cons, List.sum_cons, hg, zero_add, List.sum_map_add]
    ring

/-- The logarithm in the derivative of the factor of a pair. -/
def logTerm (R : ℝ) (q r : Label × ℂ) : ℝ :=
  (momenta R q.1).1 * (momenta R r.1).2 * Real.log ‖q.2 - r.2‖

theorem hasDerivAt_pairFactor {q r : Label × ℂ} (h : q.2 ≠ r.2) (t : ℝ) :
    HasDerivAt (fun u => pairFactor (Real.exp u) q r) (pairFactor (Real.exp t) q r *
      (-2 * (logTerm (Real.exp t) q r : ℂ) + -2 * (logTerm (Real.exp t) r q : ℂ))) t := by
  have h0 : 0 < ‖q.2 - r.2‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have h1 := ((hasDerivAt_momenta_fst q.1 t).mul (hasDerivAt_momenta_fst r.1 t)).add
    ((hasDerivAt_momenta_snd q.1 t).mul (hasDerivAt_momenta_snd r.1 t))
  have h2 := (h1.const_rpow h0).ofReal_comp.mul_const
    (((q.2 - r.2) / ‖q.2 - r.2‖) ^
        ((charge q.1).1 * (charge r.1).2 + (charge q.1).2 * (charge r.1).1) *
      (-1) ^ ((charge q.1).1 * (charge r.1).2))
  refine h2.congr_deriv ?_
  simp only [pairFactor, logTerm, norm_sub_rev r.2, Pi.add_apply, Pi.mul_apply]
  push_cast
  ring

/-- The contribution of the holomorphic currents after an exchange of the charges `p` at one point
for other charges `p'`. -/
def exchangedPart (p p' : Label → ℝ) (l : List (Label × ℂ)) : ℂ :=
  ∑ a ∈ marginalPoints l,
    current p' l a * wick propagator (current p l) ((marginalPoints l).erase a)

/-- The derivative of the correlator with respect to the logarithm of the radius. -/
def variation (R : ℝ) (l : List (Label × ℂ)) : ℂ :=
  if (l.map fun q => charge q.1).sum = 0 then
    -(exchangedPart (fun f => (momenta R f).1) (fun f => (momenta R f).2) l *
        conj (currentPart (fun f => (momenta R f).2) l) +
      currentPart (fun f => (momenta R f).1) l *
        conj (exchangedPart (fun f => (momenta R f).2) (fun f => (momenta R f).1) l) +
      2 * (l.map fun q => (l.map fun r => (logTerm R q r : ℂ)).sum).sum *
        (currentPart (fun f => (momenta R f).1) l *
          conj (currentPart (fun f => (momenta R f).2) l))) * pairProd (pairFactor R) l
  else 0

/-- **The derivative of the correlators in the radius.** -/
theorem hasDerivAt_correlator (hl : l.Pairwise fun q r => q.2 ≠ r.2) (t : ℝ) :
    HasDerivAt (fun u => correlator (Real.exp u) l) (variation (Real.exp t) l) t := by
  by_cases h : (l.map fun q => charge q.1).sum = 0
  · simp only [correlator, variation, if_pos h]
    have h1 := hasDerivAt_currentPart (fun f => hasDerivAt_momenta_fst f t) l
    have h2 := hasDerivAt_currentPart (fun f => hasDerivAt_momenta_snd f t) l
    have h3 := hasDerivAt_pairProd (g := fun q r => -2 * (logTerm (Real.exp t) q r : ℂ))
      (by simp [logTerm]) (hl.imp fun h => hasDerivAt_pairFactor h t)
    refine ((h1.mul h2.star).mul h3).congr_deriv ?_
    simp only [List.sum_map_mul_left, starRingEnd_apply, star_neg, Pi.mul_apply, exchangedPart]
    ring
  · simp only [correlator, variation, if_neg h]
    exact hasDerivAt_const t 0

end ComplementaryLemmas.CompactBoson
