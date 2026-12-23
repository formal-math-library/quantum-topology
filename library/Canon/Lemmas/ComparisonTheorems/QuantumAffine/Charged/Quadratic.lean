/-
The quadratic and the Serre relations of a seed, and the relations of the currents at two nodes.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Charged.Cartan
import Canon.Lemmas.QuantumGroup.GTL.SymmetricSerre

/-!
# The relations among the currents of a seed

A multiple of each Cartan mode by a power of the central element shifts the currents of one sign
without the central element.  In finite type the Cartan modes at two nodes act independently, so
that a relation in degree zero spreads to all degrees.

## Main statements

* `ComparisonTheorems.QuantumAffine.ChargedSeed.exchangeDefect_eq_zero`: the quadratic relations.
* `ComparisonTheorems.QuantumAffine.ChargedSeed.commute_x_ne`: currents at two nodes.
* `ComparisonTheorems.QuantumAffine.ChargedSeed.serreExpr_eq_zero`: the Drinfeld–Serre relations.
-/

namespace ComparisonTheorems.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop Finset

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Two independent equations in two unknowns. -/
theorem eq_zero_of_det {V : Type*} [AddCommGroup V] [Module ℂ V] {a b c d : ℂ}
    (h : a * d - b * c ≠ 0) {y z : V} (h1 : a • y + b • z = 0) (h2 : c • y + d • z = 0) :
    y = 0 ∧ z = 0 := by
  constructor <;> refine (smul_eq_zero_iff_right h).1 ?_
  · linear_combination (norm := module) d • h1 - b • h2
  · linear_combination (norm := module) a • h2 - c • h1

section Exchange

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A bracket that shifts two currents shifts the failure of their quadratic relation. -/
theorem lie_exchangeDefect_of_shift {b : A} {y z : ℤ → A} {t : ℤ} {c c' : ℂ}
    (hy : ∀ l, ⁅b, y l⁆ = c • y (t + l)) (hz : ∀ l, ⁅b, z l⁆ = c' • z (t + l)) (v : ℂ) (r l : ℤ) :
    ⁅b, exchangeDefect v y z r l⁆ =
      c • exchangeDefect v y z (t + r) l + c' • exchangeDefect v y z r (t + l) := by
  rw [lie_exchangeDefect]
  simp only [hy, hz, exchangeDefect, smul_mul_assoc, mul_smul_comm, ← add_assoc]
  module

/-- The failure of a quadratic relation with all degrees reversed. -/
theorem exchangeDefect_neg {v : ℂ} (hv : v ≠ 0) (y z : ℤ → A) (r l : ℤ) :
    exchangeDefect v (fun r => y (-r)) (fun r => z (-r)) (-(r + 1)) (-(l + 1)) =
      -v • exchangeDefect v⁻¹ y z r l := by
  simp only [exchangeDefect, smul_sub, smul_smul]
  ring_nf
  rw [mul_inv_cancel₀ hv]
  module

end Exchange

variable {I : Type} {R A : Type*} [CommRing R] [Algebra ℂ R] [Ring A] [Algebra ℂ A] [Algebra R A]
  [IsScalarTower ℂ R A] {C : CartanDatum I} {q : ℂˣ} {G : ℤ → R} {k : I → Aˣ}
  {x : ℤˣ → I → ℤ → A} {H : I → ℤ → A}

/-- The structure constants at two nodes are independent. -/
theorem hCoeff_det_ne_zero [Fintype I] (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    {i j : I} (hij : i ≠ j) {t : ℤ} (ht : t ≠ 0) :
    hCoeff C q i i t * hCoeff C q j j t - hCoeff C q i j t * hCoeff C q j i t ≠ 0 := by
  have e := qInt_det_ne_zero hC hq hij ht
  have ht' : (t : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Int.cast_ne_zero.2 ht)
  simp only [hCoeff, C.cartan_diag]
  refine ne_of_eq_of_ne (b := (t : ℂ)⁻¹ * (t : ℂ)⁻¹ * _) ?_ (mul_ne_zero (mul_ne_zero ht' ht') e)
  ring

namespace ChargedSeed

variable (h : ChargedSeed C q G k x H) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include h hq

/-- The Cartan modes, scaled so that the central element drops out of their action. -/
theorem lie_smul_H_x (s : ℤˣ) (i j : I) {t : ℤ} (ht : t ≠ 0) (l : ℤ) :
    ⁅G (s * |t|) • H i t, x s j l⁆ = (((s : ℤ) : ℂ) * hCoeff C q i j t) • x s j (t + l) := by
  rw [smul_lie, h.lie_H_x hq s i j ht, G_smul_comm, h.G_smul_smul, add_neg_cancel, h.G_zero,
    one_smul]

variable [Fintype I] (hC : C.IsFiniteType)
include hC

/-- The quadratic relations of the raising currents. -/
theorem exchangeDefect_one_eq_zero (i j : I) (r l : ℤ) :
    exchangeDefect ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) (x 1 i) (x 1 j) r l = 0 := by
  set v := ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ)
  have step : ∀ (a : I) {t : ℤ}, t ≠ 0 → ∀ {r l}, exchangeDefect v (x 1 i) (x 1 j) r l = 0 →
      hCoeff C q a i t • exchangeDefect v (x 1 i) (x 1 j) (t + r) l +
        hCoeff C q a j t • exchangeDefect v (x 1 i) (x 1 j) r (t + l) = 0 := by
    intro a t ht r l e
    have e' := lie_exchangeDefect_of_shift (h.lie_smul_H_x hq 1 a i ht) (h.lie_smul_H_x hq 1 a j ht)
      v r l
    rw [e, lie_zero] at e'
    simpa using e'.symm
  have h0 := h.upper.exchange i j
  rcases eq_or_ne i j with rfl | hij
  · have h1 : ∀ t, exchangeDefect v (x 1 i) (x 1 i) t 0 = 0 := fun t => by
      rcases eq_or_ne t 0 with rfl | ht
      · exact h0
      · have e := step i ht h0
        rw [exchangeDefect_comm v _ _ 0, ← smul_add, add_zero,
          smul_eq_zero_iff_right (hCoeff_self_ne_zero hq i ht), ← two_smul ℂ,
          smul_eq_zero_iff_right two_ne_zero] at e
        exact e
    rcases eq_or_ne r 0 with rfl | hr
    · rw [exchangeDefect_comm, h1]
    · have e := step i hr (r := 0) (l := l) (by rw [exchangeDefect_comm, h1])
      rw [exchangeDefect_comm v _ _ 0, h1, smul_zero, add_zero, add_zero,
        smul_eq_zero_iff_right (hCoeff_self_ne_zero hq i hr)] at e
      exact e
  · have key : ∀ {t : ℤ}, t ≠ 0 → ∀ {r l}, exchangeDefect v (x 1 i) (x 1 j) r l = 0 →
        exchangeDefect v (x 1 i) (x 1 j) (t + r) l = 0 ∧
          exchangeDefect v (x 1 i) (x 1 j) r (t + l) = 0 := fun ht _ _ e =>
      eq_zero_of_det (hCoeff_det_ne_zero hC hq hij ht) (step i ht e) (step j ht e)
    have h1 : exchangeDefect v (x 1 i) (x 1 j) r 0 = 0 := by
      rcases eq_or_ne r 0 with rfl | hr
      · exact h0
      · simpa using (key hr h0).1
    rcases eq_or_ne l 0 with rfl | hl
    · exact h1
    · simpa using (key hl h1).2

/-- **The quadratic relations.** -/
theorem exchangeDefect_eq_zero (s : ℤˣ) (i j : I) (r l : ℤ) :
    exchangeDefect ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) (x s i) (x s j) r l = 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h.exchangeDefect_one_eq_zero hq hC i j r l
  · have e := h.flip.exchangeDefect_one_eq_zero hq hC i j (-(r + 1)) (-(l + 1))
    rw [exchangeDefect_neg (Units.ne_zero _), neg_smul, neg_eq_zero,
      smul_eq_zero_iff_right (Units.ne_zero _)] at e
    simpa using e

/-- **Currents of opposite signs at two nodes commute.** -/
theorem commute_x_ne {i j : I} (hij : i ≠ j) (r l : ℤ) : Commute (x 1 i r) (x (-1) j l) := by
  have step : ∀ {t : ℤ}, t ≠ 0 → ∀ {r l}, ⁅x 1 i r, x (-1) j l⁆ = 0 →
      ⁅x 1 i (t + r), x (-1) j l⁆ = 0 ∧ ⁅x 1 i r, x (-1) j (t + l)⁆ = 0 := by
    intro t ht r l e
    have e' : ∀ a, hCoeff C q a i t • G (-|t|) • ⁅x 1 i (t + r), x (-1) j l⁆ +
        hCoeff C q a j t • -(G |t| • ⁅x 1 i r, x (-1) j (t + l)⁆) = 0 := fun a => by
      have e' := leibniz_lie (H a t) (x 1 i r) (x (-1) j l)
      rw [e, lie_zero, h.lie_H_x hq 1 a i ht, h.lie_H_x hq (-1) a j ht] at e'
      simpa using e'.symm
    obtain ⟨e1, e2⟩ := eq_zero_of_det (hCoeff_det_ne_zero hC hq hij ht) (e' i) (e' j)
    have e3 := congrArg (G |t| • ·) e1
    have e4 := congrArg (G (-|t|) • ·) e2
    simp only [h.G_smul_smul, smul_neg, neg_eq_zero, add_neg_cancel, neg_add_cancel, h.G_zero,
      one_smul, smul_zero] at e3 e4
    exact ⟨e3, e4⟩
  have h1 : ⁅x 1 i r, x (-1) j 0⁆ = 0 := by
    rcases eq_or_ne r 0 with rfl | hr
    · exact (h.x_ne i j hij).lie_eq
    · simpa using (step hr (h.x_ne i j hij).lie_eq).1
  rcases eq_or_ne l 0 with rfl | hl
  · exact commute_iff_lie_eq.2 h1
  · exact commute_iff_lie_eq.2 (by simpa using (step hl h1).2)

/-- The Serre relations with one current of any degree. -/
theorem sum_serreWord_eq_zero (s : ℤˣ) {i j : I} (hij : i ≠ j) (l : ℤ) :
    ∑ t ∈ range (C.serreExp i j + 1),
      ((-1 : ℂ) ^ t * qBinomial (qPow C q i) (C.serreExp i j) t) •
        GTL.serreWord t (fun _ : Fin (C.serreExp i j) => x s i 0) (x s j l) = 0 := by
  set coef : ℕ → ℂ := fun t => (-1 : ℂ) ^ t * qBinomial (qPow C q i) (C.serreExp i j) t
  have h0 : ∑ t ∈ range (C.serreExp i j + 1),
      coef t • GTL.serreWord t (fun _ : Fin (C.serreExp i j) => x s i 0) (x s j 0) = 0 := by
    have hs : qSerre ℂ (qPow C q i) (C.serreExp i j) (x s i 0) (x s j 0) = 0 := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact h.upper.serre i j hij
      · exact h.lower.serre i j hij
    refine Eq.trans (sum_congr rfl fun t ht => ?_)
      ((quantizedEnveloping.sum_range_serre_eq_zero_iff _ _ _ _).2 hs)
    rw [GTL.serreWord, List.ofFn_const, List.take_replicate, List.drop_replicate,
      List.prod_replicate, List.prod_replicate, min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 ht))]
  rcases eq_or_ne l 0 with rfl | hl
  · exact h0
  have e : ∀ a, hCoeff C q a i l • (∑ t ∈ range (C.serreExp i j + 1), coef t •
      ∑ p, GTL.serreWord t (Function.update (fun _ : Fin (C.serreExp i j) => x s i 0) p (x s i l))
        (x s j 0)) + hCoeff C q a j l • ∑ t ∈ range (C.serreExp i j + 1),
      coef t • GTL.serreWord t (fun _ : Fin (C.serreExp i j) => x s i 0) (x s j l) = 0 := by
    intro a
    have e := congrArg (⁅G (s * |l|) • H a l, ·⁆) h0
    refine smul_right_injective A (Int.cast_ne_zero.2 s.ne_zero : ((s : ℤ) : ℂ) ≠ 0) ?_
    have hw : ∀ (b : A) t (f : Fin (C.serreExp i j) → A) (y : A), ⁅b, GTL.serreWord t f y⁆ =
        ∑ p, GTL.serreWord t (Function.update f p ⁅b, f p⁆) y + GTL.serreWord t f ⁅b, y⁆ :=
      fun b t f y => GTL.commutator_serreWord b t f y
    have hy : ∀ t (f : Fin (C.serreExp i j) → A) (c : ℂ) (y : A),
        GTL.serreWord t f (c • y) = c • GTL.serreWord t f y := fun t f c y => by
      simp only [GTL.serreWord, mul_smul_comm, smul_mul_assoc]
    simp only [lie_zero, lie_sum, lie_smul (_ : ℂ), hw, h.lie_smul_H_x hq s a _ hl, hy,
      GTL.serreWord_update_smul, add_zero, smul_add, sum_add_distrib, ← smul_sum,
      smul_comm (coef _)] at e
    simp only [smul_add, smul_zero, smul_smul]
    exact e
  exact (eq_zero_of_det (hCoeff_det_ne_zero hC hq hij hl) (e i) (e j)).2

/-- **The Drinfeld–Serre relations.** -/
theorem serreExpr_eq_zero (s : ℤˣ) {i j : I} (hij : i ≠ j) (r : Fin (C.serreExp i j) → ℤ) (l : ℤ) :
    serreExpr C q (x s) i j r l = 0 :=
  GTL.symmetrised_serre_eq_zero
    (fun t => (-1 : ℂ) ^ t * qBinomial (qPow C q i) (C.serreExp i j) t)
    (H := fun t => G (s * |t|) • H i t)
    (fun t ht l => by rw [add_comm l]; exact h.lie_smul_H_x hq s i i ht l)
    (fun t ht l => by rw [add_comm l]; exact h.lie_smul_H_x hq s i j ht l)
    (fun t ht => mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) (hCoeff_self_ne_zero hq i ht))
    (h.sum_serreWord_eq_zero hq hC s hij) r l

end ChargedSeed

end ComparisonTheorems.QuantumAffine
