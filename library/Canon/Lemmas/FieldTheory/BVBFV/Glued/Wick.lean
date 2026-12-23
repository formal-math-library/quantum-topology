/-
Wick's rule: contracting two Gaussians gives a Gaussian.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Dependence
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedQuadratic
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Splitting

/-!
# Wick's rule along common fields

The contraction of `exp S₁` and `exp S₂` along common fields, at entries `a` of the first space
and `c` of the second, is the value of the exponential of the glued quadratic functional at the
two lists joined.

## Main definitions and results

* `BVBFV.SeamData.wick`: the sum over all contractions.
* `BVBFV.SeamData.wick_eq_gluedValue`: it is the exponential of the glued functional.
-/

open Finset

universe u

noncomputable section

namespace BVBFV.SeamData

variable {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D] (d : SeamData W₁ W₂ D)

/-- The sum over the numbers and types of contracted fields. -/
def wick (a : List W₁.Point) (c : List W₂.Point) : ℂ :=
  ∑ k ∈ range (a.length + 1), d.ν ^ k / (k.factorial : ℂ) *
    ∑ q : Fin k → D, d.crossSign q (W₁.listDegree a) * d.contracted q a c

/-- Contractions beyond the number of entries add nothing. -/
theorem wick_eq_sum {a : List W₁.Point} (c : List W₂.Point) {K : ℕ} (hK : a.length ≤ K) :
    d.wick a c = ∑ k ∈ range (K + 1), d.ν ^ k / (k.factorial : ℂ) *
      ∑ q : Fin k → D, d.crossSign q (W₁.listDegree a) * d.contracted q a c := by
  refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
  rw [mem_range] at hk
  simp [d.contracted_eq_zero _ (show a.length < k by omega)]

/-- The summand left by one contraction of a type with the inserted entry. -/
def stepTerm {k : ℕ} (x : W₁.Point) (a : List W₁.Point) (c : List W₂.Point) (q₀ : D)
    (q : Fin k → D) : ℂ :=
  d.lam * d.ε q₀ * koszulSign ℂ (d.parity q₀) (d.parity q₀) *
    koszulSign ℂ (d.parity q₀) (W₁.listDegree a) *
    (d.crossSign q (W₁.listDegree a) *
      d.contracted q a (d.secondPoint q₀ (d.partner x q₀) :: c))

/-- An entry which is zero is contracted to zero. -/
theorem contracted_secondPoint_zero {k : ℕ} (q : Fin k → D) (a : List W₁.Point)
    (c : List W₂.Point) (q₀ : D) : d.contracted q a (d.secondPoint q₀ 0 :: c) = 0 := by
  obtain ⟨T, cf, J, hJ⟩ := d.isRepresentable_dependence q a
  rw [contracted, pairedValue_eq (fun i => d.nondegenerate (q i)) hJ]
  have hf := exp_mem d.quadratic₂.1
  refine sum_eq_zero fun t _ => ?_
  rw [secondMap_apply, formalFunctionals_perm_cons hf, d.apply_second_zero hf, mul_zero, mul_zero]

/-- The signs of one contraction taken out. -/
theorem step_eq {k : ℕ} (q : Fin (k + 1) → D) (x : W₁.Point) (a : List W₁.Point)
    (c : List W₂.Point) (i : Fin (k + 1)) :
    d.crossSign q (W₁.degree x.1 + W₁.listDegree a) * (d.stepCoefficient q x i *
        (koszulSign ℂ ((List.ofFn fun j => d.parity (q j)).take (i : ℕ)).sum (d.parity (q i)) *
          koszulSign ℂ (d.totalParity fun j => q (i.succAbove j)) (d.parity (q i))) *
        d.contracted (fun j => q (i.succAbove j)) a
          (d.secondPoint (q i) (d.partner x (q i)) :: c)) =
      d.stepTerm x a c (q i) fun j => q (i.succAbove j) := by
  rcases d.partner_eq_zero_or_parity x (q i) with h | h
  · simp [stepTerm, h, d.contracted_secondPoint_zero]
  · have hb : ∀ b, koszulSign ℂ (W₁.degree x.1) b = koszulSign ℂ (d.parity (q i)) b := fun b => by
      rw [koszulSign_comm, h, koszulSign_comm]
    have hsplit : d.crossSign q (W₁.degree x.1 + W₁.listDegree a) =
        d.crossSign q (W₁.listDegree a) * koszulSign ℂ (W₁.degree x.1) (d.totalParity q) := by
      rw [crossSign, crossSign, koszulSign_add_right, koszulSign_comm (d.totalParity q)
        (W₁.degree x.1)]
      ring
    rw [hsplit, stepCoefficient, stepTerm, d.crossSign_succAbove q i (W₁.listDegree a),
      hb, hb, hb,
      koszulSign_comm ((List.ofFn fun j => d.parity (q j)).take (i : ℕ)).sum (d.parity (q i)),
      koszulSign_comm (d.totalParity fun j => q (i.succAbove j)) (d.parity (q i))]
    have e1 := koszulSign_mul_self (R := ℂ) (d.parity (q i)) (d.totalParity q)
    have e2 := koszulSign_mul_self (R := ℂ) (d.parity (q i))
      ((List.ofFn fun j => d.parity (q j)).take (i : ℕ)).sum
    have e3 := koszulSign_mul_self (R := ℂ) (d.parity (q i))
      (d.totalParity fun j => q (i.succAbove j))
    set X := koszulSign ℂ (d.parity (q i)) (d.totalParity q)
    set Y := koszulSign ℂ (d.parity (q i)) ((List.ofFn fun j => d.parity (q j)).take (i : ℕ)).sum
    set Z := koszulSign ℂ (d.parity (q i)) (d.totalParity fun j => q (i.succAbove j))
    calc _ = X * X * (Y * Y) * (Z * Z) * (d.lam * d.ε (q i) *
          koszulSign ℂ (d.parity (q i)) (d.parity (q i)) *
          koszulSign ℂ (d.parity (q i)) (W₁.listDegree a) *
          (d.crossSign (fun j => q (i.succAbove j)) (W₁.listDegree a) *
            d.contracted (fun j => q (i.succAbove j)) a
              (d.secondPoint (q i) (d.partner x (q i)) :: c))) := by ring
      _ = _ := by rw [e1, e2, e3, one_mul, one_mul, one_mul]

/-- A sum over types split at one place. -/
theorem sum_types_succAbove {k : ℕ} (F : D → (Fin k → D) → ℂ) (i : Fin (k + 1)) :
    ∑ q : Fin (k + 1) → D, F (q i) (fun j => q (i.succAbove j)) =
      ∑ q₀, ∑ q : Fin k → D, F q₀ q := by
  classical
  rw [← (Fin.insertNthEquiv (fun _ => D) i).sum_comp, Fintype.sum_prod_type]
  simp

/-- The one-field contractions in degree `k + 1`. -/
theorem sum_step {k : ℕ} (x : W₁.Point) (a : List W₁.Point) (c : List W₂.Point) :
    ∑ q : Fin (k + 1) → D, ∑ i : Fin (k + 1),
        d.stepTerm x a c (q i) (fun j => q (i.succAbove j)) =
      (k + 1 : ℂ) * ∑ q₀, ∑ q : Fin k → D, d.stepTerm x a c q₀ q := by
  rw [sum_comm]
  simp [sum_types_succAbove]

/-- **An entry inserted in the sum over contractions.** -/
theorem wick_cons (x : W₁.Point) (a : List W₁.Point) (c : List W₂.Point) :
    d.wick (x :: a) c = mul (insertion x d.S₁) (fun l => d.wick l c) a +
      ∑ q₀, d.crossCoefficient q₀ * koszulSign ℂ (d.parity q₀) (W₁.listDegree a) *
        d.wick a (d.secondPoint q₀ (d.partner x q₀) :: c) := by
  have hL := d.quadratic₁.isLinearFunctional x
  have hsum : d.wick (x :: a) c = (∑ k ∈ range (a.length + 2), d.ν ^ k / (k.factorial : ℂ) *
      ∑ q : Fin k → D, d.crossSign q (W₁.degree x.1 + W₁.listDegree a) *
        mul (insertion x d.S₁) (fun l => d.contracted q l c) a) +
      ∑ k ∈ range (a.length + 1), d.ν ^ (k + 1) / ((k + 1).factorial : ℂ) *
        ((k + 1 : ℂ) * ∑ q₀, ∑ q : Fin k → D, d.stepTerm x a c q₀ q) := by
    rw [wick, List.length_cons, listDegree_cons,
      sum_range_succ' (fun k => d.ν ^ k / (k.factorial : ℂ) *
        ∑ q : Fin k → D, d.crossSign q (W₁.degree x.1 + W₁.listDegree a) *
          mul (insertion x d.S₁) (fun l => d.contracted q l c) a),
      sum_range_succ']
    rw [add_right_comm, ← sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) ?_
    · rw [← mul_add, ← d.sum_step x a c, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun q _ => ?_)
      rw [d.contracted_cons, mul_add, mul_sum]
      exact congrArg _ (sum_congr rfl fun i _ => d.step_eq q x a c i)
    · refine congrArg _ (sum_congr rfl fun q _ => congrArg _ ?_)
      rw [contracted_zero, exp_cons d.quadratic₁.2.1, mul_comm,
        show (fun l => d.contracted q l c) = exp d.S₂ c • exp d.S₁ from funext fun l => by
          rw [contracted_zero, Pi.smul_apply, smul_eq_mul, mul_comm],
        mul_smul', Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [mul_sum, ← mul_assoc]
    rw [sum_sigma', ← mul_linear_sum hL
      ((range (a.length + 2)).sigma fun k => (univ : Finset (Fin k → D)))
      (fun p : (Σ k, Fin k → D) => d.ν ^ p.1 / (p.1.factorial : ℂ) *
        d.crossSign p.2 (W₁.degree x.1 + W₁.listDegree a))
      (fun (p : Σ k, Fin k → D) l => d.contracted p.2 l c) a]
    refine mul_linear_congr_degree hL a fun l hl hdeg => ?_
    rw [d.wick_eq_sum c (K := a.length + 1) (by omega)]
    simp only [mul_sum, ← mul_assoc]
    rw [sum_sigma']
    refine sum_congr rfl fun p _ => ?_
    rw [d.crossSign_congr p.2 fun b => by rw [hdeg, add_comm]]
  · simp only [wick, mul_sum, stepTerm, crossCoefficient]
    rw [sum_comm (γ := D)]
    refine sum_congr rfl fun k _ => sum_congr rfl fun q₀ _ => sum_congr rfl fun q _ => ?_
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast at hk ⊢
    field_simp

/-- A derivative of the glued functional in the first space is linear, of the parity of the
entry. -/
theorem isLinearFunctional_glued_left (x : W₁.Point) :
    IsLinearFunctional (insertion (leftEntry W₂ x) d.glued) (W₁.degree x.1) :=
  d.isQuadratic_glued.isLinearFunctional (leftEntry W₂ x)

/-- A derivative of the glued functional in the second space is linear, of the parity of the
entry. -/
theorem isLinearFunctional_glued_right (x : W₂.Point) :
    IsLinearFunctional (insertion (rightEntry W₁ x) d.glued) (W₂.degree x.1) :=
  d.isQuadratic_glued.isLinearFunctional (rightEntry W₁ x)

/-- The exponential of the glued functional on entries of the second space alone. -/
theorem exp_glued_right : ∀ (N : ℕ) {c : List W₂.Point}, c.length = N →
    exp d.glued (c.map (rightEntry W₁)) = exp d.S₂ c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c hc
    match c, hc with
    | [], _ => simp
    | x :: c, hc =>
      have hL' := d.quadratic₂.isLinearFunctional x
      rw [List.map_cons, exp_cons d.isQuadratic_glued.2.1, exp_cons d.quadratic₂.2.1,
        mul_linear_map (d.isLinearFunctional_glued_right x) hL' (rightEntry W₁)
          (fun _ => rfl) _ fun y _ => d.glued_right_right x y]
      exact mul_linear_congr_degree hL' c fun l hl _ =>
        ih l.length (by simp at hc; omega) rfl

/-- The exponential of the glued functional on two lists joined. -/
def gluedValue (a : List W₁.Point) (c : List W₂.Point) : ℂ :=
  exp d.glued (a.map (leftEntry W₂) ++ c.map (rightEntry W₁))

/-- A field of the second kind put among the entries of the second space. -/
theorem gluedValue_second (a : List W₁.Point) (c : List W₂.Point) (q : D) (J : d.B q) :
    d.gluedValue a (d.secondPoint q J :: c) =
      mul (insertion (d.secondPoint q J) d.S₂) (fun l => d.gluedValue a l) c := by
  have hdegL : (W₁.prod W₂).listDegree (a.map (leftEntry W₂)) = W₁.listDegree a :=
    listDegree_map (φ := leftEntry W₂) (fun _ => rfl) a
  have hLJ := d.quadratic₂.isLinearFunctional (d.secondPoint q J)
  rw [gluedValue, List.map_cons, formalFunctionals_perm_cons
      (exp_mem d.isQuadratic_glued.1), hdegL,
    exp_cons_append d.isQuadratic_glued, mul_linear_eq_zero
      (d.isLinearFunctional_glued_right (d.secondPoint q J)) _ (l := a.map (leftEntry W₂)), zero_add, hdegL,
    mul_linear_map (d.isLinearFunctional_glued_right (d.secondPoint q J)) hLJ (rightEntry W₁) (fun _ => rfl) _
      fun y _ => d.glued_right_right _ y, ← mul_assoc]
  · rw [show (W₁.prod W₂).degree (rightEntry W₁ (d.secondPoint q J)).1 =
      W₂.degree (d.secondPoint q J).1 from rfl, koszulSign_comm (W₁.listDegree a),
      koszulSign_mul_self, one_mul]
    rfl
  · intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact d.glued_left_second z q J

/-- **Wick's rule along common fields.** -/
theorem wick_eq_gluedValue : ∀ (N : ℕ) {a : List W₁.Point}, a.length = N →
    ∀ c : List W₂.Point, d.wick a c = d.gluedValue a c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a ha c
    match a, ha with
    | [], _ =>
      simp [wick, gluedValue, contracted_zero, crossSign_zero, d.exp_glued_right c.length rfl]
    | x :: a, ha =>
      simp only [List.length_cons] at ha
      have hL := d.quadratic₁.isLinearFunctional x
      have hG := d.isLinearFunctional_glued_left x
      have hdegL : (W₁.prod W₂).listDegree (a.map (leftEntry W₂)) = W₁.listDegree a :=
        listDegree_map (φ := leftEntry W₂) (fun _ => rfl) a
      set Lc : List W₂.Point → ℂ := fun l => if l.length = 1 then
        ∑ q, d.crossCoefficient q * d.S₂ (d.secondPoint q (d.partner x q) :: l) else 0 with hLc
      have hLc' : IsLinearFunctional Lc (W₁.degree x.1) := by
        refine ⟨fun l hl => if_neg hl, fun b => funext fun l => ?_⟩
        rcases l with _ | ⟨y, _ | ⟨z, l⟩⟩
        · simp [twist, hLc]
        · have hc := d.cross_parity x y b
          have hv : Lc [y] = d.cross x y := if_pos rfl
          simp only [twist, Pi.smul_apply, smul_eq_mul, hv, listDegree_cons]
          rw [show W₂.listDegree ([] : List W₂.Point) = 0 from rfl, add_zero]
          linear_combination (koszulSign ℂ b (W₁.degree x.1)) * hc -
            koszulSign ℂ b (W₂.degree y.1) * d.cross x y *
              koszulSign_mul_self (R := ℂ) b (W₁.degree x.1)
        · simp [twist, hLc]
      rw [wick_cons]
      show _ = exp d.glued (leftEntry W₂ x :: (a.map (leftEntry W₂) ++ c.map (rightEntry W₁)))
      rw [exp_cons_append d.isQuadratic_glued]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [mul_linear_map hG hL (leftEntry W₂) (fun _ => rfl) _ fun y _ => d.glued_left_left x y]
        exact mul_linear_congr_degree hL a fun l hl _ => ih l.length (by omega) rfl c
      · rw [mul_linear_map hG hLc' (rightEntry W₁) (fun _ => rfl) _ fun y _ =>
          (d.glued_left_right x y).trans (if_pos rfl).symm, hdegL]
        show _ = koszulSign ℂ (W₁.degree x.1) (W₁.listDegree a) *
          mul Lc (fun l => d.gluedValue a l) c
        have hmul : mul Lc (fun l => d.gluedValue a l) c = ∑ q, d.crossCoefficient q *
            mul (insertion (d.secondPoint q (d.partner x q)) d.S₂)
              (fun l => d.gluedValue a l) c := by
          have hq : ∀ y, Lc [y] = ∑ q, d.crossCoefficient q *
              insertion (d.secondPoint q (d.partner x q)) d.S₂ [y] := fun y => if_pos rfl
          generalize (fun l => d.gluedValue a l) = g
          induction c generalizing g with
          | nil => simp [mul_linear_nil hLc', mul_linear_nil (d.quadratic₂.isLinearFunctional _)]
          | cons y c ihc =>
            simp only [mul_linear_cons hLc', mul_linear_cons (d.quadratic₂.isLinearFunctional _),
              hq, ihc (insertion y g), mul_add, sum_add_distrib, sum_mul, mul_sum]
            refine congrArg₂ (· + ·) (sum_congr rfl fun q _ => by ring)
              (sum_congr rfl fun q _ => ?_)
            rcases d.partner_eq_zero_or_parity x q with h | h
            · have h0 : ∀ l, insertion (d.secondPoint q (0 : d.B q)) d.S₂ l = 0 :=
                d.apply_second_zero d.quadratic₂.1 q
              rw [h, mul_linear_eq_zero (d.quadratic₂.isLinearFunctional _) _ fun z _ => h0 _]
              ring
            · simp only [secondPoint]
              rw [koszulSign_comm (W₁.degree x.1), h,
                koszulSign_comm (W₂.degree (d.secondIndex q)), d.degree_second]
              ring
        rw [hmul, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [ih a.length (by omega) rfl, gluedValue_second]
        rcases d.partner_eq_zero_or_parity x q with h | h
        · have h0 : ∀ l, insertion (d.secondPoint q (0 : d.B q)) d.S₂ l = 0 :=
            d.apply_second_zero d.quadratic₂.1 q
          rw [h, mul_linear_eq_zero (d.quadratic₂.isLinearFunctional _) _ fun z _ => h0 _]
          ring
        · rw [koszulSign_comm (W₁.degree x.1), h, koszulSign_comm (W₁.listDegree a)]
          ring

end BVBFV.SeamData
