/-
The dependence of a Gaussian on common fields is of finite rank.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.WickSigns
import Canon.Lemmas.FieldTheory.BVBFV.Glued.EntryMaps

/-!
# The dependence on common fields

The value of `exp S₁` on common fields of the first kind followed by given entries is of finite
rank in these fields, vanishes when there are more of them than entries, and its contraction with
`exp S₂` obeys a recursion in the entries.

## Main results

* `BVBFV.SeamData.isRepresentable_dependence`, `BVBFV.SeamData.dependence_eq_zero`.
* `BVBFV.SeamData.contracted_cons`.
-/

open Finset

universe u

noncomputable section

namespace BVBFV.SeamData

variable {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D] (d : SeamData W₁ W₂ D)

/-- The pairings of a list of types. -/
abbrev pairings {k : ℕ} (q : Fin k → D) :=
  fun i : Fin k => d.P (q i)

/-- The value of `exp S₁` on fields of the first kind followed by the entries `a`. -/
def dependence {k : ℕ} (q : Fin k → D) (a : List W₁.Point) (β : ∀ i, d.A (q i)) : ℂ :=
  exp d.S₁ ((List.ofFn fun i => d.first (q i) (β i)) ++ a)

/-- The value of `exp S₂` on fields of the second kind followed by the entries `c`. -/
def secondMap {k : ℕ} (q : Fin k → D) (c : List W₂.Point) :
    MultilinearMap ℝ (fun i => d.B (q i)) ℂ :=
  entryMultilinear (exp_mem d.quadratic₂.1) (fun i => d.secondIndex (q i))
    (fun i => d.second (q i)) c

/-- The values of the multilinear map. -/
theorem secondMap_apply {k : ℕ} (q : Fin k → D) (c : List W₂.Point) (J : ∀ i, d.B (q i)) :
    d.secondMap q c J = exp d.S₂ ((List.ofFn fun i => d.secondPoint (q i) (J i)) ++ c) := rfl

/-- The contraction of the dependence with `exp S₂` at given entries. -/
def contracted {k : ℕ} (q : Fin k → D) (a : List W₁.Point) (c : List W₂.Point) : ℂ :=
  pairedValue (d.pairings q) (d.dependence q a) (d.secondMap q c)

/-- The product of a linear functional with functions of finite rank. -/
theorem pairedValue_mul_linear {k : ℕ} {q : Fin k → D} {L : List W₁.Point → ℂ} {m : ℤ}
    (hL : IsLinearFunctional L m) (a : List W₁.Point)
    {g : (∀ i, d.A (q i)) → List W₁.Point → ℂ}
    (h : ∀ l : List W₁.Point, l.length + 1 = a.length →
      IsRepresentable (d.pairings q) fun β => g β l) :
    IsRepresentable (d.pairings q) (fun β => mul L (g β) a) ∧
      ∀ M, pairedValue (d.pairings q) (fun β => mul L (g β) a) M =
        mul L (fun l => pairedValue (d.pairings q) (fun β => g β l) M) a := by
  induction a generalizing g with
  | nil =>
    simp only [mul_linear_nil hL]
    exact pairedValue_zero fun i => d.nondegenerate _
  | cons y a ih =>
    obtain ⟨r₁, v₁⟩ := h a (by simp) |> fun r =>
      pairedValue_sum (fun i => d.nondegenerate (q i)) (fun _ : Unit => L [y]) fun _ => r
    obtain ⟨r₂, v₂⟩ := ih (g := fun β l => g β (y :: l)) fun l hl => h (y :: l) (by simp [hl])
    obtain ⟨r₃, v₃⟩ := pairedValue_sum (fun i => d.nondegenerate (q i))
      (fun _ : Unit => koszulSign ℂ m (W₁.degree y.1)) fun _ => r₂
    simp only [Fintype.univ_unit, sum_singleton] at r₁ v₁ r₃ v₃
    obtain ⟨r, v⟩ := pairedValue_add (fun i => d.nondegenerate (q i)) r₁ r₃
    simp only [mul_linear_cons hL]
    refine ⟨r, fun M => ?_⟩
    rw [show (fun β => L [y] * g β a + koszulSign ℂ m (W₁.degree y.1) * mul L (insertion y (g β)) a)
      = fun β => L [y] * g β a + koszulSign ℂ m (W₁.degree y.1) *
          mul L (fun l => g β (y :: l)) a from rfl, v M, v₁ M, v₃ M, v₂ M]
    rfl

/-- The coefficient of the contraction with the field of the `i`-th type, when an entry is
inserted. -/
def stepCoefficient {k : ℕ} (q : Fin (k + 1) → D) (x : W₁.Point) (i : Fin (k + 1)) : ℂ :=
  koszulSign ℂ (W₁.degree x.1) (d.totalParity q) *
    koszulSign ℂ (W₁.degree x.1) ((List.ofFn fun j => d.parity (q j)).take (i : ℕ)).sum *
      koszulSign ℂ (W₁.degree x.1) (d.parity (q i)) * d.lam

/-- **An entry inserted in the dependence.** -/
theorem dependence_cons {k : ℕ} (q : Fin (k + 1) → D) (x : W₁.Point) (a : List W₁.Point)
    (β : ∀ i, d.A (q i)) :
    d.dependence q (x :: a) β =
      mul (insertion x d.S₁) (fun l => d.dependence q l β) a +
        ∑ i, d.stepCoefficient q x i * ((d.P (q i) (β i) (d.partner x (q i)) : ℂ) *
          d.dependence (fun j => q (i.succAbove j)) a fun j => β (i.succAbove j)) := by
  have hL := d.quadratic₁.isLinearFunctional x
  rw [dependence, formalFunctionals_perm_cons (exp_mem d.quadratic₁.1),
    exp_cons_append d.quadratic₁, koszulSign_comm, d.parity_ofFn_first, mul_add, ← mul_assoc,
    koszulSign_mul_self, one_mul, mul_linear_ofFn hL, mul_sum, add_comm]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
  have hval : insertion x d.S₁ [d.first (q i) (β i)] =
      koszulSign ℂ (W₁.degree x.1) (d.parity (q i)) *
        (d.lam * (d.P (q i) (β i) (d.partner x (q i)) : ℂ)) := by
    show d.S₁ ([] ++ x :: d.first (q i) (β i) :: []) = _
    rw [d.quadratic₁.1.2.2 [] [] x (d.first (q i) (β i)), List.nil_append, d.partner_spec,
      d.degree_first]
  rw [d.parity_take_first, hval, stepCoefficient, dependence]
  ring

/-- **The dependence is of finite rank** and vanishes when there are more fields than entries. -/
theorem dependence_spec : ∀ (N : ℕ) {a : List W₁.Point}, a.length = N →
    ∀ {k : ℕ} (q : Fin k → D), IsRepresentable (d.pairings q) (d.dependence q a) ∧
      (N < k → ∀ β, d.dependence q a β = 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a ha k q
    match k, q, a, ha with
    | 0, q, a, ha =>
      have h : d.dependence q a = fun _ => exp d.S₁ a := funext fun β => by simp [dependence]
      rw [h]
      exact ⟨(isProductRep_of_isEmpty _).isRepresentable, fun hk => absurd hk (Nat.not_lt_zero _)⟩
    | k + 1, q, [], ha =>
      have h0 : ∀ β, d.dependence q [] β = 0 := fun β => by
        refine exp_eq_zero_of_isotropic d.quadratic₁ (by simp [List.ofFn_succ]) ?_
        intro x hx y hy
        rw [List.append_nil, List.mem_ofFn] at hx hy
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        exact d.isotropic₁ _ _ _ _
      exact ⟨(funext h0 : d.dependence q [] = fun _ => 0) ▸
        (pairedValue_zero fun i => d.nondegenerate (q i)).1, fun _ => h0⟩
    | k + 1, q, x :: a, ha =>
      have hlen : a.length < N := by simp at ha; omega
      have hL := d.quadratic₁.isLinearFunctional x
      have hmul := d.pairedValue_mul_linear hL a (g := fun β l => d.dependence q l β)
        fun l hl => (ih l.length (by omega) rfl q).1
      have hins := fun i : Fin (k + 1) => (pairedValue_insert (fun j => d.nondegenerate (q j)) i
        (d.partner x (q i)) (ih a.length hlen rfl fun j => q (i.succAbove j)).1).1
      have hsum := pairedValue_sum (fun j => d.nondegenerate (q j)) (d.stepCoefficient q x) hins
      refine ⟨?_, fun hk β => ?_⟩
      · rw [funext (d.dependence_cons q x a)]
        exact (pairedValue_add (fun j => d.nondegenerate (q j)) hmul.1 hsum.1).1
      · rw [d.dependence_cons]
        have hz : ∀ i : Fin (k + 1), d.dependence (fun j => q (i.succAbove j)) a
            (fun j => β (i.succAbove j)) = 0 := fun i =>
          (ih a.length hlen rfl fun j => q (i.succAbove j)).2 (by simp at ha; omega) _
        simp only [hz, mul_zero, sum_const_zero, add_zero]
        refine (mul_linear_congr_degree hL a (g' := fun _ => 0) fun l hl _ => ?_).trans
          (congrFun (mul_zero' (R := ℂ) (insertion x d.S₁)) a)
        exact (ih l.length (by omega) rfl q).2 (by simp at ha; omega) β

/-- The dependence is of finite rank. -/
theorem isRepresentable_dependence {k : ℕ} (q : Fin k → D) (a : List W₁.Point) :
    IsRepresentable (d.pairings q) (d.dependence q a) :=
  (d.dependence_spec a.length rfl q).1

/-- The dependence vanishes when there are more fields than entries. -/
theorem dependence_eq_zero {k : ℕ} (q : Fin k → D) {a : List W₁.Point} (h : a.length < k)
    (β : ∀ i, d.A (q i)) : d.dependence q a β = 0 :=
  (d.dependence_spec a.length rfl q).2 h β

/-- The contraction vanishes when there are more fields than entries. -/
theorem contracted_eq_zero {k : ℕ} (q : Fin k → D) {a : List W₁.Point} (h : a.length < k)
    (c : List W₂.Point) : d.contracted q a c = 0 := by
  rw [contracted, funext (d.dependence_eq_zero q h)]
  exact (pairedValue_zero fun i => d.nondegenerate (q i)).2 _

/-- Without contracted fields the values multiply. -/
theorem contracted_zero (q : Fin 0 → D) (a : List W₁.Point) (c : List W₂.Point) :
    d.contracted q a c = exp d.S₁ a * exp d.S₂ c := by
  have h : d.dependence q a = fun _ => exp d.S₁ a := funext fun β => by simp [dependence]
  rw [contracted, h, pairedValue_eq (fun i => d.nondegenerate (q i)) (isProductRep_of_isEmpty _)]
  simp [secondMap_apply]

/-- **An entry inserted in the contraction.** -/
theorem contracted_cons {k : ℕ} (q : Fin (k + 1) → D) (x : W₁.Point) (a : List W₁.Point)
    (c : List W₂.Point) :
    d.contracted q (x :: a) c =
      mul (insertion x d.S₁) (fun l => d.contracted q l c) a +
        ∑ i, d.stepCoefficient q x i *
          (koszulSign ℂ ((List.ofFn fun j => d.parity (q j)).take (i : ℕ)).sum (d.parity (q i)) *
            koszulSign ℂ (d.totalParity fun j => q (i.succAbove j)) (d.parity (q i))) *
          d.contracted (fun j => q (i.succAbove j)) a
            (d.secondPoint (q i) (d.partner x (q i)) :: c) := by
  have hP := fun j => d.nondegenerate (q j)
  have hmul := d.pairedValue_mul_linear (d.quadratic₁.isLinearFunctional x) a
    (g := fun β l => d.dependence q l β) fun l _ => d.isRepresentable_dependence q l
  have hins := fun i : Fin (k + 1) => pairedValue_insert hP i (d.partner x (q i))
    (d.isRepresentable_dependence (fun j => q (i.succAbove j)) a)
  have hsum := pairedValue_sum hP (d.stepCoefficient q x) fun i => (hins i).1
  rw [contracted, funext (d.dependence_cons q x a), (pairedValue_add hP hmul.1 hsum.1).2,
    hmul.2, hsum.2]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
  rw [(hins i).2 _ (d.secondMap (fun j => q (i.succAbove j))
    (d.secondPoint (q i) (d.partner x (q i)) :: c)) (koszulSign ℂ
      ((List.ofFn fun j => d.parity (q j)).take (i : ℕ)).sum (d.parity (q i)) *
        koszulSign ℂ (d.totalParity fun j => q (i.succAbove j)) (d.parity (q i))) fun J => ?_]
  · rw [contracted]; ring
  · have hf := exp_mem d.quadratic₂.1
    rw [secondMap_apply, secondMap_apply, formalFunctionals_ofFn_cons hf _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [formalFunctionals_perm_cons hf]
    simp only [secondPoint, d.degree_second]
    rw [koszulSign_comm _ (d.parity (q i)), koszulSign_comm _ (d.parity (q i))]
    have h1 := d.parity_take_second q (i.insertNth (d.partner x (q i)) J) (i : ℕ) (d.parity (q i))
    have h2 := d.parity_ofFn_second (fun j => q (i.succAbove j)) J (d.parity (q i))
    simp only [secondPoint] at h1 h2
    rw [koszulSign_comm _ (d.parity (q i)), koszulSign_comm _ (d.parity (q i)), h1, h2, mul_assoc,
      ← mul_assoc (koszulSign ℂ (d.parity (q i)) (d.totalParity _)) (koszulSign ℂ _ _),
      koszulSign_mul_self, one_mul]

end BVBFV.SeamData
