/-
The lift read on the dual basis.
-/
import Canon.Lemmas.BorderedKnot.Duality.Recursion

/-!
# The lift as an identity of matrices over the dual basis

When cutting the words of a dual basis element is the same as splitting that element, families
restricted to the dual basis compose as matrices do.  So the condition on the dual basis under
which a lift has no defect is an identity between such matrices, with the lift replaced by the
values `g` it extends.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.kappa_compose`: restriction of a composite.
* `BorderedKnot.Duality.defect_lift_eq_zero_of_matrix`: the criterion.
-/

namespace BorderedKnot.Duality

open Coefficients SliceAlgebra Finsupp

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {G Ξ : Type*} (R : Retraction m₁ k₁ S₁ Ξ)

/-- A family restricted to the dual basis. -/
noncomputable def kappa (φ : Family G m₂ k₂ S₂ m₁ k₁ S₁) (x : G) (ξ : Ξ) (y : G) :
    SliceAlgebra m₂ k₂ S₂ :=
  evalAt φ x y (R.incl ξ)

/-- Cutting the words of a dual basis element is splitting that element. -/
structure Splits (cut : Ξ → Ξ × Ξ →₀ ZMod 2) : Prop where
  ends : ∀ ξ, ∀ p ∈ (cut ξ).support,
    R.start p.1 = R.start ξ ∧ R.stop p.1 = R.start p.2 ∧ R.stop p.2 = R.stop ξ
  spread_cut : ∀ ξ, spread (splitSum fun u v => single (u, v) 1) (R.incl ξ) =
    spread (fun p => spread (fun u => mapDomain (fun v => (u, v)) (R.incl p.2)) (R.incl p.1))
      (cut ξ)

/-- The product of two matrices over the dual basis. -/
noncomputable def matMul [Fintype G] (cut : Ξ → Ξ × Ξ →₀ ZMod 2)
    (a b : G → Ξ → G → SliceAlgebra m₂ k₂ S₂) (x : G) (ξ : Ξ) (y : G) :
    SliceAlgebra m₂ k₂ S₂ :=
  Finsupp.linearCombination (ZMod 2) (fun p => ∑ z, a x p.1 z * b z p.2 y) (cut ξ)

variable {R}

/-- A linear combination after a change of basis elements. -/
theorem linearCombination_cuts {X V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (f : X → V)
    {α : Type*} (h : List α → List α → X) (w : List α) :
    Finsupp.linearCombination (ZMod 2) f (splitSum (fun u v => single (h u v) 1) w) =
      splitSum (fun u v => f (h u v)) w := by
  refine (map_splitSum (Finsupp.linearCombination (ZMod 2) f).toAddMonoidHom _ _).trans ?_
  exact splitSum_congr w fun u v => by simp

/-- The composite on the pairs of lists of two combinations. -/
theorem eval_pairs [Fintype G] (φ ψ : Family G m₂ k₂ S₂ m₁ k₁ S₁) (x y : G)
    (P Q : List (PureElement m₁ k₁ S₁) →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2)
        (fun p : List (PureElement m₁ k₁ S₁) × List (PureElement m₁ k₁ S₁) =>
          ∑ z, φ x p.1 z * ψ z p.2 y) (spread (fun u => mapDomain (fun v => (u, v)) Q) P) =
      ∑ z, evalAt φ x z P * evalAt ψ z y Q := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P P' h h' => simp only [map_add, h, h', add_mul, Finset.sum_add_distrib]
  | single u r =>
    induction Q using Finsupp.induction_linear with
    | zero => simp [spread, Finsupp.linearCombination_single]
    | add Q Q' h h' =>
      simp only [spread, Finsupp.linearCombination_single, mapDomain_add, smul_add, map_add,
        mul_add, Finset.sum_add_distrib] at h h' ⊢
      rw [h, h']
    | single v s =>
      simp only [spread, evalAt, Finsupp.linearCombination_single, mapDomain_single, map_smul,
        Finset.smul_sum, SliceAlgebra.mul_def, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun z _ => smul_comm r s _

/-- The restriction of a composite is the product of the restrictions. -/
theorem kappa_compose [Fintype G] {cut : Ξ → Ξ × Ξ →₀ ZMod 2} (hR : Splits R cut)
    (φ ψ : Family G m₂ k₂ S₂ m₁ k₁ S₁) :
    kappa R (compose φ ψ) = matMul cut (kappa R φ) (kappa R ψ) := by
  funext x ξ y
  let E : List (PureElement m₁ k₁ S₁) × List (PureElement m₁ k₁ S₁) → SliceAlgebra m₂ k₂ S₂ :=
    fun p => ∑ z, φ x p.1 z * ψ z p.2 y
  have h := congrArg (Finsupp.linearCombination (ZMod 2) E) (hR.spread_cut ξ)
  rw [linearCombination_spread, linearCombination_spread] at h
  calc kappa R (compose φ ψ) x ξ y
      = Finsupp.linearCombination (ZMod 2)
          (fun w => Finsupp.linearCombination (ZMod 2) E
            (splitSum (fun u v => single (u, v) 1) w)) (R.incl ξ) :=
        linearCombination_congr fun w _ => (linearCombination_cuts E (fun u v => (u, v)) w).symm
    _ = _ := h
    _ = matMul cut (kappa R φ) (kappa R ψ) x ξ y :=
        linearCombination_congr fun p _ => eval_pairs φ ψ x y (R.incl p.1) (R.incl p.2)

variable [Fintype G] {st : G → IdemState m₁ k₁} {T c : Family G m₂ k₂ S₂ m₁ k₁ S₁}
  {g : G → Ξ → G → SliceAlgebra m₂ k₂ S₂}

/-- The defect of a lift vanishes on words when the identity of matrices holds. -/
theorem defect_lift_eq_zero_of_matrix {cut : Ξ → Ξ × Ξ →₀ ZMod 2} (hR : Splits R cut)
    (hT : boundary T + compose T T = 0) (hc : boundary c + twist T c = 0)
    (hTst : ∀ x u y, T x u y ≠ 0 → DAOperations.Composable (st x) u (st y))
    (hg : ∀ x ξ y, g x ξ y ≠ 0 → R.start ξ = st x ∧ R.stop ξ = st y)
    (heq : ∀ x ξ y, R.start ξ = st x → R.stop ξ = st y →
      differential (g x ξ y) + Finsupp.linearCombination (ZMod 2) (fun η => g x η y) (R.dual ξ) +
        (kappa R c x ξ y + (matMul cut (kappa R T) g x ξ y + matMul cut g (kappa R T) x ξ y)) = 0)
    (x : G) (w : List (PureElement m₁ k₁ S₁)) (y : G) (hw : IsWord (st x) w (st y)) :
    (c + boundary (lift R st T c g) + twist T (lift R st T c g)) x w y = 0 := by
  refine defect_lift_eq_zero hT hc hTst (fun x ξ y hx hy => ?_) x w y hw
  set F := lift R st T c g with hF
  have hval : ∀ z ζ y', R.start ζ = st z → kappa R F z ζ y' = g z ζ y' :=
    fun z ζ y' hz => lift_kappa hg z ζ y' hz
  have h2 : evalAt (c + twist T F) x y (R.incl ξ) =
      kappa R c x ξ y + (matMul cut (kappa R T) g x ξ y + matMul cut g (kappa R T) x ξ y) := by
    rw [twist, evalAt_add, evalAt_add]
    change kappa R c x ξ y + (kappa R (compose T F) x ξ y + kappa R (compose F T) x ξ y) = _
    rw [kappa_compose hR, kappa_compose hR]
    refine congrArg _ (congr_arg₂ (· + ·) (linearCombination_congr fun p hp => ?_)
      (linearCombination_congr fun p hp => ?_))
    all_goals
      obtain ⟨h1, h2, h3⟩ := hR.ends ξ p hp
      refine Finset.sum_congr rfl fun z _ => ?_
    · by_cases hz : kappa R T x p.1 z = 0
      · rw [hz, zero_mul, zero_mul]
      · obtain ⟨u, hu, hu'⟩ : ∃ u ∈ (R.incl p.1).support, T x u z ≠ 0 := by
          by_contra h'
          push Not at h'
          exact hz ((linearCombination_congr (f' := fun _ => 0) h').trans
            (by simp [Finsupp.linearCombination_apply]))
        have hend : R.stop p.1 = st z :=
          composable_unique ((h1.trans hx) ▸ (R.isWord_incl p.1 u hu).1) (hTst x u z hu')
        rw [hval z p.2 y (h2.symm.trans hend)]
    · rw [hval x p.1 z (h1.trans hx)]
  rw [h2]
  exact heq x ξ y hx hy

end BorderedKnot.Duality
