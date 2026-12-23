/-
Equivalences from matrices over the dual basis.
-/
import Canon.Lemmas.BorderedKnot.Duality.Cone
import Canon.Lemmas.BorderedKnot.Duality.Root

/-!
# Lifting an equivalence from the dual basis

The operations of two bimodules, restricted to the dual basis, are matrices over it.  A matrix
`g` between them that is a cycle lifts to a map of bimodules, and a matrix `h` whose boundary on
the cone of `g` is the identity lifts to a null homotopy of the cone of that map.  With degrees
the result is an equivalence of graded bimodules.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.exists_cone_of_matrix`: the map.
* `BorderedKnot.Duality.isEquivalentAlong_of_matrix`: the equivalence.
-/

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {Ξ : Type*}

/-- The zero family is closed. -/
theorem boundary_zero_add_twist_zero {G : Type*} [Fintype G]
    (T : Family G m₂ k₂ S₂ m₁ k₁ S₁) :
    boundary (0 : Family G m₂ k₂ S₂ m₁ k₁ S₁) + twist T 0 = 0 := by
  funext x as y
  simp [boundary, twist, compose, evalAt, Finsupp.linearCombination_apply]

/-- The structure equation as an equation of families. -/
theorem structure_eq_family {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (hX : X.IsDABimodule) :
    boundary X.op + compose X.op X.op = 0 := by
  funext x as y
  exact (relation_eq X x y as).symm.trans (hX.structure_eq x as y)

variable {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
  {R : Retraction m₁ k₁ S₁ Ξ} {cut : Ξ → Ξ × Ξ →₀ ZMod 2} {wt : Ξ → ℕ → ℕ} {deg : Ξ → ℤ}
  {gr : (coneOf P Q 0).Gen → ℕ ⊕ ℕ → ℚ}
  {g : (coneOf P Q 0).Gen → Ξ → (coneOf P Q 0).Gen → SliceAlgebra m₂ k₂ S₂}

/-- A cycle between the restrictions lifts to a map whose cone is a graded bimodule and
restricts to the cycle. -/
theorem exists_cone_of_matrix (hR : Splits R cut) (hgraded : R.IsGraded wt deg)
    (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, (coneOf P Q 0).alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    (hside : ∀ x ξ y, g x ξ y ≠ 0 → x.isLeft ∧ y.isRight)
    (hends : ∀ x ξ y, g x ξ y ≠ 0 →
      R.start ξ = (coneOf P Q 0).right x ∧ R.stop ξ = (coneOf P Q 0).right y)
    (hgdeg : ∀ x ξ y b, coeff (g x ξ y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (wt ξ) (deg ξ) y b)
    (heq : ∀ x ξ y, R.start ξ = (coneOf P Q 0).right x → R.stop ξ = (coneOf P Q 0).right y →
      differential (g x ξ y) + Finsupp.linearCombination (ZMod 2) (fun η => g x η y) (R.dual ξ) +
        (matMul cut (kappa R (coneOf P Q 0).op) g x ξ y +
          matMul cut g (kappa R (coneOf P Q 0).op) x ξ y) = 0) :
    ∃ F, (coneOf P Q F).IsDABimodule ∧ (coneOf P Q F).IsGradedBy W ∧
      (∀ x as y b, coeff ((coneOf P Q F).op x as y) b ≠ 0 →
        HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b) ∧
      ∀ x ξ y, R.start ξ = (coneOf P Q 0).right x →
        kappa R (coneOf P Q F).op x ξ y = kappa R (coneOf P Q 0).op x ξ y + g x ξ y := by
  obtain ⟨hin, -, -, -, hout⟩ := units_coneOf_zero hP hQ
  have hT := relation_coneOf_zero hP hQ
  let φ : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁ :=
    lift R (coneOf P Q 0).right (coneOf P Q 0).op 0 g
  have hT0 : ∀ x as y, (coneOf P Q 0).op x as y ≠ 0 → x.isLeft = y.isLeft := by
    rintro (x | x) as (y | y) h
    exacts [rfl, absurd rfl h, absurd rfl h, rfl]
  have hφside : ∀ x as y, φ x as y ≠ 0 → x.isLeft ∧ y.isRight := by
    intro x as y h
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero h
    refine (lift_induction (fun x _ y _ => x.isLeft ∧ y.isRight) ?_ ?_ ?_ ?_ x as y b hb).2
    · exact fun x w y ξ b _ _ hb => hside x ξ y (ne_zero_of_coeff hb)
    · exact fun x w w' y b _ _ hb => absurd rfl (ne_zero_of_coeff hb)
    · exact fun x w y u v z p q b _ _ hp hzy _ =>
        ⟨(hT0 x u z (ne_zero_of_coeff hp)).trans hzy.1, hzy.2⟩
    · intro x w y u v z p q b _ _ hxz hq _
      refine ⟨hxz.1, ?_⟩
      have := hT0 z v y (ne_zero_of_coeff hq)
      rcases z with z | z <;> rcases y with y | y <;> simp_all
  have hword : ∀ x as y, φ x as y ≠ 0 →
      IsWord ((coneOf P Q 0).right x) as ((coneOf P Q 0).right y) :=
    fun x as y h => by_contra fun e => h (lift_eq_zero e)
  have hφdeg : ∀ x as y b, coeff (φ x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b :=
    hasDegree_lift hgraded hdeg (fun x as y b hb => absurd rfl (ne_zero_of_coeff hb)) hgdeg
  have hκ0 : ∀ x ξ y, kappa R (0 : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁) x ξ y = 0 :=
      fun x ξ y => by
    simp [kappa, evalAt, Finsupp.linearCombination_apply]
  have hdef : ∀ x as y, IsWord ((coneOf P Q 0).right x) as ((coneOf P Q 0).right y) →
      (boundary φ + twist (coneOf P Q 0).op φ) x as y = 0 := fun x as y hw => by
    have := defect_lift_eq_zero_of_matrix
      (c := (0 : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁)) hR hT
      (boundary_zero_add_twist_zero (coneOf P Q 0).op) hin hends
      (fun x ξ y hx hy => by rw [hκ0, zero_add]; exact heq x ξ y hx hy) x as y hw
    rwa [zero_add] at this
  obtain ⟨h1, h2, h3⟩ := laws_coneOf hP hQ hW harc hA hdeg hφside hword hφdeg hdef
  refine ⟨crossPart φ, h1, h2, h3, fun x ξ y hx => ?_⟩
  rw [coneOf_op_eq hφside]
  exact (evalAt_add _ _ x y _).trans (congrArg _ (lift_kappa hends x ξ y hx))

/-- Matrices `g` and `h` with the two equations give an equivalence. -/
theorem isEquivalentAlong_of_matrix (hR : Splits R cut) (hgraded : R.IsGraded wt deg)
    (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, (coneOf P Q 0).alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    (hside : ∀ x ξ y, g x ξ y ≠ 0 → x.isLeft ∧ y.isRight)
    (hends : ∀ x ξ y, g x ξ y ≠ 0 →
      R.start ξ = (coneOf P Q 0).right x ∧ R.stop ξ = (coneOf P Q 0).right y)
    (hgdeg : ∀ x ξ y b, coeff (g x ξ y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (wt ξ) (deg ξ) y b)
    (heq : ∀ x ξ y, R.start ξ = (coneOf P Q 0).right x → R.stop ξ = (coneOf P Q 0).right y →
      differential (g x ξ y) + Finsupp.linearCombination (ZMod 2) (fun η => g x η y) (R.dual ξ) +
        (matMul cut (kappa R (coneOf P Q 0).op) g x ξ y +
          matMul cut g (kappa R (coneOf P Q 0).op) x ξ y) = 0)
    {h : (coneOf P Q 0).Gen → Ξ → (coneOf P Q 0).Gen → SliceAlgebra m₂ k₂ S₂}
    (hhends : ∀ x ξ y, h x ξ y ≠ 0 →
      R.start ξ = (coneOf P Q 0).right x ∧ R.stop ξ = (coneOf P Q 0).right y)
    (hhdeg : ∀ x ξ y b, coeff (h x ξ y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 x (wt ξ) (deg ξ) y b)
    (hheq : ∀ x ξ y, R.start ξ = (coneOf P Q 0).right x → R.stop ξ = (coneOf P Q 0).right y →
      differential (h x ξ y) + Finsupp.linearCombination (ZMod 2) (fun η => h x η y) (R.dual ξ) +
        (kappa R (unitFamily (coneOf P Q 0)) x ξ y +
          (matMul cut (kappa R (coneOf P Q 0).op + g) h x ξ y +
            matMul cut h (kappa R (coneOf P Q 0).op + g) x ξ y)) = 0) :
    IsEquivalentAlong W P Q := by
  obtain ⟨F, hC, -, hCdeg, hκ⟩ :=
    exists_cone_of_matrix hR hgraded hP hQ hW harc hA hdeg hside hends hgdeg heq
  let C := coneOf P Q F
  let H : Family C.Gen m₂ k₂ S₂ m₁ k₁ S₁ := lift R C.right C.op (unitFamily C) h
  have hCdeg' : ∀ x as y b, coeff (C.op x as y) b ≠ 0 →
      HasDegree C W gr (-1) x (inputWeight as) (wordDegree as) y b := fun x as y b hb =>
    ⟨(hCdeg x as y b hb).left, (hCdeg x as y b hb).right, (hCdeg x as y b hb).maslov,
      (hCdeg x as y b hb).balance⟩
  have hhdeg' : ∀ x ξ y b, coeff (h x ξ y) b ≠ 0 →
      HasDegree C W gr 1 x (wt ξ) (deg ξ) y b := fun x ξ y b hb =>
    ⟨(hhdeg x ξ y b hb).left, (hhdeg x ξ y b hb).right, (hhdeg x ξ y b hb).maslov,
      (hhdeg x ξ y b hb).balance⟩
  have hroot : ∀ x ξ y, R.start ξ = C.right x → R.stop ξ = C.right y →
      differential (h x ξ y) + Finsupp.linearCombination (ZMod 2) (fun η => h x η y) (R.dual ξ) +
        (kappa R (unitFamily C) x ξ y +
          (matMul cut (kappa R C.op) h x ξ y + matMul cut h (kappa R C.op) x ξ y)) = 0 := by
    intro x ξ y hx hy
    refine Eq.trans ?_ (hheq x ξ y hx hy)
    refine congrArg _ (congrArg _ (congr_arg₂ (· + ·)
      (linearCombination_congr fun p hp => Finset.sum_congr rfl fun z _ => ?_)
      (linearCombination_congr fun p hp => Finset.sum_congr rfl fun z _ => ?_)))
    · obtain ⟨h1, -, -⟩ := hR.ends ξ p hp
      exact congrArg (· * _) (hκ x p.1 z (h1.trans hx))
    · obtain ⟨-, h2, -⟩ := hR.ends ξ p hp
      by_cases h0 : h x p.1 z = 0
      · rw [h0, zero_mul, zero_mul]
      · exact congrArg (_ * ·) (hκ z p.2 y (h2.symm.trans (hhends x p.1 z h0).2))
  have hclosed : boundary (unitFamily C) + twist C.op (unitFamily C) = 0 := by
    rw [boundary_unitFamily, twist_unitFamily hC, add_zero]
  exact ⟨F, H, laws_threeCopies hC hW harc hA hCdeg'
    (fun x as y e => by_contra fun e' => e (lift_eq_zero e'))
    (hasDegree_lift hgraded hCdeg'
      (fun x as y b hb => by rw [sub_self]; exact hasDegree_unitFamily (X := C) gr hb) hhdeg')
    (fun x as y hw => defect_lift_eq_zero_of_matrix hR (structure_eq_family hC) hclosed
      hC.incoming hhends hroot x as y hw)⟩

end BorderedKnot.Duality
