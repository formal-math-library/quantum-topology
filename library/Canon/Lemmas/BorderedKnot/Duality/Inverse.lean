/-
Equivalences from morphisms with an inverse.
-/
import Canon.Lemmas.BorderedKnot.Duality.Cone

/-!
# Isomorphisms of bimodules

A morphism of bimodules with a two-sided inverse gives an equivalence: the inverse is a null
homotopy of its cone, and it commutes with the operations by itself.  In particular a bijection
of generators with a perturbation `h` of square zero gives an equivalence when `1 + h` carries
the operations of one bimodule to those of the other.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.Duality.crossFamily`, `BorderedKnot.Duality.backFamily`: families on a cone from
  families between its parts.

## Main results

* `BorderedKnot.Duality.isEquivalentAlong_of_inverse`: a morphism with an inverse.
* `BorderedKnot.Duality.isEquivalentAlong_of_perturbation`: a bijection corrected by `1 + h`.
* `BorderedKnot.Duality.isEquivalentAlong_of_relabelled`: a renaming.
-/

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations Coefficients

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
  {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- A family from the first part of a cone to the second. -/
noncomputable def crossFamily
    (φ : P.Gen → List (PureElement m₁ k₁ S₁) → Q.Gen → SliceAlgebra m₂ k₂ S₂) :
    Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁ :=
  fun x as y => match x, y with
    | .inl x, .inr y => φ x as y
    | _, _ => 0

/-- A family from the second part of a cone to the first. -/
noncomputable def backFamily
    (ψ : Q.Gen → List (PureElement m₁ k₁ S₁) → P.Gen → SliceAlgebra m₂ k₂ S₂) :
    Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁ :=
  fun x as y => match x, y with
    | .inr x, .inl y => ψ x as y
    | _, _ => 0

/-- A cross family has no other entries. -/
theorem crossFamily_support
    {φ : P.Gen → List (PureElement m₁ k₁ S₁) → Q.Gen → SliceAlgebra m₂ k₂ S₂}
    (x : (coneOf P Q 0).Gen) (as : List (PureElement m₁ k₁ S₁)) (y : (coneOf P Q 0).Gen)
    (h : crossFamily φ x as y ≠ 0) : x.isLeft ∧ y.isRight := by
  rcases x with x | x <;> rcases y with y | y <;> simp [crossFamily] at h ⊢

/-- The boundary of a family with no values between two generators has none. -/
theorem boundary_eq_zero {G : Type*} {φ : Family G m₂ k₂ S₂ m₁ k₁ S₁} {x y : G}
    (h : ∀ as, φ x as y = 0) (as : List (PureElement m₁ k₁ S₁)) : boundary φ x as y = 0 := by
  simp [boundary, evalAt, h, Finsupp.linearCombination_apply]

/-- A composite vanishes when every path through a middle generator does. -/
theorem compose_eq_zero {G : Type*} [Fintype G] {φ ψ : Family G m₂ k₂ S₂ m₁ k₁ S₁} {x y : G}
    (h : ∀ z u v, φ x u z * ψ z v y = 0) (as : List (PureElement m₁ k₁ S₁)) :
    compose φ ψ x as y = 0 :=
  (splitSum_congr as fun u v => Finset.sum_eq_zero fun z _ => h z u v).trans (splitSum_zero as)

/-- The commutator with the operations is a derivation of composition. -/
theorem twist_compose {G : Type*} [Fintype G] (T φ ψ : Family G m₂ k₂ S₂ m₁ k₁ S₁) :
    twist T (compose φ ψ) = compose (twist T φ) ψ + compose φ (twist T ψ) := by
  simp only [twist, add_compose, compose_add, compose_assoc]
  generalize compose T (compose φ ψ) = a, compose φ (compose T ψ) = b,
    compose φ (compose ψ T) = c
  rw [show a + b + (b + c) = a + c + (b + b) by abel, family_add_self, add_zero]

/-- The boundary and commutator of a family vanish between two generators that it does not join
through the operations. -/
theorem defect_eq_zero_of_block {G : Type*} [Fintype G] {T φ : Family G m₂ k₂ S₂ m₁ k₁ S₁}
    {x y : G} (h : ∀ as, φ x as y = 0) (h₁ : ∀ z u v, T x u z * φ z v y = 0)
    (h₂ : ∀ z u v, φ x u z * T z v y = 0) (as : List (PureElement m₁ k₁ S₁)) :
    (boundary φ + twist T φ) x as y = 0 := by
  simp only [twist, Pi.add_apply, boundary_eq_zero h, compose_eq_zero h₁, compose_eq_zero h₂,
    add_zero]

section Inverse

variable {gr : (coneOf P Q 0).Gen → ℕ ⊕ ℕ → ℚ}

/-- A morphism with a two-sided inverse of the degrees of a cone and of a null homotopy gives an
equivalence. -/
theorem isEquivalentAlong_of_inverse (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, (coneOf P Q 0).alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    {φ : P.Gen → List (PureElement m₁ k₁ S₁) → Q.Gen → SliceAlgebra m₂ k₂ S₂}
    {ψ : Q.Gen → List (PureElement m₁ k₁ S₁) → P.Gen → SliceAlgebra m₂ k₂ S₂}
    (hφw : ∀ x as y, φ x as y ≠ 0 → IsWord (P.right x) as (Q.right y))
    (hψw : ∀ x as y, ψ x as y ≠ 0 → IsWord (Q.right x) as (P.right y))
    (hφdeg : ∀ x as y b, coeff (φ x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) (.inl x) (inputWeight as) (wordDegree as) (.inr y) b)
    (hψdeg : ∀ x as y b, coeff (ψ x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 (.inr x) (inputWeight as) (wordDegree as) (.inl y) b)
    (hmap : ∀ x as y, IsWord (P.right x) as (Q.right y) →
      (boundary (crossFamily φ) + twist (coneOf P Q 0).op (crossFamily φ))
        (.inl x) as (.inr y) = 0)
    (hinv : compose (crossFamily φ) (backFamily ψ) + compose (backFamily ψ) (crossFamily φ) =
      unitFamily (coneOf P Q 0)) :
    IsEquivalentAlong W P Q := by
  have hdef : ∀ x as y, IsWord ((coneOf P Q 0).right x) as ((coneOf P Q 0).right y) →
      (boundary (crossFamily φ) + twist (coneOf P Q 0).op (crossFamily φ)) x as y = 0 := by
    intro x as y hw
    rcases x with x | x <;> rcases y with y | y
    · refine defect_eq_zero_of_block (fun _ => rfl) ?_ ?_ as <;> rintro (z | z) u v <;>
        simp [crossFamily, coneOf]
    · exact hmap x as y hw
    · refine defect_eq_zero_of_block (fun _ => rfl) ?_ ?_ as <;> rintro (z | z) u v <;>
        simp [crossFamily, coneOf]
    · refine defect_eq_zero_of_block (fun _ => rfl) ?_ ?_ as <;> rintro (z | z) u v <;>
        simp [crossFamily, coneOf]
  have hword : ∀ x as y, crossFamily φ x as y ≠ 0 →
      IsWord ((coneOf P Q 0).right x) as ((coneOf P Q 0).right y) := by
    rintro (x | x) as (y | y) h
    exacts [absurd rfl h, hφw x as y h, absurd rfl h, absurd rfl h]
  have hφdeg' : ∀ x as y b, coeff (crossFamily φ x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b := by
    rintro (x | x) as (y | y) b h
    exacts [absurd rfl (ne_zero_of_coeff h), hφdeg x as y b h, absurd rfl (ne_zero_of_coeff h),
      absurd rfl (ne_zero_of_coeff h)]
  obtain ⟨hC, -, hCdeg⟩ := laws_coneOf hP hQ hW harc hA hdeg (φ := crossFamily φ)
    crossFamily_support hword hφdeg' hdef
  obtain ⟨hin, hself, hother, hamong, hout⟩ := units_coneOf_zero hP hQ
  have hDφ : boundary (crossFamily φ) + twist (coneOf P Q 0).op (crossFamily φ) = 0 := by
    funext x as y
    have := defect_eq_zero_of_words (X := coneOf P Q 0) (F := crossFamily φ) (c := 0) hin hself
      hother hamong hword
      (fun x as y b hb => ⟨(hφdeg' x as y b hb).left, (hφdeg' x as y b hb).right⟩)
      (fun x as y h => absurd rfl h) (fun x as y h => by rw [zero_add]; exact hdef x as y h)
      x as y
    simpa [twist] using this
  set T := (coneOf P Q 0).op
  set G := crossFamily φ
  set H := backFamily ψ
  set X := boundary H + twist T H with hXdef
  have hunit : boundary (unitFamily (coneOf P Q 0)) + twist T (unitFamily (coneOf P Q 0)) = 0 := by
    rw [boundary_unitFamily, twist, compose_unitFamily fun x as y b hb => (hout x as y b hb).2,
      unitFamily_compose fun x as y b hb => (hout x as y b hb).1, family_add_self, add_zero]
  have hGX : compose G X + compose X G = 0 := by
    have hD : ∀ a b : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁,
        boundary (compose a b) + twist T (compose a b) =
          compose (boundary a + twist T a) b + compose a (boundary b + twist T b) := fun a b => by
      rw [boundary_compose, twist_compose, add_compose, compose_add]
      abel
    have e1 := hD G H
    have e2 := hD H G
    rw [hDφ] at e1 e2
    have hz : ∀ a : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁,
        compose 0 a = 0 ∧ compose a 0 = 0 := fun a =>
      ⟨by funext x as y; simp [compose], by funext x as y; simp [compose]⟩
    rw [(hz H).1, zero_add, ← hXdef] at e1
    rw [(hz H).2, add_zero, ← hXdef] at e2
    rw [← e1, ← e2, ← hunit, ← hinv, boundary_add]
    simp only [twist, add_compose, compose_add]
    abel
  have hXleft : ∀ x as y, X (.inl x) as y = 0 := fun x as y => by
    refine defect_eq_zero_of_block (fun _ => rfl) ?_ ?_ as <;> rintro (z | z) u v <;>
      simp [H, T, backFamily, coneOf]
  have hXright : ∀ x as y, X x as (.inr y) = 0 := fun x as y => by
    refine defect_eq_zero_of_block (fun as => ?_) ?_ ?_ as
    · rcases x with x | x <;> rfl
    all_goals rintro (z | z) u v <;> rcases x with x | x <;> simp [H, T, backFamily, coneOf]
  have hX : X = 0 := by
    have hHX : compose H X = 0 := by
      funext x as y
      refine compose_eq_zero (fun z u v => ?_) as
      rcases z with z | z
      · rw [hXleft, mul_zero]
      · rcases x with x | x <;> simp [H, backFamily]
    have hXH : compose X H = 0 := by
      funext x as y
      refine compose_eq_zero (fun z u v => ?_) as
      rcases z with z | z
      · simp [H, backFamily]
      · rw [hXright, zero_mul]
    have hHH : compose H H = 0 := by
      funext x as y
      refine compose_eq_zero (fun z u v => ?_) as
      rcases x with x | x <;> rcases z with z | z <;> simp [H, backFamily]
    have hHGH : H = compose H (compose G H) := by
      have h1 : compose (unitFamily (coneOf P Q 0)) H = H := by
        refine unitFamily_compose fun x as y b hb => ?_
        rcases x with x | x <;> rcases y with y | y
        exacts [absurd rfl (ne_zero_of_coeff hb), absurd rfl (ne_zero_of_coeff hb),
          (hψdeg x as y b hb).left, absurd rfl (ne_zero_of_coeff hb)]
      conv_lhs => rw [← h1, ← hinv, add_compose, compose_assoc, hHH]
      rw [compose_assoc]
      funext x as y
      simp [compose]
    have hD : X = compose X (compose G H) + compose H (compose G X) := by
      conv_lhs => rw [hXdef, hHGH]
      rw [boundary_compose, boundary_compose, twist_compose, twist_compose, hXdef]
      simp only [compose_add, add_compose]
      have hG : compose H (compose (boundary G) H) + compose H (compose (twist T G) H) = 0 := by
        rw [← compose_add, ← add_compose, hDφ]
        funext x as y
        simp [compose]
      generalize compose H (compose (boundary G) H) = a,
        compose H (compose (twist T G) H) = b at hG ⊢
      rw [show ∀ p q r s : Family (coneOf P Q 0).Gen m₂ k₂ S₂ m₁ k₁ S₁,
        p + (a + q) + (r + (b + s)) = p + r + (q + s) + (a + b) from fun p q r s => by abel,
        hG, add_zero]
    have hc : compose G X = compose X G := by
      rw [← add_zero (compose G X), ← family_add_self (compose X G), ← add_assoc, hGX, zero_add]
    rw [hD, ← compose_assoc X, ← hc, compose_assoc, hXH, hc, ← compose_assoc, hHX]
    funext x as y
    simp [compose]
  refine ⟨φ, backFamily ψ, laws_threeCopies (C := coneOf P Q φ) (gr := gr) hC hW harc hA
    (fun x as y b hb => ⟨(hCdeg x as y b hb).left, (hCdeg x as y b hb).right,
      (hCdeg x as y b hb).maslov, (hCdeg x as y b hb).balance⟩) ?_ ?_ ?_⟩
  · rintro (x | x) as (y | y) h
    exacts [absurd rfl h, absurd rfl h, hψw x as y h, absurd rfl h]
  · rintro (x | x) as (y | y) b h
    exacts [absurd rfl (ne_zero_of_coeff h), absurd rfl (ne_zero_of_coeff h),
      ⟨(hψdeg x as y b h).left, (hψdeg x as y b h).right, (hψdeg x as y b h).maslov,
        (hψdeg x as y b h).balance⟩, absurd rfl (ne_zero_of_coeff h)]
  · intro x as y _
    have hop : (coneOf P Q φ).op = T + G := coneOf_op_eq (φ := G) crossFamily_support
    have e : unitFamily (coneOf P Q 0) + boundary H + twist (T + G) H = 0 := by
      rw [← hinv]
      simp only [twist, add_compose, compose_add]
      rw [show compose G H + compose H G + boundary H +
          (compose T H + compose G H + (compose H T + compose H G)) =
          (boundary H + (compose T H + compose H T)) +
            ((compose G H + compose H G) + (compose G H + compose H G)) by abel,
        family_add_self, add_zero]
      exact hX
    rw [hop]
    exact congrFun (congrFun (congrFun e x) as) y

end Inverse

variable (e : P.Gen ≃ Q.Gen) {gr : P.Gen → ℕ ⊕ ℕ → ℚ}

/-- The operations of the second bimodule on the names of the first. -/
noncomputable def pulledBack : Family P.Gen m₂ k₂ S₂ m₁ k₁ S₁ :=
  fun x as y => Q.op (e x) as (e y)

variable {e}

/-- A bijection of generators corrected by `1 + h` gives an equivalence when `1 + h` carries the
operations of one bimodule to those of the other and `h` squares to zero. -/
theorem isEquivalentAlong_of_perturbation (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hl : ∀ x, Q.left (e x) = P.left x) (hr : ∀ x, Q.right (e x) = P.right x)
    (hM : ∀ x, Q.maslov (e x) = P.maslov x) (hAl : ∀ x, Q.alexander (e x) = P.alexander x)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, P.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hPdeg : ∀ x as y b, coeff (P.op x as y) b ≠ 0 →
      HasDegree P W gr (-1) x (inputWeight as) (wordDegree as) y b)
    (hQdeg : ∀ x as y b, coeff (Q.op (e x) as (e y)) b ≠ 0 →
      HasDegree P W gr (-1) x (inputWeight as) (wordDegree as) y b)
    {h : Family P.Gen m₂ k₂ S₂ m₁ k₁ S₁}
    (hword : ∀ x as y, h x as y ≠ 0 → IsWord (P.right x) as (P.right y))
    (hhdeg : ∀ x as y b, coeff (h x as y) b ≠ 0 →
      HasDegree P W gr 0 x (inputWeight as) (wordDegree as) y b)
    (hsq : compose h h = 0)
    (hrel : ∀ x as y, IsWord (P.right x) as (P.right y) →
      (P.op + pulledBack e + compose P.op h + compose h (pulledBack e) + boundary h) x as y =
        0) :
    IsEquivalentAlong W P Q := by
  set c := unitFamily P + h with hc
  have hcdeg : ∀ x as y b, coeff (c x as y) b ≠ 0 →
      HasDegree P W gr 0 x (inputWeight as) (wordDegree as) y b := fun x as y b hb => by
    rcases coeff_add_ne_zero hb with hb | hb
    exacts [hasDegree_unitFamily gr hb, hhdeg x as y b hb]
  have hcword : ∀ x as y, c x as y ≠ 0 → IsWord (P.right x) as (P.right y) := fun x as y hne => by
    by_cases h0 : unitFamily P x as y = 0
    · exact hword x as y fun e => hne ((congr_arg₂ (· + ·) h0 e).trans (add_zero _))
    · exact isWord_unitFamily h0
  have hcc : compose c c = unitFamily P := by
    rw [hc, add_compose, compose_add, compose_add, hsq,
      unitFamily_compose fun x as y b hb => (hasDegree_unitFamily gr (W := W) hb).left,
      unitFamily_compose fun x as y b hb => (hhdeg x as y b hb).left,
      compose_unitFamily fun x as y b hb => (hhdeg x as y b hb).right,
      add_zero, add_assoc, family_add_self, add_zero]
  refine isEquivalentAlong_of_inverse (gr := Sum.elim gr fun y => gr (e.symm y)) hP hQ hW ?_ ?_ ?_
    (φ := fun x as y => c x as (e.symm y)) (ψ := fun x as y => c (e.symm x) as y) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (x | x) p hp
    exacts [harc x p hp, harc (e.symm x) p hp]
  · rintro (x | x)
    · exact hA x
    · obtain ⟨x, rfl⟩ := e.surjective x
      simpa [coneOf, hAl] using hA x
  · rintro (x | x) as (y | y) b hb
    · exact ⟨(hPdeg x as y b hb).left, (hPdeg x as y b hb).right,
        by have := (hPdeg x as y b hb).maslov; simp only [coneOf, Sum.elim_inl]; omega,
        (hPdeg x as y b hb).balance⟩
    · exact absurd rfl (ne_zero_of_coeff hb)
    · exact absurd rfl (ne_zero_of_coeff hb)
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      obtain ⟨h1, h2, h3, h4⟩ := hQdeg x as y b hb
      exact ⟨h1.trans (hl x).symm, h2.trans (hl y).symm,
        by simp only [coneOf, Sum.elim_inr, hM]; exact h3, by simpa using h4⟩
  · intro x as y hne
    obtain ⟨y, rfl⟩ := e.surjective y
    simpa [hr] using hcword x as y (by simpa using hne)
  · intro x as y hne
    obtain ⟨x, rfl⟩ := e.surjective x
    simpa [hr] using hcword x as y (by simpa using hne)
  · intro x as y b hb
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨h1, h2, h3, h4⟩ := hcdeg x as y b (by simpa using hb)
    exact ⟨h1, h2.trans (hl y).symm,
      by simp only [coneOf, Sum.elim_inl, Sum.elim_inr, hM]; omega, by simpa using h4⟩
  · intro x as y b hb
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨h1, h2, h3, h4⟩ := hcdeg x as y b (by simpa using hb)
    exact ⟨h1.trans (hl x).symm, h2,
      by simp only [coneOf, Sum.elim_inl, Sum.elim_inr, hM]; omega, by simpa using h4⟩
  · intro x as y hw
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hr] at hw
    have hb : boundary (crossFamily fun x as y => c x as (e.symm y)) (.inl x) as (.inr (e y)) =
        boundary c x as y := by
      simp [boundary, evalAt, crossFamily]
    have ht : twist (coneOf P Q 0).op (crossFamily fun x as y => c x as (e.symm y))
        (.inl x) as (.inr (e y)) = (compose P.op c + compose c (pulledBack e)) x as y := by
      refine congr_arg₂ (· + ·)
        ((compose_coneOf _ _ _ _ as).trans (splitSum_congr as fun u v => ?_))
        ((compose_coneOf _ _ _ _ as).trans (splitSum_congr as fun u v => ?_))
      · simp [crossFamily, coneOf]
      · simp only [crossFamily, coneOf, zero_mul, Finset.sum_const_zero, zero_add]
        exact (Equiv.sum_comp e fun z => c x u (e.symm z) * Q.op z v (e y)).symm.trans
          (by simp [pulledBack])
    refine (congr_arg₂ (· + ·) hb ht).trans ?_
    rw [← hrel x as y hw]
    simp only [hc, boundary_add, boundary_unitFamily, add_compose, compose_add,
      compose_unitFamily fun x as y b hb => (hPdeg x as y b hb).right,
      unitFamily_compose (φ := pulledBack e) fun x as y b hb => (hQdeg x as y b hb).left,
      Pi.add_apply, Pi.zero_apply]
    abel
  · classical
    funext x as y
    refine (congr_arg₂ (· + ·) (compose_coneOf _ _ x y as) (compose_coneOf _ _ x y as)).trans ?_
    rcases x with x | x <;> rcases y with y | y
    · simp only [crossFamily, backFamily, mul_zero, Finset.sum_const_zero, zero_add,
        add_zero, splitSum_zero]
      refine (splitSum_congr as fun u v => (Equiv.sum_comp e.symm fun z => c x u z * c z v y)).trans
        ((congrFun (congrFun (congrFun hcc x) as) y).trans ?_)
      exact if_congr (and_congr_right fun _ => Sum.inl_injective.eq_iff.symm) rfl rfl
    · simp [crossFamily, backFamily, unitFamily]
    · simp [crossFamily, backFamily, unitFamily]
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp only [crossFamily, backFamily, mul_zero, Finset.sum_const_zero, zero_add,
        add_zero, splitSum_zero, Equiv.symm_apply_apply]
      exact (congrFun (congrFun (congrFun hcc x) as) y).trans
        (if_congr (and_congr_right fun _ =>
            (Sum.inr_injective.eq_iff.trans e.injective.eq_iff).symm)
          (congrArg (fun z => basisElem (PureElement.idem z)) (hl x).symm) rfl)

/-- Bimodules that differ in the names of their generators are equivalent. -/
theorem isEquivalentAlong_of_relabelled (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hPW : P.IsGradedBy W) (h : P.IsRelabelledTo Q) : IsEquivalentAlong W P Q := by
  obtain ⟨e, he⟩ := h
  obtain ⟨gr, harc, hA, hdeg⟩ := exists_hasDegree hP hPW
  have hzero : ∀ a : Family P.Gen m₂ k₂ S₂ m₁ k₁ S₁, compose 0 a = 0 ∧ compose a 0 = 0 := fun a =>
    ⟨by funext x as y; simp [compose], by funext x as y; simp [compose]⟩
  refine isEquivalentAlong_of_perturbation (e := e) (h := 0) hP hQ he.left he.right he.maslov
    he.alexander hPW.1 harc hA hdeg (fun x as y b hb => hdeg x as y b (he.op x as y ▸ hb))
    (fun x as y hne => absurd rfl hne)
    (fun x as y b hb => absurd rfl (ne_zero_of_coeff hb)) (hzero 0).1 fun x as y _ => ?_
  rw [(hzero _).1, (hzero _).2, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, boundary_eq_zero fun _ => rfl]
  simp [pulledBack, he.op, ZModModule.add_self]

end BorderedKnot.Duality
