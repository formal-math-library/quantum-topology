/-
The gradings of the terms of a lift.
-/
import Canon.Lemmas.BorderedKnot.Duality.Terms
import Canon.Lemmas.BorderedKnot.GradingLaws

/-!
# The gradings of lifts

A term of a family between the generators of a carrier has a degree when it joins their outgoing
states, shifts the Maslov grading by a fixed amount beyond the degree of the inputs and is
balanced on every arc.  Degrees add along products.  When the retraction keeps the weights at
every point and the homotopy raises the degree of words by one, a lift through a matrix of a
degree has that degree.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.hasDegree_lift`: the degree of a lift.
* `BorderedKnot.Duality.laws_of_hasDegree`: degree minus one gives the grading laws and the
  grading by the one-manifold.
-/

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {Ξ : Type*}

/-- The degree of a list: its Maslov gradings and its length. -/
def wordDegree (as : List (PureElement m₁ k₁ S₁)) : ℤ :=
  (as.map PureElement.maslov).sum + as.length

/-- The signed half weights at the two ends of the arc through a point. -/
def arcWeight (S₂ S₁ : Finset ℕ) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (f : ℕ ⊕ ℕ → ℕ) (p : ℕ ⊕ ℕ) : ℚ :=
  Sum.elim (fun t => if t ∈ S₂ then -1 else 1) (fun t => if t ∈ S₁ then -1 else 1) p *
      ((f p : ℚ) / 2) +
    Sum.elim (fun t => if t ∈ S₂ then -1 else 1) (fun t => if t ∈ S₁ then -1 else 1) (W p) *
      ((f (W p) : ℚ) / 2)

/-- A term `b` between `x` and `y` of degree `e` at inputs of weights `wt` and degree `d`. -/
structure HasDegree (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ)
    (gr : X.Gen → ℕ ⊕ ℕ → ℚ) (e : ℤ) (x : X.Gen) (wt : ℕ → ℕ) (d : ℤ) (y : X.Gen)
    (b : PureElement m₂ k₂ S₂) : Prop where
  left : b.left = X.left x
  right : b.right = X.left y
  maslov : b.maslov + X.maslov y = X.maslov x + d + e
  balance : ∀ p ∈ boundaryPoints m₂ m₁, gr x p + arcWeight S₂ S₁ W (Sum.elim 0 wt) p =
    gr y p + arcWeight S₂ S₁ W (Sum.elim b.totalWeight 0) p

/-- A retraction keeps the weights at every point, and the homotopy raises degrees by one. -/
structure Retraction.IsGraded (R : Retraction m₁ k₁ S₁ Ξ) (wt : Ξ → ℕ → ℕ) (deg : Ξ → ℤ) :
    Prop where
  proj : ∀ e e' w, IsWord e w e' → ∀ ξ ∈ (R.proj e e' w).support,
    inputWeight w = wt ξ ∧ wordDegree w = deg ξ
  homotopy : ∀ e e' w, IsWord e w e' → ∀ w' ∈ (R.homotopy e e' w).support,
    inputWeight w' = inputWeight w ∧ wordDegree w' = wordDegree w + 1

/-- Weights of the inputs of two parts add. -/
theorem inputWeight_append (u v : List (PureElement m₁ k₁ S₁)) :
    inputWeight (u ++ v) = inputWeight u + inputWeight v := by
  funext t
  simp [inputWeight]

/-- Degrees of two parts add. -/
theorem wordDegree_append (u v : List (PureElement m₁ k₁ S₁)) :
    wordDegree (u ++ v) = wordDegree u + wordDegree v := by
  simp only [wordDegree, List.map_append, List.sum_append, List.length_append]
  push_cast
  ring

variable {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {gr : X.Gen → ℕ ⊕ ℕ → ℚ}

/-- Degrees add along products. -/
theorem HasDegree.mul {e e' : ℤ} {x z y : X.Gen} {wt wt' : ℕ → ℕ} {d d' : ℤ}
    {p q b : PureElement m₂ k₂ S₂} (h : HasDegree X W gr e x wt d z p)
    (h' : HasDegree X W gr e' z wt' d' y q) (hb : PureElement.mul p q = some b) :
    HasDegree X W gr (e + e') x (wt + wt') (d + d') y b := by
  obtain ⟨-, -, hl, hr, -⟩ := PureElement.of_mul_eq_some hb
  refine ⟨hl.trans h.left, hr.trans h'.right, ?_, fun t ht => ?_⟩
  · have := h.maslov
    have := h'.maslov
    rw [PureElement.maslov_mul hb]
    linarith
  · have h1 := h.balance t ht
    have h2 := h'.balance t ht
    have hw := PureElement.totalWeight_mul hb
    simp only [arcWeight] at h1 h2 ⊢
    rcases t with t | t <;> rcases hWt : W _ with s | s <;>
      simp only [hWt, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.add_apply, Nat.cast_zero,
        Nat.cast_add, hw, zero_div, mul_zero, add_div, mul_add, zero_add, add_zero] at h1 h2 ⊢ <;>
      linarith

/-- The degree of a lift. -/
theorem hasDegree_lift {R : Retraction m₁ k₁ S₁ Ξ} {wt : Ξ → ℕ → ℕ} {deg : Ξ → ℤ}
    (hR : R.IsGraded wt deg) {T c : Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁}
    {g : X.Gen → Ξ → X.Gen → SliceAlgebra m₂ k₂ S₂} {e : ℤ}
    (hT : ∀ x as y b, coeff (T x as y) b ≠ 0 →
      HasDegree X W gr (-1) x (inputWeight as) (wordDegree as) y b)
    (hc : ∀ x as y b, coeff (c x as y) b ≠ 0 →
      HasDegree X W gr (e - 1) x (inputWeight as) (wordDegree as) y b)
    (hg : ∀ x ξ y b, coeff (g x ξ y) b ≠ 0 → HasDegree X W gr e x (wt ξ) (deg ξ) y b)
    (x : X.Gen) (w : List (PureElement m₁ k₁ S₁)) (y : X.Gen) (b : PureElement m₂ k₂ S₂)
    (h : coeff (lift R X.right T c g x w y) b ≠ 0) :
    HasDegree X W gr e x (inputWeight w) (wordDegree w) y b := by
  refine (lift_induction (fun x w y b => HasDegree X W gr e x (inputWeight w) (wordDegree w) y b)
    ?_ ?_ ?_ ?_ x w y b h).2
  · intro x w y ξ b hw hξ hb
    obtain ⟨h1, h2⟩ := hR.proj _ _ w hw ξ hξ
    rw [h1, h2]
    exact hg x ξ y b hb
  · intro x w w' y b hw hw' hb
    obtain ⟨h1, h2⟩ := hR.homotopy _ _ w hw w' hw'
    obtain ⟨l, r, hm, hbal⟩ := hc x w' y b hb
    exact ⟨l, r, by rw [h2] at hm; linarith, fun p hp => h1 ▸ hbal p hp⟩
  · intro x w y u v z p q b hw huv hp hq hpq
    obtain ⟨h1, h2⟩ := hR.homotopy _ _ w hw _ huv
    obtain ⟨l, r, hm, hbal⟩ := (hT x u z p hp).mul hq hpq
    rw [← inputWeight_append] at hbal
    rw [← wordDegree_append] at hm
    exact ⟨l, r, by rw [h2] at hm; linarith, fun p hp => h1 ▸ hbal p hp⟩
  · intro x w y u v z p q b hw huv hp hq hpq
    obtain ⟨h1, h2⟩ := hR.homotopy _ _ w hw _ huv
    obtain ⟨l, r, hm, hbal⟩ := hp.mul (hT z v y q hq) hpq
    rw [← inputWeight_append] at hbal
    rw [← wordDegree_append] at hm
    exact ⟨l, r, by rw [h2] at hm; linarith, fun p hp => h1 ▸ hbal p hp⟩

/-- Operations of degree minus one satisfy the grading laws and are graded. -/
theorem laws_of_hasDegree (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, X.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (h : ∀ x as y b, coeff (X.op x as y) b ≠ 0 →
      HasDegree X W gr (-1) x (inputWeight as) (wordDegree as) y b) :
    (∀ x as y, ∀ b, coeff (X.op x as y) b ≠ 0 → b.maslov + X.maslov y =
        X.maslov x + (as.map PureElement.maslov).sum + as.length - 1) ∧
      (∀ x as y, ∀ b, coeff (X.op x as y) b ≠ 0 → b.alexander + X.alexander y =
        X.alexander x + (as.map PureElement.alexander).sum) ∧ X.IsGradedBy W := by
  have hM : ∀ x as y, ∀ b, coeff (X.op x as y) b ≠ 0 → b.maslov + X.maslov y =
      X.maslov x + (as.map PureElement.maslov).sum + as.length - 1 := fun x as y b hb => by
    have := (h x as y b hb).maslov
    simp only [wordDegree] at this
    linarith
  have hbal : ∀ x as y, ∀ b, coeff (X.op x as y) b ≠ 0 → ∀ p ∈ boundaryPoints m₂ m₁,
      let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
        (fun t => if t ∈ S₁ then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
      gr x p + (σ p * inp p + σ (W p) * inp (W p)) =
        gr y p + (σ p * out p + σ (W p) * out (W p)) := fun x as y b hb p hp => by
    have := (h x as y b hb).balance p hp
    simp only [arcWeight] at this ⊢
    rcases p with t | t <;> rcases hWt : W _ with s | s <;>
      simp only [hWt, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_div]
        at this ⊢ <;>
      exact this
  exact ⟨hM, fun x as y b hb => X.alexander_of_balance hW gr hA x y as b (hbal x as y b hb), hW,
    hM, gr, harc, hA, hbal⟩

/-- A graded bimodule has operations of degree minus one. -/
theorem exists_hasDegree (hX : X.IsDABimodule) (hA : X.IsGradedBy W) :
    ∃ gr : X.Gen → ℕ ⊕ ℕ → ℚ, (∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p) ∧
      (∀ x, X.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2) ∧
      ∀ x as y b, coeff (X.op x as y) b ≠ 0 →
        HasDegree X W gr (-1) x (inputWeight as) (wordDegree as) y b := by
  obtain ⟨-, hM, gr, harc, hA', hbal⟩ := hA
  refine ⟨gr, harc, hA', fun x as y b hb => ?_⟩
  refine ⟨(hX.outgoing x as y b hb).1, (hX.outgoing x as y b hb).2, ?_, fun p hp => ?_⟩
  · have := hM x as y b hb
    simp only [wordDegree]
    linarith
  · have := hbal x as y b hb p hp
    simp only [arcWeight] at this ⊢
    rcases p with t | t <;> rcases hWt : W _ with s | s <;>
      simp only [hWt, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_div]
        at this ⊢ <;>
      exact this

end BorderedKnot.Duality
