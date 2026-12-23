/-
Signs and rotations of leaves.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LeafRelations

/-!
# Signs and rotations of leaves

The value of leaf data is odd in each leaf and invariant under rotations of the three leaves of
a pair.

## Main results

* `FiniteTypeFoundations.LeafCalculus.leafValue_scale`: reversing leaves multiplies by the signs.
* `FiniteTypeFoundations.LeafCalculus.leafValue_rotate`: rotating the leaves of each pair.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix

variable {g f k : ℕ} {E Y : LagrangianClass 3 0}
  {D D' : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}

/-- **Reversing a leaf changes the sign.** -/
theorem LeafCalculus.leafValue_neg_leaf (hP : LeafCalculus E Y) (hD : IsLeafData D)
    (hD' : IsLeafData D') (s : Fin k × Fin 3)
    (h : ∀ c d, c ≠ Sum.inr s → d ≠ Sum.inr s → D' c d = D c d)
    (h' : ∀ c, c ≠ Sum.inr s → D' (Sum.inr s) c = -D (Sum.inr s) c) :
    leafValue E Y D' = -leafValue E Y D := by
  classical
  let D₀ : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ := Matrix.of fun c d =>
    if c = Sum.inr s ∨ d = Sum.inr s then 0 else D c d
  have h₀ : IsLeafData D₀ :=
    ⟨Matrix.IsSymm.ext fun c d => by simp [D₀, or_comm, hD.symm.apply],
      fun x y => by simp [D₀, hD.top]⟩
  have e := hP.leafValue_add h₀ hD hD' s (fun c d hc hd => by simp [D₀, hc, hd])
    (fun c d hc hd => by simp [D₀, hc, hd, h c d hc hd]) fun c hc => by simp [D₀, h' c hc]
  rw [hP.leafValue_eq_zero h₀ s fun c _ => by simp [D₀]] at e
  exact eq_neg_of_add_eq_zero_right e.symm

/-- **The value is odd in each leaf.** -/
theorem LeafCalculus.leafValue_scale (hP : LeafCalculus E Y) (η : Fin k × Fin 3 → ℤˣ)
    (hD : IsLeafData D) (hD' : IsLeafData D')
    (h : ∀ c d, (c = d → ∃ x, c = Sum.inl x) →
      D' c d = Sum.elim (fun _ => 1) (fun s => (η s : ℤ)) c *
        Sum.elim (fun _ => 1) (fun s => (η s : ℤ)) d * D c d) :
    leafValue E Y D' = ((∏ s, η s : ℤˣ) : ℤ) • leafValue E Y D := by
  classical
  let w : Finset (Fin k × Fin 3) → LeafIndex g f k → ℤ := fun S =>
    Sum.elim (fun _ => 1) fun s => if s ∈ S then (η s : ℤ) else 1
  let X : Finset (Fin k × Fin 3) → Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ := fun S =>
    Matrix.of fun c d => w S c * w S d * D c d
  have hX : ∀ S, IsLeafData (X S) := fun S =>
    ⟨Matrix.IsSymm.ext fun c d => by simp [X, mul_comm (w S c), hD.symm.apply],
      fun x y => by simp [X, hD.top]⟩
  have key : ∀ S, leafValue E Y (X S) = ((∏ s ∈ S, η s : ℤˣ) : ℤ) • leafValue E Y D := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : X ∅ = D := Matrix.ext fun c d => by rcases c with c | c <;> rcases d with d | d <;>
        simp [X, w]
      simp [this]
    | insert s S hs ih =>
      have hw : ∀ c, c ≠ Sum.inr s → w (insert s S) c = w S c := by
        rintro (c | t) hc
        · rfl
        · have : t ≠ s := fun e => hc (congrArg Sum.inr e)
          simp [w, this]
      have hws : w S (Sum.inr s) = 1 := by simp [w, hs]
      have hwi : w (insert s S) (Sum.inr s) = (η s : ℤ) := by simp [w]
      rw [Finset.prod_insert hs, Units.val_mul, mul_smul, ← ih]
      rcases Int.units_eq_one_or (η s) with e | e
      · rw [e, Units.val_one, one_smul]
        refine congrArg _ (Matrix.ext fun c d => ?_)
        have hall : ∀ c, w (insert s S) c = w S c := fun c => by
          rcases eq_or_ne c (Sum.inr s) with rfl | hc
          · rw [hwi, hws, e, Units.val_one]
          · exact hw c hc
        simp [X, hall]
      · rw [e, Units.val_neg, Units.val_one, neg_one_smul]
        refine hP.leafValue_neg_leaf (hX S) (hX _) s (fun c d hc hd => by simp [X, hw c hc, hw d hd])
          fun c hc => ?_
        simp [X, hwi, hws, hw c hc, e]
  rw [← key Finset.univ]
  refine hP.leafValue_congr hD' fun c d hcd => ?_
  rw [h c d hcd]
  rcases c with c | c <;> rcases d with d | d <;> simp [X, w]

/-- **Rotating the leaves of each pair keeps the value.** -/
theorem LeafCalculus.leafValue_rotate (hP : LeafCalculus E Y) (hD : IsLeafData D) :
    leafValue E Y (D.submatrix (Sum.map id fun s => (s.1, s.2 + 1))
      (Sum.map id fun s => (s.1, s.2 + 1))) = leafValue E Y D := by
  classical
  let ρ : Finset (Fin k) → LeafIndex g f k → LeafIndex g f k := fun S =>
    Sum.map id fun s => if s.1 ∈ S then (s.1, s.2 + 1) else s
  suffices H : ∀ S, ∀ D, IsLeafData D →
      leafValue E Y (D.submatrix (ρ S) (ρ S)) = leafValue E Y D by
    simpa [ρ] using H Finset.univ D hD
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro D _
    have : ρ ∅ = id := funext fun c => by rcases c with c | c <;> simp [ρ]
    rw [this, Matrix.submatrix_id_id]
  | insert v S hv ih =>
    intro D hD
    let a := Equiv.swap (Sum.inr (v, 0)) (Sum.inr (v, 1) : LeafIndex g f k)
    let b := Equiv.swap (Sum.inr (v, 1)) (Sum.inr (v, 2) : LeafIndex g f k)
    have ha : ∀ x, a (Sum.inl x) = Sum.inl x := fun x => by simp [a, Equiv.swap_apply_def]
    have hb : ∀ x, b (Sum.inl x) = Sum.inl x := fun x => by simp [b, Equiv.swap_apply_def]
    have e : ρ (insert v S) = a ∘ b ∘ ρ S := funext fun c => by
      rcases c with x | ⟨u, i⟩
      · simp [ρ, ha, hb]
      · rcases eq_or_ne u v with rfl | hu
        · fin_cases i <;> simp [ρ, hv, a, b, Equiv.swap_apply_def]
        · by_cases hS : u ∈ S <;> simp [ρ, hS, hu, a, b, Equiv.swap_apply_def]
    rw [e, ← Function.comp_assoc, ← Matrix.submatrix_submatrix,
      ih _ (hD.submatrix fun x => by simp [ha, hb]), ← Matrix.submatrix_submatrix,
      hP.leafValue_swap (hD.submatrix ha) v (show (1 : Fin 3) ≠ 2 by decide),
      hP.leafValue_swap hD v (show (0 : Fin 3) ≠ 1 by decide), neg_neg]

end FiniteTypeFoundations

end
