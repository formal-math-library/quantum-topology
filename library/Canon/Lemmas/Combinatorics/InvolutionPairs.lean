/-
Normal form of an involution of a finite type.
-/
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Normal form of an involution of a finite type

An involution `σ` of a finite type is, up to a bijection, the identity on `Fin a` together with
the exchange of the two copies of `Fin b`: the type is in bijection with `Fin a ⊕ Fin b × Bool`
so that `σ` fixes the points of the first summand and flips the Boolean of the second.

## Main result

* `Function.Involutive.exists_equiv_sum_prod_bool`: the normal form.
-/

open Function

/-- **Normal form of an involution of a finite type.**  An involution `σ` of a finite type `ι`
corresponds, under a bijection of `Fin a ⊕ Fin b × Bool` with `ι`, to the map that fixes the
points of `Fin a` and flips the Boolean: its fixed points are numbered by `Fin a` and its orbits
with two elements by `Fin b`. -/
theorem Function.Involutive.exists_equiv_sum_prod_bool {ι : Type*} [Finite ι] {σ : ι → ι}
    (hσ : Involutive σ) :
    ∃ (a b : ℕ) (e : Fin a ⊕ Fin b × Bool ≃ ι), (∀ i, σ (e (Sum.inl i)) = e (Sum.inl i)) ∧
      ∀ i s, σ (e (Sum.inr (i, s))) = e (Sum.inr (i, !s)) := by
  classical
  let _ : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  -- the fixed points, and the smaller point of each orbit with two elements
  let eF : {k : ι // σ k = k} ≃ Fin (Nat.card {k : ι // σ k = k}) := Finite.equivFin _
  let eR : {k : ι // k < σ k} ≃ Fin (Nat.card {k : ι // k < σ k}) := Finite.equivFin _
  let f : {k : ι // σ k = k} ⊕ {k : ι // k < σ k} × Bool → ι := fun x =>
    match x with
    | Sum.inl k => k.1
    | Sum.inr (k, false) => k.1
    | Sum.inr (k, true) => σ k.1
  have hf : Bijective f := by
    constructor
    · rintro (⟨k, hk⟩ | ⟨⟨k, hk⟩, _ | _⟩) (⟨l, hl⟩ | ⟨⟨l, hl⟩, _ | _⟩) h
      · obtain rfl : k = l := h
        rfl
      · obtain rfl : k = l := h
        rw [hk] at hl
        exact absurd hl (lt_irrefl _)
      · obtain rfl : k = σ l := h
        rw [hσ l] at hk
        rw [← hk] at hl
        exact absurd hl (lt_irrefl _)
      · obtain rfl : k = l := h
        rw [hl] at hk
        exact absurd hk (lt_irrefl _)
      · obtain rfl : k = l := h
        rfl
      · obtain rfl : k = σ l := h
        rw [hσ l] at hk
        exact absurd hk (lt_asymm hl)
      · obtain rfl : σ k = l := h
        rw [hσ k] at hl
        rw [← hl] at hk
        exact absurd hk (lt_irrefl _)
      · obtain rfl : σ k = l := h
        rw [hσ k] at hl
        exact absurd hl (lt_asymm hk)
      · obtain rfl : k = l := hσ.injective h
        rfl
    · intro k
      rcases lt_trichotomy k (σ k) with h | h | h
      · exact ⟨Sum.inr (⟨k, h⟩, false), rfl⟩
      · exact ⟨Sum.inl ⟨k, h.symm⟩, rfl⟩
      · exact ⟨Sum.inr (⟨σ k, by rwa [hσ k]⟩, true), hσ k⟩
  refine ⟨_, _, (Equiv.sumCongr eF.symm (Equiv.prodCongr eR.symm (Equiv.refl Bool))).trans
    (Equiv.ofBijective f hf), fun i => (eF.symm i).2, fun i s => ?_⟩
  cases s
  · rfl
  · exact hσ _
