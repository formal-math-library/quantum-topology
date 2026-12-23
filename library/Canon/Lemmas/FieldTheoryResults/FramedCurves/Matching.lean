/-
Schemes of arcs and circles are determined by their numbers of colourings.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Schemes with the same numbers of colourings

A scheme consists of directed arcs, which join given ends, and of circles, all with signs.  In a
colouring the sign of an arc takes the colour at its beginning to the one at its end, and the sign
of a circle fixes its colour.  The numbers of colourings determine the scheme up to the numbering.

## Main results

* `FieldTheoryResults.FramedCurves.exists_equiv_of_schemeCount_eq`
-/

open Function

namespace FieldTheoryResults.FramedCurves

variable {Z : Type*} {m n m' n' : ℕ}

open Classical in
/-- The number of colourings of a scheme with the colours `z` at the ends. -/
noncomputable def schemeCount {S : Type*} [MulAction ℤˣ S] (e : Fin m × Bool ≃ Z)
    (ω : Fin m ⊕ Fin n → ℤˣ) (z : Z → S) : ℕ :=
  if ∀ i, z (e (i, true)) = ω (.inl i) • z (e (i, false)) then
    ∏ j, Nat.card {s : S // ω (.inr j) • s = s} else 0

variable {e : Fin m × Bool ≃ Z} {e' : Fin m' × Bool ≃ Z} {ω : Fin m ⊕ Fin n → ℤˣ}
  {ω' : Fin m' ⊕ Fin n' → ℤˣ}

theorem schemeCount_ne_zero {S : Type*} [Finite S] [MulAction ℤˣ S] {s : S}
    (hs : ∀ ε : ℤˣ, ε • s = s) {z : Z → S}
    (h : ∀ i, z (e (i, true)) = ω (.inl i) • z (e (i, false))) : schemeCount e ω z ≠ 0 := by
  rw [schemeCount, if_pos h]
  exact Finset.prod_ne_zero_iff.2 fun j _ => Nat.card_ne_zero.2 ⟨⟨s, hs _⟩, inferInstance⟩

/-- The arcs correspond. -/
theorem exists_arc_eq {o : Z → Bool} {o₀ : Bool} (ho : ∀ i ε, o (e (i, ε)) = xor ε o₀)
    (ho' : ∀ i ε, o (e' (i, ε)) = xor ε o₀)
    (h : ∀ (S : Type) [Finite S] [MulAction ℤˣ S] (z : Z → S),
      schemeCount e ω z = schemeCount e' ω' z)
    (i' : Fin m') : ∃ i, (∀ ε, e' (i', ε) = e (i, ε)) ∧ ω' (.inl i') = ω (.inl i) := by
  -- each arc of the first scheme has a colour of its own
  let z : Z → Fin m → ZMod 3 := fun w =>
    (bif (e.symm w).2 then ω (.inl (e.symm w).1) else 1) • Pi.single (e.symm w).1 1
  have hz : ∀ i ε, z (e (i, ε)) = (bif ε then ω (.inl i) else 1) • Pi.single i 1 := fun i ε => by
    simp [z]
  have h1 : schemeCount e ω z ≠ 0 := schemeCount_ne_zero (s := 0) (fun ε => smul_zero ε) fun i => by
    rw [hz, hz, cond_true, cond_false, one_smul]
  rw [h] at h1
  have h2 : ∀ i, z (e' (i, true)) = ω' (.inl i) • z (e' (i, false)) := by
    by_contra hn
    exact h1 (if_neg hn)
  have h3 : ∀ ε, ∃ i, e' (i', ε) = e (i, ε) := fun ε => by
    obtain ⟨⟨i, δ⟩, hi⟩ := e.surjective (e' (i', ε))
    have h4 := ho' i' ε
    rw [← hi, ho] at h4
    obtain rfl : δ = ε := by simpa using h4
    exact ⟨i, hi.symm⟩
  choose i hi using h3
  have h5 := h2 i'
  rw [hi, hi, hz, hz, cond_true, cond_false, one_smul] at h5
  have h6 := congrFun h5 (i true)
  have hne : ∀ ε : ℤˣ, ε • (1 : ZMod 3) ≠ 0 := by decide
  have h7 : i true = i false := by
    by_contra hn
    exact hne _ (by simpa [hn] using h6)
  have hinj : ∀ ε δ : ℤˣ, ε • (1 : ZMod 3) = δ • 1 → ε = δ := by decide
  refine ⟨i false, fun ε => ?_, ?_⟩
  · cases ε
    · exact hi false
    · rw [hi, h7]
  · rw [h7] at h6
    exact (hinj _ _ (by simpa using h6)).symm

/-- **Schemes with the same numbers of colourings correspond.** -/
theorem exists_equiv_of_schemeCount_eq {o : Z → Bool} {o₀ : Bool}
    (ho : ∀ i ε, o (e (i, ε)) = xor ε o₀) (ho' : ∀ i ε, o (e' (i, ε)) = xor ε o₀)
    (h : ∀ (S : Type) [Finite S] [MulAction ℤˣ S] (z : Z → S),
      schemeCount e ω z = schemeCount e' ω' z) :
    ∃ (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n'), (∀ i ε, e' (σ i, ε) = e (i, ε)) ∧
      ∀ i, ω' (Sum.map σ τ i) = ω i := by
  choose σ hσ hσω using exists_arc_eq ho' ho fun S _ _ z => (h S z).symm
  choose σ' hσ' _ using exists_arc_eq ho ho' h
  have h1 : ∀ i, σ' (σ i) = i := fun i =>
    congrArg Prod.fst (e.injective ((hσ' (σ i) true).symm.trans (hσ i true).symm))
  have h2 : ∀ i, σ (σ' i) = i := fun i =>
    congrArg Prod.fst (e'.injective ((hσ (σ' i) true).symm.trans (hσ' i true).symm))
  -- the circles are counted by colourings whose ends have the colour zero
  have h3 : ∀ r : ℕ, ∏ j, Nat.card {s : ZMod (r + 1) // ω (.inr j) • s = s} =
      ∏ j, Nat.card {s : ZMod (r + 1) // ω' (.inr j) • s = s} := fun r => by
    have h4 := h (ZMod (r + 1)) fun _ => 0
    rwa [schemeCount, schemeCount, if_pos (by simp), if_pos (by simp)] at h4
  have h4 : n = n' := by
    have h5 : ∀ ε : ℤˣ, Fintype.card {s : ZMod 2 // ε • s = s} = 2 := by decide
    have h6 := h3 1
    simp only [Nat.card_eq_fintype_card, h5, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.reduceAdd] at h6
    exact Nat.pow_right_injective le_rfl h6
  have h5 : Fintype.card {j // ω (.inr j) = 1} = Fintype.card {j // ω' (.inr j) = 1} := by
    have h5 : ∀ ε : ℤˣ, Fintype.card {s : ZMod 3 // ε • s = s} = if ε = 1 then 3 else 1 := by decide
    have h6 := h3 2
    simp only [Nat.card_eq_fintype_card, h5, Nat.reduceAdd, Finset.prod_ite, Finset.prod_const,
      one_pow, mul_one, ← Fintype.card_subtype] at h6
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h6
  have h6 : ∀ ε, Nonempty ({j // ω (.inr j) = ε} ≃ {j // ω' (.inr j) = ε}) := fun ε => by
    refine Fintype.card_eq.1 ?_
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h5
    · have h7 : ∀ {ε : ℤˣ}, ε = -1 ↔ ¬ε = 1 := by decide
      simp only [h7, Fintype.card_subtype_compl, h5, Fintype.card_fin, h4]
  have F := fun ε => (h6 ε).some
  refine ⟨⟨σ, σ', h1, h2⟩,
    Equiv.ofFiberEquiv (f := fun j => ω (.inr j)) (g := fun j => ω' (.inr j)) F,
    fun i ε => (hσ i ε).symm, ?_⟩
  rintro (i | j)
  · exact (hσω i).symm
  · exact Equiv.ofFiberEquiv_map (f := fun j => ω (.inr j)) (g := fun j => ω' (.inr j)) F j

end FieldTheoryResults.FramedCurves
