import Canon.Export.Invariant.TLTensorAction
import Canon.QuantumSl2.GraphicalBasis

/-!
# Tests of the Temperley–Lieb action on tensor powers

The tests give the matrix of the one generator on two factors, its compatibility with the coproducts
of `E` and `F`, the factors on which the generators on three strands act, and some elements that
the action tells apart.
-/

noncomputable section

namespace Export.TLTensorActionSanity

open TemperleyLieb (e)

variable {R : Type*} [CommRing R] (ζ : Rˣ)

/-- The loop value of the action. -/
abbrev loop : R := -(ζ : R) - ((ζ⁻¹ : Rˣ) : R)

/-- The image of a vector at the four basis vectors of two factors. -/
theorem two_strand_matrix (f : (Fin 2 → Fin 2) → R) :
    tlTensorAction ζ 2 (e R (loop ζ) 2 0) f ![0, 0] = 0 ∧
    tlTensorAction ζ 2 (e R (loop ζ) 2 0) f ![0, 1] = -(ζ : R) * f ![0, 1] + f ![1, 0] ∧
    tlTensorAction ζ 2 (e R (loop ζ) 2 0) f ![1, 0] =
      f ![0, 1] - ((ζ⁻¹ : Rˣ) : R) * f ![1, 0] ∧
    tlTensorAction ζ 2 (e R (loop ζ) 2 0) f ![1, 1] = 0 := by
  have h : ∀ s x y, setLetters s (0 : Fin 2) 1 x y = ![x, y] := by
    intro s x y
    funext q
    fin_cases q <;> simp [setLetters]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := cupWeight_values ζ
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [tlTensorAction, cupCapOp_apply, h, leftPos, rightPos, h₀, h₁, h₂, h₃]
  rw [mul_sub, ← mul_assoc, Units.mul_inv]
  ring

/-- The image of the generator on two factors lies on the line of the cup of the graphical
basis of the invariants. -/
theorem image_eq_cupEntry {k : Type*} [Field k] (q : kˣ) (f : (Fin 2 → Fin 2) → k)
    (s : Fin 2 → Fin 2) :
    tlTensorAction q 2 (e k (-(q : k) - ((q⁻¹ : kˣ) : k)) 2 0) f s =
      QuantumSl2.cupEntry q (s 0) (s 1) * (f ![0, 1] - ((q⁻¹ : kˣ) : k) * f ![1, 0]) := by
  have h : ∀ x y, setLetters s (0 : Fin 2) 1 x y = ![x, y] := by
    intro x y
    funext i
    fin_cases i <;> simp [setLetters]
  simp [tlTensorAction, cupCapOp_apply, h, leftPos, rightPos, cupWeight, QuantumSl2.cupEntry]

/-- `Δ E = E ⊗ K + 1 ⊗ E` on two factors, with `E v₁ = v₀`, `K v₀ = ζ v₀`, `K v₁ = ζ⁻¹ v₁`. -/
def coprodE (f : (Fin 2 → Fin 2) → R) : (Fin 2 → Fin 2) → R := fun s =>
  (if s 0 = 0 then (if s 1 = 0 then (ζ : R) else ((ζ⁻¹ : Rˣ) : R)) * f ![1, s 1] else 0) +
    if s 1 = 0 then f ![s 0, 1] else 0

/-- `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` on two factors, with `F v₀ = v₁`. -/
def coprodF (f : (Fin 2 → Fin 2) → R) : (Fin 2 → Fin 2) → R := fun s =>
  (if s 0 = 1 then f ![0, s 1] else 0) +
    if s 1 = 1 then (if s 0 = 0 then ((ζ⁻¹ : Rˣ) : R) else (ζ : R)) * f ![s 0, 0] else 0

/-- The generator commutes with `Δ E`. -/
theorem commute_coprodE (f : (Fin 2 → Fin 2) → R) :
    tlTensorAction ζ 2 (e R (loop ζ) 2 0) (coprodE ζ f) =
      coprodE ζ (tlTensorAction ζ 2 (e R (loop ζ) 2 0) f) := by
  funext s
  obtain ⟨a₀, a₁, a₂, a₃⟩ := two_strand_matrix ζ (coprodE ζ f)
  obtain ⟨_, b₁, b₂, b₃⟩ := two_strand_matrix ζ f
  have hs : s = ![s 0, s 1] := List.ofFn_inj.mp rfl
  have c₀ : s 0 = 0 ∨ s 0 = 1 := by omega
  have c₁ : s 1 = 0 ∨ s 1 = 1 := by omega
  rcases c₀ with c₀ | c₀ <;> rcases c₁ with c₁ | c₁ <;> rw [hs, c₀, c₁] <;>
    simp [a₀, a₁, a₂, a₃, b₁, b₂, b₃, coprodE] <;>
    simp [mul_sub, ← mul_assoc]

/-- The generator commutes with `Δ F`. -/
theorem commute_coprodF (f : (Fin 2 → Fin 2) → R) :
    tlTensorAction ζ 2 (e R (loop ζ) 2 0) (coprodF ζ f) =
      coprodF ζ (tlTensorAction ζ 2 (e R (loop ζ) 2 0) f) := by
  funext s
  obtain ⟨a₀, a₁, a₂, a₃⟩ := two_strand_matrix ζ (coprodF ζ f)
  obtain ⟨b₀, b₁, b₂, _⟩ := two_strand_matrix ζ f
  have hs : s = ![s 0, s 1] := List.ofFn_inj.mp rfl
  have c₀ : s 0 = 0 ∨ s 0 = 1 := by omega
  have c₁ : s 1 = 0 ∨ s 1 = 1 := by omega
  rcases c₀ with c₀ | c₀ <;> rcases c₁ with c₁ | c₁ <;> rw [hs, c₀, c₁] <;>
    simp [a₀, a₁, a₂, a₃, b₀, b₁, b₂, coprodF] <;>
    simp [mul_sub, ← mul_assoc]

/-- The basis vector of a word. -/
def word {n : ℕ} (w : Fin n → Fin 2) : (Fin n → Fin 2) → R := Pi.single w 1

/-- On three factors the first generator leaves the last factor as it is. -/
theorem three_strand_first :
    tlTensorAction ζ 3 (e R (loop ζ) 3 0) (word ![0, 1, 1]) ![1, 0, 1] = 1 ∧
    tlTensorAction ζ 3 (e R (loop ζ) 3 0) (word ![0, 1, 1]) ![1, 0, 0] = 0 ∧
    tlTensorAction ζ 3 (e R (loop ζ) 3 0) (word ![1, 1, 0]) ![1, 0, 1] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [tlTensorAction, cupCapOp_apply, word, cupWeight, setLetters, leftPos, rightPos,
      Pi.single_apply, funext_iff, Fin.forall_fin_succ, Function.update_apply]

/-- On three factors the second generator leaves the first factor as it is. -/
theorem three_strand_second :
    tlTensorAction ζ 3 (e R (loop ζ) 3 1) (word ![1, 0, 1]) ![1, 1, 0] = 1 ∧
    tlTensorAction ζ 3 (e R (loop ζ) 3 1) (word ![1, 0, 1]) ![0, 1, 0] = 0 := by
  refine ⟨?_, ?_⟩ <;>
    simp [tlTensorAction, cupCapOp_apply, word, cupWeight, setLetters, leftPos, rightPos,
      Pi.single_apply, funext_iff, Fin.forall_fin_succ, Function.update_apply]

/-- The two generators on three strands act differently, and neither acts as zero. -/
theorem generators_ne [Nontrivial R] :
    tlTensorAction ζ 3 (e R (loop ζ) 3 0) ≠ tlTensorAction ζ 3 (e R (loop ζ) 3 1) ∧
      tlTensorAction ζ 3 (e R (loop ζ) 3 0) ≠ 0 := by
  obtain ⟨h, -, -⟩ := three_strand_first ζ
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [he] at h
    simp [tlTensorAction, cupCapOp_apply, word, cupWeight, setLetters, leftPos, rightPos,
      funext_iff, Fin.forall_fin_succ, Function.update_apply] at h
  · rw [he] at h
    simp at h

/-- On fewer than two strands there is only the scalar action. -/
theorem one_strand (x : TemperleyLieb R (loop ζ) 1) :
    ∃ r : R, tlTensorAction ζ 1 x = algebraMap R _ r := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  induction a using FreeAlgebra.induction with
  | grade0 r => exact ⟨r, by simp⟩
  | grade1 i => exact Fin.elim0 i
  | mul a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨r * t, by rw [map_mul, map_mul, hr, ht, ← map_mul]⟩
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨r + t, by rw [map_add, map_add, hr, ht, ← map_add]⟩

end Export.TLTensorActionSanity

end
