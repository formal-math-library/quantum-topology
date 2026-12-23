/-
The Temperley–Lieb algebras inside the algebra of stable tangles.
-/
import Canon.Export.Skein.StableTangle
import Canon.Lemmas.Export.Skein.StableTurns
import Canon.Lemmas.TemperleyLieb.TLBasic

/-!
# The Temperley–Lieb algebras among stable tangles

The stable tangle of a Temperley–Lieb element is multiplicative, unital and unchanged by a strand
added on the right, and the shifted turnback is the stable tangle of the last generator.

## Main results

* `Export.stableTangle_of_mul`, `Export.stableTangle_of_one`,
  `Export.stableTangle_of_addStrand`.
* `Export.shift_iterate_turnback`.
-/

open TemperleyLiebB

noncomputable section

namespace Export

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- The stable tangle of a basis element is that of its diagram. -/
theorem stableTangle_of_basis {n : ℕ} (D : Diagram n n) :
    StableTangle.of k δ n (TL.basis k δ n D) = StableTangle.ofDiagram k δ D := by
  rw [TL.basis_apply]
  simp [StableTangle.of]

/-- The unit of every Temperley–Lieb algebra goes to the unit. -/
theorem stableTangle_of_one (n : ℕ) : StableTangle.of k δ n (1 : TL k δ n) = 1 := by
  rw [← TL.basis_id, stableTangle_of_basis]
  induction n with
  | zero => exact StableTangle.ofDiagram_id_zero
  | succ n ih => rw [← Diagram.tensor_id n 1, StableTangle.ofDiagram_tensor_id, ih]

/-- The product of a Temperley–Lieb algebra goes to the product. -/
theorem stableTangle_of_mul {n : ℕ} (x y : TL k δ n) :
    StableTangle.of k δ n (x * y) =
      StableTangle.of k δ n x * StableTangle.of k δ n y := by
  suffices h : ∀ x y : Diagram n n →₀ k, StableTangle.of k δ n (compose δ y x) =
      StableTangle.of k δ n x * StableTangle.of k δ n y from h x y
  intro x y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂, mul_add]
    | single b s =>
      rw [compose_single_single]
      simp [StableTangle.of, StableTangle.ofDiagram_mul, smul_smul, mul_assoc]

/-- A strand added on the right is not seen. -/
theorem stableTangle_of_addStrand {n : ℕ} (x : TL k δ n) :
    StableTangle.of k δ (n + 1) (TL.addStrand k δ n x) = StableTangle.of k δ n x := by
  suffices h : ∀ x : Diagram n n →₀ k, StableTangle.of k δ (n + 1)
      (tensorLin x (Finsupp.single (Diagram.id 1) 1)) = StableTangle.of k δ n x from h x
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [tensorLin_single_single]
    simp [StableTangle.of, StableTangle.ofDiagram_tensor_id]

/-- The turnback on two strands shifted `n` times is the last generator on `n + 2` strands. -/
theorem shift_iterate_turnback (n : ℕ) :
    (StableTangle.shift k δ)^[n]
        (StableTangle.of k δ 2 (TL.gen k δ 0 (Nat.lt_succ_self 1))) =
      StableTangle.of k δ (n + 2) (TL.gen k δ n (Nat.lt_succ_self (n + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, TL.gen_eq, TL.gen_eq, stableTangle_of_basis,
      stableTangle_of_basis]
    have key : ∀ (m i : ℕ) (h : i + 1 < m), m = n + 1 + 2 → i = n + 1 →
        StableTangle.ofDiagram k δ (Diagram.cupCap i h) =
          StableTangle.ofDiagram k δ
            (Diagram.cupCap (n + 1) (Nat.lt_succ_self (n + 1 + 1))) := by
      intro m i h hm hi
      subst hm hi
      rfl
    have hshift : StableTangle.shift k δ
        (StableTangle.ofDiagram k δ (Diagram.cupCap n (Nat.lt_succ_self (n + 1)))) =
          StableTangle.ofDiagram k δ
            ((Diagram.id 1).tensor (Diagram.cupCap n (Nat.lt_succ_self (n + 1)))) :=
      (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    rw [hshift, id_tensor_cupCap]
    exact key _ _ _ (by omega) (by omega)

end Export
