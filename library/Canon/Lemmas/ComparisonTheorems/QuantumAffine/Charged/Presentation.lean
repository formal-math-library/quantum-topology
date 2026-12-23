/-
The algebra map out of the quantum affine algebra that a seed defines.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Charged.Quadratic

/-!
# From a seed to the quantum affine algebra

The families of a seed satisfy all relations of the quantum affine algebra in Drinfeld's new
realisation, so they are the images of its generators under an algebra map.

## Main statement

* `ComparisonTheorems.QuantumAffine.ChargedSeed.exists_algHom`.
-/

namespace ComparisonTheorems.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **A seed comes from the quantum affine algebra**: there is an algebra map that sends its
generators to the families of the seed, and `c^{s/2}` to `G s`. -/
theorem ChargedSeed.exists_algHom {I : Type} [Fintype I] {R A : Type*} [CommRing R] [Algebra ℂ R]
    [Ring A] [Algebra ℂ A] [Algebra R A] [IsScalarTower ℂ R A] {C : CartanDatum I} {q : ℂˣ}
    {G : ℤ → R} {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {H : I → ℤ → A} (h : ChargedSeed C q G k x H)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (hC : C.IsFiniteType) :
    ∃ ρ : QuantumAffine C q →ₐ[ℂ] A, (∀ s : ℤˣ, ρ (cHalf C q s) = algebraMap R A (G s)) ∧
      (∀ (s : ℤˣ) i, ρ (QuantumAffine.k C q s i) = ((k i ^ (s : ℤ) : Aˣ) : A)) ∧
      (∀ s i r, ρ (QuantumAffine.x C q s i r) = x s i r) ∧
      ∀ i r, ρ (QuantumAffine.h C q i r) = H i r := by
  let g : Gen I → A
    | .inl (s, i, r) => x s i r
    | .inr (.inl (i, r)) => H i r
    | .inr (.inr (.inl (s, i))) => ((k i ^ (s : ℤ) : Aˣ) : A)
    | .inr (.inr (.inr s)) => algebraMap R A (G s)
  have hG : ∀ (m : ℤ) (n : ℕ), G (m * n) = G m ^ n := fun m n => by
    induction n with
    | zero => simp [h.G_zero]
    | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, h.G_add, ih, pow_succ]
  have hc : ∀ n : ℤ, FreeAlgebra.lift ℂ g (freeCPow n) = algebraMap R A (G n) := fun n => by
    unfold freeCPow freeC
    split_ifs with hn
    · rw [map_pow, FreeAlgebra.lift_ι_apply, ← map_pow, Units.val_one, ← hG, one_mul,
        Int.toNat_of_nonneg hn]
    · rw [map_pow, FreeAlgebra.lift_ι_apply, ← map_pow, Units.val_neg, Units.val_one, ← hG,
        Int.toNat_of_nonneg (by omega), neg_one_mul, neg_neg]
  have hx : ∀ s i r, FreeAlgebra.lift ℂ g (freeX s i r) = x s i r := fun s i r => by simp [freeX, g]
  have hk : ∀ s i, FreeAlgebra.lift ℂ g (freeK s i) = ((k i ^ (s : ℤ) : Aˣ) : A) := fun s i => by
    simp [freeK, g]
  have hH : ∀ i r, FreeAlgebra.lift ℂ g (freeH i r) = H i r := fun i r => by simp [freeH, g]
  have hφ : ∀ u i n, FreeAlgebra.lift ℂ g (freePhi C q u i n) = realPhi C q k H u i n := by
    intro u i n
    unfold freePhi realPhi
    split_ifs with hn
    · rw [map_mul, map_expCoeff, hk]
      congr 2
      funext p
      rcases eq_or_ne p 0 with rfl | hp
      · simp [h.H_zero]
      · simp [hp, hH]
    · exact map_zero _
  have hrel : ∀ a b, Rel C q a b → FreeAlgebra.lift ℂ g a = FreeAlgebra.lift ℂ g b := by
    intro a b hab
    rcases hab with ⟨s, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
    · simp only [freeC, map_mul, FreeAlgebra.lift_ι_apply, g, map_one]
      rw [← map_mul, ← h.G_add, Units.val_neg, add_neg_cancel, h.G_zero, map_one]
    · simp only [freeC, map_mul, FreeAlgebra.lift_ι_apply (f := g) (Sum.inr (Sum.inr (Sum.inr 1)))]
      exact Algebra.commutes _ _
    · rw [map_mul, hk, hk, map_one, ← Units.val_mul, ← zpow_add, Units.val_neg, add_neg_cancel,
        zpow_zero, Units.val_one]
    · simp only [map_mul, hk, Units.val_one, zpow_one]
      exact congrArg Units.val (h.upper.k_comm i j).eq
    · simp only [map_mul, hk, hH, Units.val_one, zpow_one]
      exact (h.k_H i j r.2).eq
    · simp only [map_mul, map_smul, hk, hx, Units.val_one, zpow_one]
      exact h.k_x s i j r
    · rw [apply_ite (FreeAlgebra.lift ℂ g), map_sub, map_mul, map_mul, hH, hH, ← Ring.lie_def,
        h.lie_H_H hq i j r.2 t.2]
      simp only [map_smul, map_sub, hc, map_zero, hCoeff, Algebra.algebraMap_eq_smul_one, sub_smul]
    · simp only [map_sub, map_mul, map_smul, hH, hx, hc]
      rw [← Ring.lie_def, h.lie_H_x hq s i j r.2, hCoeff, mul_assoc, Algebra.smul_def (G _)]
    · simp only [map_sub, map_mul, map_smul, hx]
      exact sub_eq_zero.1 (h.exchangeDefect_eq_zero hq hC s i j r l)
    · simp only [map_sub, map_mul, map_smul, hx, hc, hφ]
      rw [← Ring.lie_def, sub_eq_zero.1 (h.commDefect_eq_zero hq i r l), Algebra.smul_def (G _),
        Algebra.smul_def (G _)]
    · simp only [map_sub, map_mul, hx, map_zero]
      exact sub_eq_zero.2 (h.commute_x_ne hq hC hij r l).eq
    · rw [map_zero, show freeSerre C q s i j r l = serreExpr C q (fun a b => freeX s a b) i j r l
        from rfl, map_serreExpr]
      simpa only [hx] using h.serreExpr_eq_zero hq hC s hij r l
  refine ⟨lift g hrel, fun s => ?_, fun s i => ?_, fun s i r => ?_, fun i r => ?_⟩
  · simp [cHalf, freeC, g]
  · simp [QuantumAffine.k, hk]
  · simp [QuantumAffine.x, hx]
  · simp [QuantumAffine.h, hH]

end ComparisonTheorems.QuantumAffine
