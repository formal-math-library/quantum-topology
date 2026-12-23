import Canon.AltlandZirnbauer.BandInsulator

/-!
# Translations fix no state

In a system on a lattice of positive dimension no nonzero state is invariant under all
translations, the frame turning it into a constant square-summable function.

## Main results

* `AltlandZirnbauer.LatticeSystem.eq_zero_of_translation_fixed`.
-/

noncomputable section

namespace AltlandZirnbauer.LatticeSystem

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- A state fixed by all translations of a lattice of positive dimension is zero. -/
theorem eq_zero_of_translation_fixed (S : LatticeSystem σ) (hd : 0 < d) (v : S.space)
    (hv : ∀ n : σ.translations, S.rep (σ.splitting n) v = v) : v = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Infinite σ.translations :=
    Infinite.of_injective (fun m : Fin d → ℤ => σ.basis (Multiplicative.ofAdd m)) fun a b h =>
      Multiplicative.ofAdd.injective (σ.basis.injective h)
  refine S.frame.injective ((lp.ext (funext fun l => ?_)).trans S.frame.map_zero.symm)
  have hc : ∀ x : σ.translations, (S.frame v : σ.translations → EuclideanSpace ℂ (Fin S.rank)) x =
      (S.frame v : σ.translations → EuclideanSpace ℂ (Fin S.rank)) l := fun x => by
    conv_lhs => rw [← hv (x * l⁻¹), S.frame_translation]
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hs := (lp.memℓp (S.frame v)).summable (by norm_num)
  simp only [hc] at hs
  have h := (summable_const_iff _).1 hs
  rw [Real.rpow_eq_zero (norm_nonneg _) (by norm_num), norm_eq_zero] at h
  exact h

end AltlandZirnbauer.LatticeSystem

end
