/-
The trace form of sl(N) as the multiple of the Killing form that gives the highest root length two.
-/
import Canon.Algebra.Vertex.SlAffine
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The normalised Killing form of `sl(N)`

## Main results

* `CFT.eq_slTraceForm_iff`: the trace form of `sl(N)` is the multiple of the Killing form for which
  the highest root has square length two.
-/

open LieAlgebra LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT

/-- **The trace form is the normalised Killing form.** A bilinear form `B` on `sl(N)`, with
`N = n + 2`, is the trace form exactly when it is a multiple of the Killing form for which the
highest root `θ = ε₁ - ε_N` has square length `(θ, θ) = B t t = 2`. Here `t` is the element of the
diagonal Cartan subalgebra that represents `θ` for `B`. -/
theorem eq_slTraceForm_iff {n : ℕ} (B : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)) :
    B = slTraceForm (n + 2) ↔ (∃ c : ℂ, B = c • killingForm ℂ (sl (Fin (n + 2)) ℂ)) ∧
      ∃ t : sl (Fin (n + 2)) ℂ, IsDiag t.1 ∧
        (∀ h : sl (Fin (n + 2)) ℂ, IsDiag h.1 → B t h = h.1 0 0 - h.1 (Fin.last _) (Fin.last _)) ∧
        B t t = 2 := by
  have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := (Fin.last_pos).ne
  set u : sl (Fin (n + 2)) ℂ := singleSubSingle 0 (Fin.last (n + 1)) 1
  have hu : IsDiag u.1 := fun i j hij => by
    simp only [u, val_singleSubSingle, Matrix.sub_apply]
    rw [single_apply, single_apply, if_neg fun h => hij (h.1.symm.trans h.2),
      if_neg fun h => hij (h.1.symm.trans h.2), sub_zero]
  have huh (h : sl (Fin (n + 2)) ℂ) :
      slTraceForm (n + 2) u h = h.1 0 0 - h.1 (Fin.last _) (Fin.last _) := by
    rw [slTraceForm, LieSubalgebra.matrixTraceForm_apply, val_singleSubSingle, sub_mul,
      trace_sub, trace_single_mul, trace_single_mul, one_smul, one_smul]
  have huu : u.1 0 0 - u.1 (Fin.last _) (Fin.last _) = 2 := by
    norm_num [u, val_singleSubSingle, hne, hne.symm]
  have hN : (2 * ((n + 2 : ℕ) : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))
  have hk : killingForm ℂ (sl (Fin (n + 2)) ℂ) = (2 * ((n + 2 : ℕ) : ℂ)) • slTraceForm (n + 2) := by
    ext x y
    rw [SlTrace.killingForm_sl, LinearMap.smul_apply, LinearMap.smul_apply, slTraceForm,
      LieSubalgebra.matrixTraceForm_apply, smul_eq_mul]
  constructor
  · rintro rfl
    exact ⟨⟨(2 * ((n + 2 : ℕ) : ℂ))⁻¹, by rw [hk, smul_smul, inv_mul_cancel₀ hN, one_smul]⟩, u, hu,
      fun h _ => huh h, (huh u).trans huu⟩
  · rintro ⟨⟨c, rfl⟩, t, ht, hth, htt⟩
    have h1 := hth u hu
    rw [huu, hk, smul_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      ← (slTraceForm_isSymm _).eq, huh, ← hth t ht, htt, smul_eq_mul] at h1
    rw [hk, smul_smul, mul_right_cancel₀ two_ne_zero (h1.trans (one_mul 2).symm), one_smul]

end CFT
