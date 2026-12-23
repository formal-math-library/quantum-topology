/-
The words of a cable.
-/
import Canon.DAHA.TypeA.IteratedJones
import Canon.Lemmas.DAHA.TypeA.ModularColumn

/-!
# The words of a cable

## Main results

* `DAHA.TypeA.exists_isCableWord_iff_mulVec`: the words of a pair `(m, n)` represent the matrices of
  `SL(2, ℤ)` that take `(1, 0)` to `(m, n)`.
-/

open Matrix

namespace DAHA.TypeA

/-- A matrix of `SL(2, ℤ)` is represented by a word of the pair `(m, n)`, for `m > 0`, exactly if it
takes `(1, 0)` to `(m, n)`. -/
theorem exists_isCableWord_iff_mulVec {m n : ℤ} (hm : 0 < m) (γ : SpecialLinearGroup (Fin 2) ℤ) :
    (∃ g, modularImage g = γ ∧ IsCableWord (m, n) g) ↔ γ.1 *ᵥ ![1, 0] = ![m, n] := by
  have h : γ.1 *ᵥ ![1, 0] = ![m, n] ↔ (m, n) = (γ.1 0 0, γ.1 1 0) := by
    simp [funext_iff, mulVec, vecHead, eq_comm]
  rw [h]
  constructor
  · rintro ⟨g, rfl, hg⟩
    exact hg.2
  · obtain ⟨g, rfl⟩ := modularImage_surjective γ
    exact fun h => ⟨g, rfl, hm, h⟩

end DAHA.TypeA
