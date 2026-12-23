import Canon.CobordismGeneral.Slices.Proofs.Setting
import Canon.CobordismGeneral.Values.Proofs.Reverse.Family
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular

/-!
# Reflected times of framed and sliced bordisms

For frames and for sliced values the reflection moves each vector, so doing it twice gives back the
values.  The absence of critical points of the last time is kept.

## Main definitions

* `CobordismGeneral.Values.flipVector i`: negating one vector of a frame.

## Main results

* `CobordismGeneral.Values.map_reflectTimes_frameType`, `map_reflectTimes_slicedType`
* `CobordismGeneral.Values.isRegular_reverseFamily`: regularity is kept.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Slices (IsRegular)

noncomputable section

namespace CobordismGeneral.Values

variable {n m l : ℕ}

/-- Reflecting the vectors of a tuple twice gives it back. -/
theorem map_reflectTimes_frameType (i : Fin n) (r : ℕ) (x : (frameType n r).Value) :
    (frameType n r).map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      ((frameType n r).map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) x) = x :=
  funext fun j ↦ reflectTimes_reflectTimes i (x j)

/-- Reflecting sliced values twice gives them back. -/
theorem map_reflectTimes_slicedType (i : Fin n) (x : (Slices.slicedType n).Value) :
    (Slices.slicedType n).map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      ((Slices.slicedType n).map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) x) = x :=
  Prod.ext (funext fun j ↦ reflectTimes_reflectTimes i (x.1 j)) rfl

/-- A reflected family has no critical point of the last time when the family has none. -/
theorem isRegular_reverseFamily {k : Fin (n + 1) → ℕ} {σ : BordismFamily (n + 1) m k l}
    (i : Fin (n + 1)) (h : IsRegular σ) : IsRegular (reverseFamily i σ) := fun p hp w ↦ by
  obtain ⟨v, hv, hvw⟩ := h _ ((mem_total_reverseFamily i).1 hp) fun j ↦ timeSign i j * w j
  rw [total_reverseFamily, verticalTangent_reversePoint]
  exact ⟨reflectTimes i v, ⟨v, hv, rfl⟩, fun j hj ↦ by
    simp [hvw j hj, ← mul_assoc, timeSign_mul_self]⟩

/-- Negating one vector of a frame. -/
def flipVector (i : Fin n) : C((frameType n n).Value, (frameType n n).Value) :=
  ⟨fun v j ↦ timeSign i j • v j,
    continuous_pi fun j ↦ (continuous_apply j).const_smul (timeSign i j)⟩

/-- Negating one vector keeps frames of a subspace. -/
theorem isAdmissible_flipVector (i : Fin n) (W : Submodule ℝ (Ambient n))
    (v : (frameType n n).Value) (h : (frameType n n).IsAdmissible W v) :
    (frameType n n).IsAdmissible W (flipVector i v) := by
  refine ⟨?_, fun j ↦ W.smul_mem _ (h.2 j)⟩
  let u : Fin n → ℝˣ := fun j ↦
    ⟨timeSign i j, timeSign i j, timeSign_mul_self i j, timeSign_mul_self i j⟩
  exact h.1.units_smul u

end CobordismGeneral.Values
