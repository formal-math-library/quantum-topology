/-
The boundary of places with colours and directions.
-/
import Canon.Lemmas.RibbonGraph.Centred

/-!
# The boundary of places with colours and directions

Places in order on a row, with colours and directions, as the boundary of a diagram.
-/

open Set RibbonGraphB

noncomputable section

universe u

namespace DefectTQFT.FRS

variable {C : Type u}

/-- The boundary of the places `a`, with the colours `col` and the directions `ε`. -/
def placeBoundary {n : ℕ} {a : Fin n → ℝ} (hinj : Function.Injective a)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (col : Fin n → C) (ε : Fin n → Bool) : Boundary C where
  pts := range fun i => ((1 / 2, a i), (1, 0), col i, ε i)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, ha i⟩
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have : i = j := hinj (congrArg Prod.snd h)
    subst this
    rfl

/-- The boundary of the places is centred. -/
theorem isCentred_placeBoundary {n : ℕ} {a : Fin n → ℝ} (hinj : Function.Injective a)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (col : Fin n → C) (ε : Fin n → Bool) :
    (placeBoundary hinj ha col ε).IsCentred := by
  rintro _ ⟨i, rfl⟩
  exact ⟨rfl, rfl⟩

end DefectTQFT.FRS

end
