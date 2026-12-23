import Canon.Bordism.UnitaryTQFT
import Canon.Lemmas.Bordism.ColouringForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-!
# The colouring theories over the complex numbers are unitary and positive
-/

noncomputable section

namespace BordismB.Colouring

variable {m : ℕ}

/-- The standard forms of a colouring theory over the complex numbers are positive. -/
theorem form_re_pos (κ : Type) [Finite κ] (S : ClosedOrientedManifold m)
    (x : (colouringTQFT ℂ κ m).obj S) (hx : x ≠ 0) : 0 < (form ℂ κ m S x x).re := by
  classical
  let _ : Fintype (LocallyConstant S.carrier κ) := Fintype.ofFinite _
  let f : LocallyConstant S.carrier κ → ℂ := x
  have hf : f ≠ 0 := hx
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
  change 0 < (LinearMap.starForm ℂ (LocallyConstant S.carrier κ) f f).re
  rw [LinearMap.starForm_apply, Complex.re_sum]
  have hterm : ∀ b, (star (f b) * f b).re = Complex.normSq (f b) := fun b => by
    simp [Complex.normSq_apply, Complex.mul_re]
  simp only [hterm]
  exact Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
    ⟨a, Finset.mem_univ a, Complex.normSq_pos.2 ha⟩

/-- The colouring theory is unitary with its standard forms. -/
theorem isUnitary_form (κ : Type) [Finite κ] :
    TQFT.IsUnitary (colouringTQFT ℂ κ m) (form ℂ κ m) where
  symm S x y := form_symm S x y
  bijective S := form_bijective S
  map_ofDiffeo f hf x y := form_map_ofDiffeo f hf x y
  map_reverse_vector W y := form_map_reverse_vector W y
  map_reverse W x y := form_map_reverse W x y

end BordismB.Colouring
