/-
Frames of the sections of a twisted bundle differ by invertible matrices.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Changes of frames

The frames of the sections of a twisted bundle with `a` members form a torsor under the
invertible `a × a` matrices over the parameters.

* `ClassicalLanglands.BunG.TwoChartTorsor.IsFrame.changeFrame`: a matrix times a frame.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsFrame.existsUnique_changeFrame`: two frames differ by
  exactly one invertible matrix.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace Fintype

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a : ℕ} {v w : Fin a → M}

/-- Combining combinations multiplies the coefficients. -/
theorem linearCombination_linearCombination (U : Matrix (Fin a) (Fin a) R) (r : Fin a → R) :
    Fintype.linearCombination R (fun i ↦ Fintype.linearCombination R v (U i)) r =
      Fintype.linearCombination R v (Matrix.vecMul r U) := by
  rw [Matrix.vecMul_eq_sum, map_sum, Fintype.linearCombination_apply]
  simp only [map_smul]

/-- An invertible matrix carries a basis of a submodule to a basis of the same submodule. -/
theorem linearCombination_changeBasis (hv : Function.Injective (Fintype.linearCombination R v))
    (U : (Matrix (Fin a) (Fin a) R)ˣ) :
    Function.Injective
        (Fintype.linearCombination R fun i ↦ Fintype.linearCombination R v
          ((U : Matrix (Fin a) (Fin a) R) i)) ∧
      LinearMap.range
          (Fintype.linearCombination R fun i ↦ Fintype.linearCombination R v
            ((U : Matrix (Fin a) (Fin a) R) i)) =
        LinearMap.range (Fintype.linearCombination R v) := by
  have h : Fintype.linearCombination R
      (fun i ↦ Fintype.linearCombination R v ((U : Matrix (Fin a) (Fin a) R) i)) =
      Fintype.linearCombination R v ∘ₗ (U : Matrix (Fin a) (Fin a) R).vecMulLinear :=
    LinearMap.ext fun r ↦ linearCombination_linearCombination _ r
  have hinj := Matrix.vecMul_injective_of_isUnit U.isUnit
  have hsurj : Function.Surjective (U : Matrix (Fin a) (Fin a) R).vecMulLinear :=
    Matrix.vecMul_surjective_iff_isUnit.2 U.isUnit
  refine ⟨fun x y hxy ↦ hinj (hv ?_), ?_⟩
  · rw [← linearCombination_linearCombination, ← linearCombination_linearCombination]
    exact hxy
  · rw [h, LinearMap.range_comp, LinearMap.range_eq_top.2 hsurj, Submodule.map_top]

/-- Two bases of one submodule differ by exactly one invertible matrix. -/
theorem existsUnique_changeBasis (hv : Function.Injective (Fintype.linearCombination R v))
    (hw : Function.Injective (Fintype.linearCombination R w))
    (h : LinearMap.range (Fintype.linearCombination R v) =
      LinearMap.range (Fintype.linearCombination R w)) :
    ∃! U : (Matrix (Fin a) (Fin a) R)ˣ,
      ∀ i, Fintype.linearCombination R v ((U : Matrix (Fin a) (Fin a) R) i) = w i := by
  have hmem : ∀ (x : Fin a → M) i, x i ∈ LinearMap.range (Fintype.linearCombination R x) :=
    fun x i ↦
    ⟨Pi.single i 1, by simp [Fintype.linearCombination_apply_single]⟩
  choose U hU using fun i ↦ LinearMap.mem_range.1 (h.ge (hmem w i))
  choose V hV using fun i ↦ LinearMap.mem_range.1 (h.le (hmem v i))
  have h₁ : Matrix.of U * Matrix.of V = 1 := by
    refine Matrix.ext fun i ↦ congr_fun (hw ?_)
    rw [show (Matrix.of U * Matrix.of V) i = Matrix.vecMul (U i) (Matrix.of V) from rfl,
      ← linearCombination_linearCombination,
      show (fun i ↦ Fintype.linearCombination R w (Matrix.of V i)) = v from funext hV,
      show (1 : Matrix (Fin a) (Fin a) R) i = Pi.single i 1 from
        funext fun j ↦ Matrix.one_eq_pi_single,
      Fintype.linearCombination_apply_single, one_smul]
    exact hU i
  refine ⟨⟨Matrix.of U, Matrix.of V, h₁, mul_eq_one_comm.1 h₁⟩, hU, fun U' hU' ↦ ?_⟩
  exact Units.ext (Matrix.ext fun i ↦ congr_fun (hv ((hU' i).trans (hU i).symm)))

end Fintype

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R} {m : ℤ}
  {a : ℕ} {v w : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- An invertible matrix carries a frame to a frame. -/
theorem IsFrame.changeFrame (hv : T.IsFrame c m v) (U : (Matrix (Fin a) (Fin a) R)ˣ) :
    T.IsFrame c m fun i ↦ ∑ j, T.baseSMul c ((U : Matrix (Fin a) (Fin a) R) i j) (v j) := by
  obtain ⟨hinj, hrange⟩ := T.isFrame_iff.1 hv
  obtain ⟨hinj', hrange'⟩ := Fintype.linearCombination_changeBasis hinj U
  exact T.isFrame_iff.2 ⟨hinj', hrange'.trans hrange⟩

/-- Two frames with equally many members differ by exactly one invertible matrix. -/
theorem IsFrame.existsUnique_changeFrame (hv : T.IsFrame c m v) (hw : T.IsFrame c m w) :
    ∃! U : (Matrix (Fin a) (Fin a) R)ˣ,
      ∀ i, ∑ j, T.baseSMul c ((U : Matrix (Fin a) (Fin a) R) i j) (v j) = w i := by
  obtain ⟨hvi, hvr⟩ := T.isFrame_iff.1 hv
  obtain ⟨hwi, hwr⟩ := T.isFrame_iff.1 hw
  exact Fintype.existsUnique_changeBasis hvi hwi (hvr.trans hwr.symm)

end ClassicalLanglands.BunG.TwoChartTorsor
