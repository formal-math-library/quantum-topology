import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareCalculus

/-!
# The chain presenting an adjoint

The edges `B ⊗ c₁`, `B ⊗ σM ⊗ A` and `e₁ ⊗ A` of a partner `σM` and companions at its two ends
are the edges of a chain, in any calculus of squares.

## Main results

* `HigherCat.PointedMorita.SquareCalculus.exists_adjointChain`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.SquareCalculus

open SquareData

variable {C : SquareCalculus.{u}}

/-- The three edges presenting an adjoint are the edges of a chain. -/
theorem exists_adjointChain {A B σA σB : C.Ob 0} {c₁ e₁ σM : C.Ob 1}
    (hc : C.res (vtx ![1]) c₁ = C.ten σA A) (he : C.res (vtx ![0]) e₁ = C.ten B σB)
    (σM₀ : C.res (vtx ![0]) σM = σA) (σM₁ : C.res (vtx ![1]) σM = σB) :
    ∃ R : C.Ob 3, C.res (vtx ![0, 1]) R = C.ten (C.deg 1 B) c₁ ∧
      C.res (vtx ![1, 2]) R = C.ten (C.deg 1 B) (C.ten σM (C.deg 1 A)) ∧
      C.res (vtx ![2, 3]) R = C.ten e₁ (C.deg 1 A) := by
  have c₂ : IsCover (n := 2) (vtx (m := 1) ![0, 1]) (vtx (m := 1) ![1, 2])
      (vtx (m := 0) ![1]) (vtx (m := 0) ![0]) := by
    have h := IsCover.interval 1 0 1
    convert h using 1 <;> decide
  have c₃ : IsCover (n := 3) (vtx (m := 2) ![0, 1, 2]) (vtx (m := 1) ![2, 3])
      (vtx (m := 0) ![2]) (vtx (m := 0) ![0]) := by
    have h := IsCover.interval 2 0 1
    convert h using 1 <;> decide
  obtain ⟨z, z₁, z₂⟩ := C.exists_glue c₂ (C.ten (C.deg 1 B) c₁)
    (C.ten (C.deg 1 B) (C.ten σM (C.deg 1 A))) (by
      simp only [C.res_ten, C.res_deg, C.deg_zero, hc, σM₀])
  obtain ⟨R, r₁, r₂⟩ := C.exists_glue c₃ z (C.ten e₁ (C.deg 1 A)) (by
    have h : C.res (vtx ![2]) z = C.res (vtx ![1]) (C.res (vtx ![1, 2]) z) := by
      rw [C.res_res]
      exact congrArg (C.res · z) (by decide)
    rw [h, z₂]
    simp only [C.res_ten, C.res_deg, C.deg_zero, he, σM₁, C.ten_assoc])
  refine ⟨R, ?_, ?_, r₂⟩
  · rw [← z₁, ← r₁, C.res_res]
    exact congrArg (C.res · R) (by decide)
  · rw [← z₂, ← r₁, C.res_res]
    exact congrArg (C.res · R) (by decide)

end HigherCat.PointedMorita.SquareCalculus
