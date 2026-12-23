/-
A submodule with all the generators is everything.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LabelledMatrices
import Mathlib.RingTheory.OrzechProperty

/-!
# A submodule with all the generators is everything

## Main results

* `FloerAnalysis.Surgery.Plus.Generates`: operators generate generators from others.
-/

open scoped Manifold ContDiff Matrix
open Function HeegaardFloer HeegaardFloer.CurveFamily Set
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Weighted

noncomputable section

namespace FloerAnalysis.Surgery.Plus

section Generates

variable {R : Type*} [CommRing R] {G : Type*} [Fintype G] [DecidableEq G] {ι : Type*}

/-- Every submodule that holds the generators of `s` and is invariant under the operators holds
those of `t`. -/
def Generates (E : ι → Matrix G G R) (s t : Set G) : Prop :=
  ∀ p : Submodule R (G → R), (∀ x ∈ s, Pi.single x 1 ∈ p) →
    (∀ i, ∀ v ∈ p, v ᵥ* E i ∈ p) → ∀ y ∈ t, Pi.single y 1 ∈ p

/-- A submodule with all the generators is everything. -/
theorem eq_top_of_single_mem {p : Submodule R (G → R)}
    (h : ∀ y, Pi.single y 1 ∈ p) : p = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  rw [show v = ∑ y, v y • Pi.single (M := fun _ => R) y 1 by
    ext z; simp [Finset.sum_apply, Pi.single_apply]]
  exact p.sum_mem fun y _ => p.smul_mem _ (h y)

/-- A differential that commutes with the operators and kills the tops is zero. -/
theorem Generates.eq_zero {E : ι → Matrix G G R} {s : Set G} (h : Generates E s univ)
    {D : Matrix G G R} (hD : ∀ i, D * E i = E i * D) (hs : ∀ x ∈ s, ∀ y, D x y = 0) (x y : G) :
    D x y = 0 := by
  have := h (LinearMap.ker D.vecMulLinear) (fun x hx => ?_) (fun i v hv => ?_) x (mem_univ x)
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul] at this
    exact congrFun this y
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    exact funext (hs x hx)
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv ⊢
    rw [Matrix.vecMul_vecMul, ← hD i, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]

end Generates

end FloerAnalysis.Surgery.Plus
