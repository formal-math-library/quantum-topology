/-
The extension of a trace to matrices and the invariance of Euler characteristics.
-/
import Canon.BarNatan.EulerCharacteristic
import Canon.Lemmas.BarNatan.TraceEulerKom
import Canon.Lemmas.BarNatan.TraceMatExt

/-!
# Extended traces and their Euler characteristics

* `CategoryTheory.Preadditive.Trace.eq_mat_iff`: the extension of a trace on `C` to `Mat_ C` is the
  one trace on `Mat_ C` that restricts to it.
* `CategoryTheory.Preadditive.Trace.eulerCharacteristic_congr`: homotopy equivalent complexes have
  the same Euler characteristic.
-/

namespace CategoryTheory.Preadditive.Trace

variable {C : Type*} [Category* C] [Preadditive C] {A : Type*} [AddCommGroup A] (τ : Trace C A)

/-- **The extension is the only one**: a trace on the formal direct sums is the extension of `τ`
exactly when it takes the value of `τ` on every matrix with one entry. -/
theorem eq_mat_iff {σ : Trace (Mat_ C) A} : σ = τ.mat ↔ ∀ (X : C) (f : X ⟶ X),
    σ.toFun ((Mat_.embedding C).obj X) ((Mat_.embedding C).map f) = τ.toFun X f := by
  have h (X : C) (f : X ⟶ X) :
      τ.mat.toFun ((Mat_.embedding C).obj X) ((Mat_.embedding C).map f) = τ.toFun X f :=
    Fintype.sum_unique (ι := PUnit) fun _ => τ.toFun X f
  exact ⟨by rintro rfl; exact h, fun hσ => mat_ext _ _ fun X f => (hσ X f).trans (h X f).symm⟩

/-- Homotopy equivalent formal complexes have the same Euler characteristic. -/
theorem eulerCharacteristic_congr {K L : BarNatan.Kom C} (h : K.HomotopyEquivalent L) :
    τ.eulerCharacteristic K = τ.eulerCharacteristic L :=
  BarNatan.Kom.HomotopyEquivalent.traceEulerChar_eq τ.toFun τ.comp_comm h

end CategoryTheory.Preadditive.Trace
