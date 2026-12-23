import Canon.AlgebraicTopology.Quasicategory.Operad.Correspondence
import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule


namespace SimplexCategory

open CategoryTheory

def TensObj.toTens {k : ℕ} (X : TensObj k) : Tens :=
  ⟨X.n, k, X.cMinus, X.cPlus, X.le, X.le_succ⟩

def TensObj.equivFiber (k : ℕ) : TensObj k ≃ {x : Tens // x.k = k} where
  toFun X := ⟨X.toTens, rfl⟩
  invFun x := by
    obtain ⟨⟨n, k', lo, hi, h₁, h₂⟩, rfl⟩ := x
    exact ⟨n, lo, hi, h₁, h₂⟩
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨⟨n, k', lo, hi, h₁, h₂⟩, rfl⟩ := x
    rfl

end SimplexCategory
