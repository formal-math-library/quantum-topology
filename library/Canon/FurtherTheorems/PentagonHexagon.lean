/-
Formal series in two noncommuting letters over an extension field, and the coefficient of XY.
-/
import Canon.Associator.Drinfeld
import Canon.KashiwaraVergne.Ass

/-!
# Series in two noncommuting letters over an extension field

A formal series in two noncommuting letters over a field `k` is also a series over every field `K`
that contains `k`.  Furusho's theorem takes a series over `k` and finds a constant in the algebraic
closure of `k`, so that the hexagon equations, in which both occur, are equations over the
algebraic closure.

## Main definitions

* `FurtherTheorems.PentagonHexagon.extendScalars K φ`: the series `φ` over `k`, read as a series
  over `K`.
* `FurtherTheorems.PentagonHexagon.c₂ φ`: the coefficient of `XY` in a series in two letters.
-/

namespace FurtherTheorems.PentagonHexagon

variable {k : Type*} [Field k]

/-- The value of a homogeneous polynomial over `k` at two of the letters over `K` is homogeneous of
the same degree. -/
theorem lift_ι_mem_gradedPart (K : Type*) [Field K] [Algebra k K] (i j : Fin 2) {d : ℕ}
    {a : FreeAlgebra k (Fin 2)} (ha : a ∈ FreeAlgebra.gradedPart k (Fin 2) d) :
    FreeAlgebra.lift k ![FreeAlgebra.ι K i, FreeAlgebra.ι K j] a ∈
      FreeAlgebra.gradedPart K (Fin 2) d := by
  unfold FreeAlgebra.gradedPart at ha ⊢
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k K (FreeAlgebra K (Fin 2)), pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y i hx hy ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | mem_mul m hm i x hx ih =>
    rw [map_mul, pow_succ']
    refine Submodule.mul_mem_mul ?_ ih
    induction hm using Submodule.span_induction with
    | mem m h =>
      obtain ⟨x, rfl⟩ := h
      rw [FreeAlgebra.lift_ι_apply]
      fin_cases x <;> exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [map_smul, ← algebraMap_smul K r]
      exact Submodule.smul_mem _ _ ha

/-- A formal series `φ(X, Y)` in two noncommuting letters over a field `k`, read as a series over an
extension field `K`: its value at the letters `X` and `Y` over `K`.  Every word keeps its
coefficient, which is now an element of `K`.

See more: standard textbooks -/
noncomputable def extendScalars (K : Type*) [Field K] [Algebra k K] (φ : KV.Ass k (Fin 2)) :
    KV.Ass K (Fin 2) :=
  ⟨Associator.eval φ (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1), fun d => by
    rw [Associator.eval, PowerSeries.coeff_map]
    exact lift_ι_mem_gradedPart K _ _ (φ.2 d)⟩

/-- The coefficient `c₂(φ)` of the word `XY` in a formal series `φ` in two noncommuting letters
`X` and `Y`.

See more: furusho-pentagon-hexagon-equations p.1 -/
noncomputable def c₂ (φ : KV.Ass k (Fin 2)) : k :=
  KV.Ass.coeff [0, 1] φ

end FurtherTheorems.PentagonHexagon
