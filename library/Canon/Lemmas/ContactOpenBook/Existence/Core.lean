/-
A supporting open book from a complex function turned by a Reeb field.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge

/-!
# Alternating forms as linear and bilinear maps

* `ContactOpenBook.exists_linear_bilinear`: an alternating one-form and two-form as linear and
  bilinear maps.
-/

open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace
open Set Function Filter Module

noncomputable section

namespace ContactOpenBook

/-- An alternating one-form and two-form as linear and bilinear maps. -/
theorem exists_linear_bilinear {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (a : V [⋀^Fin 1]→L[ℝ] ℝ) (D : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ (A : V →ₗ[ℝ] ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ v, a ![v] = A v) ∧
      (∀ u v, D ![u, v] = B u v) ∧ ∀ u v, B v u = -B u v := by
  have hsw : ∀ u v, D ![v, u] = -D ![u, v] := fun u v => by
    have h := D.toAlternatingMap.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
    rwa [show ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] by
      funext i; fin_cases i <;> rfl] at h
  have hadd : ∀ u u' v, D ![u + u', v] = D ![u, v] + D ![u', v] := fun u u' v =>
    D.vecCons_add ![v] u u'
  have hsmul : ∀ (c : ℝ) u v, D ![c • u, v] = c * D ![u, v] := fun c u v =>
    D.vecCons_smul ![v] c u
  refine ⟨⟨⟨fun v => a ![v], fun u u' => a.vecCons_add ![] u u'⟩,
      fun c u => a.vecCons_smul ![] c u⟩,
    LinearMap.mk₂ ℝ (fun u v => D ![u, v]) hadd hsmul (fun u v v' => ?_) (fun c u v => ?_),
    fun _ => rfl, fun _ _ => rfl, fun u v => hsw u v⟩
  · rw [hsw, hadd, hsw, hsw u v']
    ring
  · rw [hsw, hsmul, hsw]
    simp

end ContactOpenBook
