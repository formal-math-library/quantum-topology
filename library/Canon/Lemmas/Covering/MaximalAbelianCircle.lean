/-
Lemmas only: lifts of closed curves to a maximal abelian covering.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.Covering.MaximalAbelianBasic

/-!
# Lifts of closed curves to a maximal abelian covering

The lift of a closed curve to a maximal abelian covering ends at the translate of its start by
the class of the curve: the monodromies in the gluing formulas for torsions are classes.

* `IsMaximalAbelianCovering.exists_lift_circle`: the lift of a closed curve.
-/

open CategoryTheory Set AlgebraicTopology Topology MulAction SingularHomology

namespace IsMaximalAbelianCovering

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction (integralH1 X) E]
  {p : C(E, X)}

/-- The lift of a closed curve ends at the translate of its start by the class of the curve. -/
theorem exists_lift_circle (hp : IsMaximalAbelianCovering p) (γ : C(Circle, X)) :
    ∃ L : C(ℝ, E), (∀ x, p (L x) = γ (Circle.exp (2 * Real.pi * x))) ∧
      L 1 = integralH1.map γ integralH1.circleGenerator +ᵥ L 0 := by
  obtain ⟨e₀, he₀⟩ := hp.surjective (γ (Circle.exp (2 * Real.pi * 0)))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨fun x => γ (Circle.exp (2 * Real.pi * x)), by fun_prop⟩ : C(ℝ, X)) 0 e₀ he₀
  replace hL : ∀ x, p (L x) = γ (Circle.exp (2 * Real.pi * x)) := congrFun hL
  refine ⟨L, hL, ?_⟩
  obtain ⟨d, hd⟩ := hp.exists_vadd_eq (show p (L 0) = p (L 1) by simp [hL])
  let σ : C(stdSimplex ℝ (Fin 2), E) :=
    L.comp ⟨fun s => s 1, (continuous_apply 1).comp continuous_subtype_val⟩
  obtain ⟨z, hz, hzd⟩ := hp.2.2 σ d (by simpa [σ] using hd.symm)
  rw [← integralH1.chainClass_circleSimplex]
  unfold Knot.IsZeroSurgeryOfLift.chainClass
  have hchain : (singularChainLinearEquivFinsupp ℤ X 1).symm
      (Finsupp.single (Knot.IsZeroSurgeryOfLift.circleSimplex γ) 1) = simplexChain (p.comp σ) := by
    rw [LinearEquiv.symm_apply_eq, simplexChain_eq_singularSimplexChain,
      singularChainLinearEquivFinsupp_singularSimplexChain]
    congr 1
    refine (TopCat.toSSetObjEquiv _ _).injective ?_
    rw [Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun s => (hL _).symm
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) 1 (simplexChain (p.comp σ)) := by
    rw [← hz]
    exact congrArg (fun f => f.hom z)
      ((singularChainComplexB ℤ X).iCycles_d 1 ((ComplexShape.down ℕ).next 1))
  rw [hchain, cycleClass_of_isCycle ℤ 1 _ hcyc,
    Torsion.iCycles_injective (singularChainComplexB ℤ X) 1
      ((iCycles_moduleCatCyclesIso_inv ℤ 1 _ hcyc).trans hz.symm)]
  exact hd.symm.trans (congrArg (· +ᵥ L 0) hzd.symm)

end IsMaximalAbelianCovering
