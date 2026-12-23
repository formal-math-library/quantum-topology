/-
The first homology of the circle with coefficients in a ring.
-/
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# The first homology of the circle with coefficients in a ring

## Main definitions and results

* `AlgebraicTopology.simplexLoop`
* `AlgebraicTopology.isCycle_ofSimplex_one`
* `AlgebraicTopology.cycleClass_ofSimplex_one`
* `UnitAddCircle.homologyOneEquivOfRing`
* `UnitAddCircle.homologyOneEquivOfRing_cycleClass`
-/

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X]

/-- The chain of a singular `1`-simplex with equal end points is a cycle. -/
theorem isCycle_ofSimplex_one (s : C(stdSimplex ℝ (Fin 2), X))
    (hs : s (stdSimplex.vertex 1) = s (stdSimplex.vertex 0)) :
    IsCycle R (singularChainComplexB R X) 1 (singularChainComplexB.ofSimplex R 1 s) := by
  rw [isCycle_succ_iff, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two]
  have h0 : s.comp (stdFace 0) = s.comp (stdFace 1) := by
    ext x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stdFace_zero_apply,
      stdFace_zero_apply]
    exact hs
  rw [h0]
  simp

/-- The loop traced by a singular `1`-simplex with equal end points. -/
noncomputable def simplexLoop (s : C(stdSimplex ℝ (Fin 2), X))
    (hs : s (stdSimplex.vertex 1) = s (stdSimplex.vertex 0)) :
    Path (s (stdSimplex.vertex 0)) (s (stdSimplex.vertex 0)) where
  toFun t := s (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := s.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by rw [Hurewicz.homeo_symm_zero]
  target' := by rw [Hurewicz.homeo_symm_one, hs]

/-- The homology class of the chain of a singular `1`-simplex with equal end points is the
homology class of the loop that it traces. -/
theorem cycleClass_ofSimplex_one (s : C(stdSimplex ℝ (Fin 2), X))
    (hs : s (stdSimplex.vertex 1) = s (stdSimplex.vertex 0)) :
    cycleClass R (singularChainComplexB R X) 1 (singularChainComplexB.ofSimplex R 1 s) =
      Hurewicz.loopClass (coeffEquiv.{0} R) (s (stdSimplex.vertex 0)) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (simplexLoop s hs)))) := by
  have hc := isCycle_ofSimplex_one R s hs
  apply (ModuleCat.mono_iff_injective ((Hurewicz.chains X
    (ModuleCat.of R (ULift.{0} R))).homologyι 1)).1 inferInstance
  rw [Hurewicz.homologyι_loopClass_mk, cycleClass_of_isCycle R 1 _ hc]
  have h1 := congrArg (fun f => f.hom
    (((singularChainComplexB R X).sc 1).moduleCatCyclesIso.inv.hom
      ⟨singularChainComplexB.ofSimplex R 1 s, hc⟩))
    ((Hurewicz.chains X (ModuleCat.of R (ULift.{0} R))).homology_π_ι 1)
  refine h1.trans ?_
  have h2 := iCycles_moduleCatCyclesIso_inv R 1 _ hc
  have h3 : Hurewicz.pathSimplex (simplexLoop s hs) = Hurewicz.mapSimplex 1 s := by
    unfold Hurewicz.pathSimplex
    congr 1
    ext z
    show s (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval z)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [h3]
  exact congrArg ((Hurewicz.chains X (ModuleCat.of R (ULift.{0} R))).pOpcycles 1).hom h2

end AlgebraicTopology

namespace UnitAddCircle

attribute [local instance] cwComplex

variable (R : Type v) [CommRing R]

/-- The identification of the first singular homology of the circle, with coefficients in a
commutative ring `R`, with `R`: the class of a loop corresponds to its winding number. -/
noncomputable def homologyOneEquivOfRing :
    (singularChainComplexB R UnitAddCircle).homology 1 ≃ₗ[R] R :=
  Hurewicz.addCircleHomologyOneEquiv (coeffEquiv.{0} R) 1

/-- The projection to the circle of a path in the line from `a` to `a + k`, `k` an integer, is
a cycle whose homology class corresponds to `k`. -/
theorem homologyOneEquivOfRing_cycleClass (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ)
    (h : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k) :
    homologyOneEquivOfRing R (cycleClass R (singularChainComplexB R UnitAddCircle) 1
      (singularChainComplexB.ofSimplex R 1 (coeMap.comp σ))) = (k : R) := by
  have hs : (coeMap.comp σ) (stdSimplex.vertex 1) = (coeMap.comp σ) (stdSimplex.vertex 0) := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h, coeMap_add_intCast]
  rw [cycleClass_ofSimplex_one R _ hs]
  refine (Hurewicz.addCircleHomologyOneEquiv_loopClass (coeffEquiv.{0} R) 1 _ _).trans ?_
  have h2 : AddCircle.fundamentalGroupEquiv 1 ((coeMap.comp σ) (stdSimplex.vertex 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (simplexLoop (coeMap.comp σ) hs))) =
      Multiplicative.ofAdd k := by
    refine (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1 (simplexLoop (coeMap.comp σ) hs)
      ⟨fun t => σ (stdSimplexHomeomorphUnitInterval.symm t),
        σ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous⟩ (fun t => rfl) k).2 ?_
    show σ (stdSimplexHomeomorphUnitInterval.symm 1) =
      σ (stdSimplexHomeomorphUnitInterval.symm 0) + (k : ℝ) * 1
    rw [Hurewicz.homeo_symm_zero, Hurewicz.homeo_symm_one, h, mul_one]
  rw [h2]
  rfl

end UnitAddCircle
