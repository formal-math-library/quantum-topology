/-
Multidegrees as eigenvalues of degree cylinders.
-/
import Canon.CGP.GradedStateSpace
import Canon.Lemmas.CGP.DegreeCylinder
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.CGP.StateMapComp

/-!
# Multidegrees and degree cylinders

The map that a degree cylinder of a class `φ` induces on the vector space of a decorated surface
takes the vector of a cobordism to that of its degree shift by `φ`.  So the vectors of a multidegree
are those on which every degree cylinder acts by the scalar that the multidegree prescribes.

## Main results

* `CGP.DecoratedCobordism.IsDegreeCylinder.isStateMap_iff`: the map of a degree cylinder.
* `CGP.mem_multidegreePart_iff_isStateMap`: multidegrees as common eigenvalues of these maps.
-/

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S : DecoratedSurface r}

/-- **The map of a degree cylinder** of the class `φ` is the degree shift by `φ`. -/
theorem DecoratedCobordism.IsDegreeCylinder.isStateMap_iff {C : DecoratedCobordism S S}
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hC : C.IsDegreeCylinder φ)
    {g : StateSpace r S →ₗ[ℂ] StateSpace r S} :
    IsStateMap C g ↔ g = StateSpace.degreeMap S φ := by
  have h : IsStateMap C (StateSpace.degreeMap S φ) := by
    obtain ⟨C₀, h₀, hglue⟩ := DecoratedCobordism.exists_isDegreeCylinder_isGluing S φ
    refine IsStateMap.of_isDiffeomorphic (fun E _ W X hX => ?_) (h₀.isDiffeomorphic hC)
    exact (congrArg Submodule.Quotient.mk Finsupp.mapDomain_single).trans
      ((hglue E W).isDiffeomorphic hX).mk_eq_mk
  exact ⟨fun hg => (existsUnique_isStateMap C).unique hg h, fun hg => hg ▸ h⟩

/-- **The vectors of the multidegree `k`** are those on which the degree cylinder of every class `φ`
acts by the scalar `q ^ (-2 r' φ(k))`. -/
theorem mem_multidegreePart_iff_isStateMap {k : Fin S.numComponentsB → ℤ} {v : StateSpace r S} :
    v ∈ multidegreePart S k ↔ ∀ (φ : Fin S.numComponentsB → ℂ) (C : DecoratedCobordism S S)
      (g : StateSpace r S →ₗ[ℂ] StateSpace r S), C.IsDegreeCylinder (fun i => φ i) →
        IsStateMap C g → g v = multidegreeScalar r k φ • v := by
  simp only [multidegreePart, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  refine forall_congr' fun φ => ⟨fun h C g hC hg => ?_, fun h => ?_⟩
  · rw [hC.isStateMap_iff.1 hg, h]
  · obtain ⟨C, hC, -⟩ := DecoratedCobordism.exists_isDegreeCylinder_isGluing S fun i => φ i
    exact h C _ hC (hC.isStateMap_iff.2 rfl)

end CGP
