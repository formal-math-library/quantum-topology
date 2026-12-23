/-
First properties of maximal abelian coverings.
-/
import Canon.Topology.MaximalAbelianCovering
import Canon.Lemmas.EulerStructure.CellPath

/-!
# Maximal abelian coverings

* A maximal abelian covering is a covering map onto a path-connected space; the group `H₁(X)`
  acts freely, and its orbits are the fibres.
* A loop of the total space projects to a null-homologous loop, the lift of a loop of the base
  ends at the translate of its starting point by the homology class of the loop, and every
  homology class of the base is the class of a loop.
* The action is determined by the map: two actions for which one map is a maximal abelian
  covering coincide.

## Main results

* `IsMaximalAbelianCovering.isCoveringMap`, `IsMaximalAbelianCovering.surjective`: a maximal
  abelian covering is a covering map onto the base.
* `IsMaximalAbelianCovering.vadd_eq_of_loop`: the holonomy of a loop is its homology class.
* `IsMaximalAbelianCovering.addAction_eq`: the action is determined by the map.
-/

namespace IsMaximalAbelianCovering

universe u

open CategoryTheory AlgebraicTopology

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- A maximal abelian covering is a covering map. -/
theorem isCoveringMap (h : IsMaximalAbelianCovering p) : IsCoveringMap p :=
  h.1.isCoveringMap

/-- A maximal abelian covering is onto. -/
theorem surjective (h : IsMaximalAbelianCovering p) : Function.Surjective p :=
  h.1.surjective

/-- The translations by homology classes are covering transformations. -/
theorem apply_vadd (h : IsMaximalAbelianCovering p)
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (x : E) : p (c +ᵥ x) = p x :=
  h.1.map_vadd c

/-- Two points of the total space over the same point differ by the translation by a homology
class. -/
theorem exists_vadd_eq (h : IsMaximalAbelianCovering p) {x y : E} (hxy : p x = p y) :
    ∃ c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), c +ᵥ x = y :=
  AddAction.mem_orbit_iff.1 (h.1.apply_eq_iff_mem_orbit.1 hxy.symm)

/-- The group `H₁(X)` acts freely on the total space. -/
theorem eq_zero_of_vadd_eq (h : IsMaximalAbelianCovering p)
    {c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)} {x : E} (hc : c +ᵥ x = x) : c = 0 := by
  have := h.1.isCancelVAdd
  exact IsCancelVAdd.right_cancel c 0 x (by rw [hc, zero_vadd])

/-- The base of a maximal abelian covering is path connected. -/
theorem pathConnectedSpace_base (h : IsMaximalAbelianCovering p) : PathConnectedSpace X := by
  have := h.2.1
  exact h.surjective.pathConnectedSpace p.continuous

/-- A loop of the total space projects to a null-homologous loop of the base. -/
theorem exists_cycles_of_loop (h : IsMaximalAbelianCovering p)
    (σ : C(stdSimplex ℝ (Fin 2), E))
    (hσ : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0)) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          simplexChain (p.comp σ) ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = 0 :=
  h.2.2 σ 0 (by rw [zero_vadd, hσ])

/-- The lift of a loop of the base ends at the translate of its starting point by the homology
class of the loop. -/
theorem vadd_eq_of_loop (h : IsMaximalAbelianCovering p) (σ : C(stdSimplex ℝ (Fin 2), E))
    (hσ : p (σ (stdSimplex.vertex 1)) = p (σ (stdSimplex.vertex 0)))
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          simplexChain (p.comp σ))
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = c) :
    c +ᵥ σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) := by
  obtain ⟨d, hd⟩ := h.exists_vadd_eq hσ.symm
  obtain ⟨z', hz', hd'⟩ := h.2.2 σ d hd.symm
  rw [← hc, Torsion.iCycles_injective _ 1 (hz.trans hz'.symm), hd', hd]

/-- Every homology class of the base of a maximal abelian covering is the class of a loop: the
projection of a path from any given point of the total space to its translate. -/
theorem exists_loop (h : IsMaximalAbelianCovering p)
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (x : E) :
    ∃ σ : C(stdSimplex ℝ (Fin 2), E), σ (stdSimplex.vertex 0) = x ∧
      σ (stdSimplex.vertex 1) = c +ᵥ x ∧
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          simplexChain (p.comp σ) ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = c := by
  have := h.2.1
  have hU : PathConnectedSpace (Set.univ : Set E) :=
    isPathConnected_iff_pathConnectedSpace.1 (pathConnectedSpace_iff_univ.1 inferInstance)
  obtain ⟨σ, -, h0, h1⟩ := exists_simplex_joining (Set.univ : Set E) (Set.mem_univ x)
    (Set.mem_univ (c +ᵥ x))
  exact ⟨σ, h0, h1, h.2.2 σ c (by rw [h0, h1])⟩

/-- An injective maximal abelian covering exists only when the first homology of the base
vanishes. -/
theorem subsingleton_of_injective (h : IsMaximalAbelianCovering p)
    (hp : Function.Injective p) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) := by
  have := h.2.1
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  refine ⟨fun c d => ?_⟩
  have hc : c = 0 := h.eq_zero_of_vadd_eq (hp (h.apply_vadd c x))
  have hd : d = 0 := h.eq_zero_of_vadd_eq (hp (h.apply_vadd d x))
  rw [hc, hd]

end General

section Uniqueness

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)}

/-- The action of `H₁(X)` is determined by the map: two actions for which the same map is a
maximal abelian covering coincide. -/
theorem addAction_eq
    (a₁ a₂ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E)
    (h₁ : @IsMaximalAbelianCovering E X _ _ a₁ p)
    (h₂ : @IsMaximalAbelianCovering E X _ _ a₂ p) : a₁ = a₂ := by
  refine AddAction.ext (funext fun c => funext fun x => ?_)
  obtain ⟨σ, h0, h1, z, hz, hzc⟩ := @exists_loop E X _ _ a₁ p h₁ c x
  have hloop : p (σ (stdSimplex.vertex 1)) = p (σ (stdSimplex.vertex 0)) := by
    rw [h0, h1]
    exact @apply_vadd E X _ _ a₁ p h₁ c x
  have h3 := @vadd_eq_of_loop E X _ _ a₂ p h₂ σ hloop z hz c hzc
  rw [h0, h1] at h3
  exact h3.symm

end Uniqueness

end IsMaximalAbelianCovering
