/-
Turaev's correspondence carries the action on combinatorial Euler structures to translates.
-/
import Canon.Lemmas.EulerStructure.Bijection.Basic
import Canon.Lemmas.EulerStructure.Bijection.TwistDifference
import Canon.Lemmas.EulerStructure.Correspondence.Unique
import Canon.Lemmas.EulerStructure.DifferenceClass.ArcChain
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Equivariance of Turaev's correspondence

On a compact triangulated three-manifold, with or without boundary, the translate of a smooth Euler
structure by a class of first homology corresponds to the translate of the combinatorial one.

## Main results

* `SmoothEulerStructure.IsTranslate.exists_differ`: translates differ by the class.
* `SmoothEulerStructure.IsTranslate.eq_vadd`: combinatorial structures of a translate.
* `SmoothEulerStructure.IsTranslate.isCanonical`: translates correspond to translates.
-/

universe u

open Set AlgebraicTopology VectorFieldTrace Topology Topology.CWComplex Manifold3.ZeroSurgery
open scoped Manifold ContDiff

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {s t : SmoothEulerStructure I M}

/-- A smooth Euler structure and its translate have representatives which differ by the class. -/
theorem IsTranslate.exists_differ [T2Space M] (hst : IsTranslate h s t) :
    ∃ (z : (intChains M).cycles 1) (u v : ∀ x : M, TangentSpace I x)
      (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v),
      mk u hu = s ∧ mk v hv = t ∧ ((intChains M).homologyπ 1).hom z = h ∧
        Differ v u (((intChains M).iCycles 1).hom z) := by
  obtain ⟨V, l, u, v, hu, hv, hV, hl, rfl, hon, hoff, rfl, rfl⟩ := hst
  have hl' : coreArc hV 0 (2 * Real.pi) = l := ContinuousMap.ext fun x => by
    rw [hl]
    simp [coreArc]
  have hc : IsCycle ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 l) := by
    refine (isCycle_succ_iff ℤ 0 _).2 ?_
    rw [singularChainComplexB.ofSimplex_int, ← hl']
    refine (d_simplexChain_one _).trans ?_
    rw [coreArc_vertex_zero, coreArc_vertex_one, sub_eq_zero]
    have := apply_add_int_mul hV 0 1
    rw [Int.cast_one, one_mul, zero_add] at this
    rw [this]
  refine ⟨_, u, v, hu, hv, rfl, rfl, (cycleClass_of_isCycle ℤ 1 _ hc).symm, ?_⟩
  rw [iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc, singularChainComplexB.ofSimplex_int, ← hl']
  refine differ_of_twist hV hu hv (fun p hp => ?_) hoff
  rw [twistCoords_eq]
  exact hon p.1 p.2 hp

/-- A manifold with translates has dimension three. -/
theorem IsTranslate.finrank_eq (hst : IsTranslate h s t) : Module.finrank ℝ E = 3 := by
  obtain ⟨V, -, -, -, -, -, hV, -⟩ := hst
  rw [← (show (ℝ × ℂ) ≃L[ℝ] E from
    (hV.1 0).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq]
  simp

variable {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : CWComplex.Finite (univ : Set M)] {e e' : EulerStructure M}

/-- **Translates correspond to translates.** -/
theorem IsTranslate.eq_vadd {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y})
    (hst : IsTranslate h s t) (hs : IsCanonical I T e s) (ht : IsCanonical I T e' t) :
    e' = h +ᵥ e := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  have : FiniteDimensional ℝ E := .of_finrank_pos (hst.finrank_eq ▸ three_pos)
  obtain ⟨z, u, v, hu, hv, rfl, rfl, rfl, hd⟩ := hst.exists_differ
  obtain ⟨ξ', ξ, rfl, rfl, hp, hd'⟩ := ht.exists_differ hI hs
  exact EulerStructure.mk_eq_vadd_mk hp z ((hd' v u hv hu rfl rfl).sub_mem hd)

/-- The translate of a smooth Euler structure corresponds to the translate of a combinatorial one to
which the structure corresponds. -/
theorem IsTranslate.isCanonical {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y})
    (hst : IsTranslate h s t) (hs : IsCanonical I T e s) : IsCanonical I T (h +ᵥ e) t := by
  obtain ⟨hT, hcell, hface, -⟩ := id hs
  obtain ⟨e', ht⟩ := exists_isCanonical_left (by have := hst.finrank_eq; omega) hI hT hcell hface t
  exact hst.eq_vadd hI hs ht ▸ ht

end SmoothEulerStructure
