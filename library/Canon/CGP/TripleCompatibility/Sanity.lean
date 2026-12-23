/-
Tests for compatible triples, in the form of the graded pieces of the weight modules.
-/
import Canon.CGP.TripleCompatibility
import Canon.Lemmas.RibbonGraph.RoundSphere
import Canon.Lemmas.RibbonGraph.TwoColours
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.QuantumGroup.TypicalDegree

/-!
# Tests for `CGP.IsCompatibleTriple`

* The notion is that of `CGP.IsCompatible`, with the graded pieces written out: every weight of
  the colour of an edge lies in the class that the cohomology class takes on the meridians of
  the edge.
* The example is the unknot of the 3-sphere coloured by the module `V_α`: the round annulus
  `RibbonGraphB.roundGraph (typicalModule r α) d`, directed counterclockwise when `d = true` and
  clockwise when `d = false`.  The first cohomology of its complement with coefficients in
  `ℂ/2ℤ` is `ℂ/2ℤ`: the class `RibbonGraphB.roundClass _ d _ a` takes the value `a` on a loop
  that winds once around the unknot in the counterclockwise sense.  With this class the unknot
  is a compatible triple exactly when `±a` is the degree `α + r - 1` of `V_α`.
* A graph without edges is compatible with every class; a graph with an edge whose colour has
  weights in two classes is compatible with none; the class of a compatible triple is determined
  on the meridians.
-/

namespace CGP.TripleCompatibilitySanity

universe u

open CategoryTheory MonoidalCategory RibbonGraphB QuantumGroup UnrolledSl2 AlgebraicTopology
open scoped Manifold ContDiff

/-! ### The unknot of the 3-sphere coloured by `V_α` -/

/-- Value. The unknot of the 3-sphere coloured by `V_α`, with the class taking the value `a` on a
loop winding once counterclockwise around it, is a compatible triple exactly when `a`, for the
unknot directed counterclockwise, or `-a`, for the unknot directed clockwise, is the class of
`α + r - 1` modulo `2ℤ`, the degree of `V_α`. -/
theorem isCompatibleTriple_roundGraph_typicalModule_iff (r : ℕ) [NeZero r] (α : ℂ) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsCompatibleTriple r (roundGraph (typicalModule r α) d)
        (roundClass (typicalModule r α) d _ a) ↔
      (if d then (1 : ℤ) else -1) • a =
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := exists_isMeridian_roundGraph (typicalModule r α) d
    have h1 := h _ _ μ (isEdge_roundGraph _ d) hμ
    rw [evalLoop_roundClass_of_isMeridian _ d a _ μ hμ] at h1
    exact (hasDegree_typicalModule_iff r α _).1 h1
  · intro h e X μ he hμ
    obtain ⟨rfl, rfl⟩ := (isEdge_roundGraph_iff _ d).1 he
    rw [evalLoop_roundClass_of_isMeridian _ d a _ μ hμ]
    exact (hasDegree_typicalModule_iff r α _).2 h

/-- Example. The unknot of the 3-sphere directed counterclockwise and coloured by `V_α`, with the
class taking the value `α + r - 1` modulo `2ℤ` on a loop winding once counterclockwise around it,
is a compatible triple. -/
theorem isCompatibleTriple_roundGraph_typicalModule (r : ℕ) [NeZero r] (α : ℂ) :
    IsCompatibleTriple r (roundGraph (typicalModule r α) true)
      (roundClass (typicalModule r α) true _
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :=
  (isCompatibleTriple_roundGraph_typicalModule_iff r α true _).2 (one_zsmul _)

/-- Example. For the unknot directed clockwise the class takes the opposite value on the same
loop: the meridian of an edge is oriented by the direction of the edge. -/
theorem isCompatibleTriple_roundGraph_typicalModule_reversed (r : ℕ) [NeZero r] (α : ℂ) :
    IsCompatibleTriple r (roundGraph (typicalModule r α) false)
      (roundClass (typicalModule r α) false _
        (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) :=
  (isCompatibleTriple_roundGraph_typicalModule_iff r α false _).2 (by simp)

/-- Non-example. At `r = 2` the unknot coloured by `V_α` with the zero class is not a compatible
triple unless `α` is an odd integer: the degree of `V_α` is the class of `α + 1`. -/
theorem not_isCompatibleTriple_roundGraph_zero (α : ℂ) (hα : ∀ k : ℤ, α ≠ 2 * k + 1) (d : Bool) :
    ¬ IsCompatibleTriple 2 (roundGraph (typicalModule 2 α) d)
      (roundClass (typicalModule 2 α) d _ 0) := by
  rw [isCompatibleTriple_roundGraph_typicalModule_iff, smul_zero]
  intro h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h.symm)
  refine hα (k - 1) ?_
  rw [zsmul_eq_mul] at hk
  push_cast at hk ⊢
  linear_combination -hk

/-- Non-example. The unknot directed counterclockwise and coloured by `V_α` is not compatible
with the class that suits the other direction, unless `α + r - 1` is an integer. -/
theorem not_isCompatibleTriple_roundGraph_wrong_direction (r : ℕ) [NeZero r] (α : ℂ)
    (hα : ∀ k : ℤ, α + r - 1 ≠ k) :
    ¬ IsCompatibleTriple r (roundGraph (typicalModule r α) true)
      (roundClass (typicalModule r α) true _
        (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) := by
  rw [isCompatibleTriple_roundGraph_typicalModule_iff]
  intro h
  rw [if_pos rfl, one_zsmul, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  refine hα k ?_
  rw [zsmul_eq_mul] at hk
  linear_combination (-1 / 2 : ℂ) * hk

/-! ### General graphs -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Link. A compatible triple in the form of the graded pieces is a compatible triple in the
sense of `CGP.IsCompatible`: the colour of every edge is homogeneous of the degree that the class
takes on the meridians of the edge. -/
theorem isCompatibleTriple_iff_isCompatible (r : ℕ) [NeZero r]
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsCompatibleTriple r T w ↔ IsCompatible r T w :=
  ⟨fun h e X he μ hμ => h e X μ he hμ, fun h e X μ he hμ => h e X he μ hμ⟩

/-- Property. A ribbon graph without edges is compatible with every class. -/
theorem isCompatibleTriple_of_strands_eq_empty (r : ℕ) [NeZero r]
    (T : InManifold (WeightModuleB r) o) (h : T.strands = ∅)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsCompatibleTriple r T w := by
  intro e X μ he hμ
  exact absurd he (InManifold.not_isEdge_of_strands_eq_empty h e X)

/-- Example. The empty ribbon graph of a manifold is compatible with every class. -/
theorem isCompatibleTriple_void (r : ℕ) [NeZero r]
    (w : singularCohomologyB ℤ ↥((InManifold.void o : InManifold (WeightModuleB r) o).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsCompatibleTriple r (InManifold.void o) w :=
  isCompatibleTriple_of_strands_eq_empty r _ rfl w

/-- Non-example. A ribbon graph with an edge whose colour has two weights in different classes
modulo `2ℤ` is compatible with no class: the colour of an edge of a compatible triple is
homogeneous. -/
theorem not_isCompatibleTriple_of_weights (r : ℕ) [NeZero r] (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (z : Σ x : M, TangentSpace I x × TangentSpace I x × WeightModuleB r) (hz : z ∈ T.strands)
    (lam lam' : ℂ) (hlam : Module.End.HasEigenvalue (z.2.2.2.obj.ρ UnrolledSl2.H) lam)
    (hlam' : Module.End.HasEigenvalue (z.2.2.2.obj.ρ UnrolledSl2.H) lam')
    (hne : (lam : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ lam') : ¬ IsCompatibleTriple r T w := by
  intro h
  obtain ⟨e, μ, -, he, hμ⟩ := T.exists_isMeridian_of_mem_strands hz
  exact hne ((h e _ μ he hμ lam hlam).trans (h e _ μ he hμ lam' hlam').symm)

/-- Property. Two classes compatible with the same graph take the same value on the meridians of
every edge with a nonzero colour: in a compatible triple the class is determined on the
meridians by the degrees of the colours. -/
theorem evalLoop_eq_of_isCompatibleTriple (r : ℕ) [NeZero r] (T : InManifold (WeightModuleB r) o)
    (w w' : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : IsCompatibleTriple r T w) (h' : IsCompatibleTriple r T w') (e : Set M)
    (X : WeightModuleB r) (he : T.IsEdge e X)
    (μ : C(Circle, ↥(T.support)ᶜ)) (hμ : T.IsMeridian e μ) (lam : ℂ)
    (hlam : Module.End.HasEigenvalue (X.obj.ρ UnrolledSl2.H) lam) :
    singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
      singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w' :=
  (h e X μ he hμ lam hlam).symm.trans (h' e X μ he hμ lam hlam)

/-- Property. In a compatible triple every edge has a meridian on which the class takes the
degree of the colour of the edge: the condition bears on every edge.  An edge is given by one of
its coloured points. -/
theorem exists_hasDegree_of_isCompatibleTriple (r : ℕ) [NeZero r]
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : IsCompatibleTriple r T w)
    (z : Σ x : M, TangentSpace I x × TangentSpace I x × WeightModuleB r) (hz : z ∈ T.strands) :
    ∃ (e : Set M) (μ : C(Circle, ↥(T.support)ᶜ)), z.1 ∈ e ∧ T.IsMeridian e μ ∧
      WeightModuleB.hasDegree r
        (singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w) z.2.2.2 := by
  obtain ⟨e, μ, hx, he, hμ⟩ := T.exists_isMeridian_of_mem_strands hz
  exact ⟨e, μ, hx, hμ, h e _ μ he hμ⟩

end General

/-- Example with two edges of different degrees. For odd `r` the unlink coloured by `V_α` and
`V_0` is a compatible triple with the class that takes the value `α + r - 1` around the first
circle and winds around that circle only: the colour of an edge is compared with the meridians
of that edge alone. -/
theorem isCompatibleTriple_twoColour_typicalModule (r : ℕ) [NeZero r] (hr : Odd r) (α : ℂ) :
    IsCompatibleTriple r (twoColourDrawing (typicalModule r α) (typicalModule r 0) true).graph
      (twoColourClass (typicalModule r α) (typicalModule r 0) true _
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  intro e Z μ he hμ
  obtain ⟨ρ, rfl, rfl⟩ :=
    (twoColourDrawing (typicalModule r α) (typicalModule r 0) true).isEdge_iff.1 he
  obtain rfl | rfl : ρ = (0 : Fin 2) ∨ ρ = (1 : Fin 2) :=
    (Fin.forall_fin_two (p := fun i => i = 0 ∨ i = 1)).2 ⟨Or.inl rfl, Or.inr rfl⟩ ρ
  · rw [evalLoop_twoColourClass_fst _ _ true _ hμ]
    exact (hasDegree_typicalModule_iff r α _).2 (one_zsmul _)
  · rw [evalLoop_twoColourClass_snd _ _ true _ hμ]
    exact hasDegree_zero_typicalModule_zero hr

end CGP.TripleCompatibilitySanity
