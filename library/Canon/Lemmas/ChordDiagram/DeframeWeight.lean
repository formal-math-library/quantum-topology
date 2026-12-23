/-
Part of the Canon library: the deframing operator on weight systems.
-/
import Canon.ChordDiagram.DeframeWeight
import Canon.Lemmas.ChordDiagram.DeframingProjector
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Product

/-!
# The deframing operator on weight systems

The facts about `ChordDiagram.deframeWeightSystem` that are used to build on it.

* `ChordDiagram.weightSystem.extend_of`: the values of the linear extension of a weight system at
  the classes of the chord diagrams.
* `ChordDiagram.weightSystem.extend_deframeWeightSystem`: the operator is dual to the deframing
  operator of chord diagrams.
* `ChordDiagram.deframeWeightSystem_deframeWeightSystem`,
  `ChordDiagram.deframeWeightSystem_mem_unframedWeightSystem`,
  `ChordDiagram.deframeWeightSystem_eq_self`: it is a projector onto the unframed weight systems.
-/

noncomputable section

namespace ChordDiagram

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The linear extension of a weight system of order `n` takes at the class of a chord diagram
the value of the weight system if the diagram has `n` chords, and zero otherwise. -/
theorem weightSystem.extend_of (w : weightSystem R n) (D : OnCircles 1) :
    weightSystem.extend R n w (Space.of R D) = extendByZero R n w.1 D := by
  change Finsupp.linearCombination R (extendByZero R n w.1) (Finsupp.single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The linear extension of a weight system of order `n` takes its value at the class of a chord
diagram with `n` chords. -/
theorem weightSystem.extend_of_order_eq (w : weightSystem R n)
    (D : {D : OnCircles 1 // D.order = n}) :
    weightSystem.extend R n w (Space.of R D.1) = w.1 D := by
  rw [weightSystem.extend_of, extendByZero, dif_pos D.2]

/-- The linear extension of a weight system of order `n` vanishes on the part of every other
degree of the space of chord diagrams. -/
theorem weightSystem.extend_eq_zero_of_mem_degree (w : weightSystem R n) {m : ℕ} (h : m ≠ n)
    {x : Space R 1} (hx : x ∈ Space.degree R 1 m) : weightSystem.extend R n w x = 0 := by
  have hle : Space.degree R 1 m ≤ LinearMap.ker (weightSystem.extend R n w) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    have hD' : D.order = m := hD
    rw [SetLike.mem_coe, LinearMap.mem_ker, weightSystem.extend_of, extendByZero,
      dif_neg (by rw [hD']; exact h)]
  exact LinearMap.mem_ker.1 (hle hx)

/-- The value of the deframed weight system at a chord diagram is the value of the weight system
at the deframing of the diagram. -/
theorem deframeWeightSystem_apply (w : weightSystem R n) (D : {D : OnCircles 1 // D.order = n}) :
    (deframeWeightSystem R n w).1 D = weightSystem.extend R n w (deframe R 1 (Space.of R D.1)) := by
  rw [← deframingProjector_eq_deframe]
  rfl

/-- The deframing operator on weight systems is dual to the deframing operator on chord
diagrams. -/
theorem weightSystem.extend_deframeWeightSystem (w : weightSystem R n) :
    weightSystem.extend R n (deframeWeightSystem R n w) =
      weightSystem.extend R n w ∘ₗ deframe R 1 := by
  refine Space.hom_ext fun D => ?_
  rw [weightSystem.extend_of, LinearMap.comp_apply, extendByZero]
  split_ifs with h
  · exact deframeWeightSystem_apply R n w ⟨D, h⟩
  · exact (weightSystem.extend_eq_zero_of_mem_degree R n w h
      (deframe_mem_degree R (Space.of_mem_degree R D))).symm

/-- The deframing operator on weight systems is a projector. -/
theorem deframeWeightSystem_deframeWeightSystem (w : weightSystem R n) :
    deframeWeightSystem R n (deframeWeightSystem R n w) = deframeWeightSystem R n w := by
  refine Subtype.ext (funext fun D => ?_)
  rw [deframeWeightSystem_apply, weightSystem.extend_deframeWeightSystem, LinearMap.comp_apply,
    deframe_deframe, deframeWeightSystem_apply]

/-- A deframed weight system vanishes on the chord diagrams with an isolated chord. -/
theorem deframeWeightSystem_apply_eq_zero (w : weightSystem R n)
    (D : {D : OnCircles 1 // D.order = n}) (h : D.1.HasIsolatedChord) :
    (deframeWeightSystem R n w).1 D = 0 := by
  rw [deframeWeightSystem_apply, deframe_of_eq_zero R h, map_zero]

/-- A deframed weight system is an unframed weight system. -/
theorem deframeWeightSystem_mem_unframedWeightSystem (w : weightSystem R n) :
    (deframeWeightSystem R n w).1 ∈ unframedWeightSystem R n :=
  ⟨(deframeWeightSystem R n w).2, fun D h => deframeWeightSystem_apply_eq_zero R n w D h⟩

/-- The deframing operator fixes the unframed weight systems. -/
theorem deframeWeightSystem_eq_self (w : weightSystem R n) (hw : w.1 ∈ unframedWeightSystem R n) :
    deframeWeightSystem R n w = w := by
  set ψ : ReducedSpace R 1 →ₗ[R] R :=
    (fourTerm R 1 ⊔ oneTerm R 1).liftQ (Finsupp.linearCombination R (extendByZero R n w.1))
      (fourTerm_sup_oneTerm_le_ker R n ⟨w.1, hw⟩) with hψ
  have key : weightSystem.extend R n w = ψ ∘ₗ Space.toReduced R 1 := by
    refine Space.hom_ext fun D => ?_
    rw [weightSystem.extend_of, LinearMap.comp_apply, Space.toReduced_of]
    change _ = Finsupp.linearCombination R (extendByZero R n w.1) (Finsupp.single D 1)
    rw [Finsupp.linearCombination_single, one_smul]
  refine Subtype.ext (funext fun D => ?_)
  rw [deframeWeightSystem_apply, key, LinearMap.comp_apply, toReduced_deframe,
    ← LinearMap.comp_apply, ← key, weightSystem.extend_of_order_eq]

end ChordDiagram

end
