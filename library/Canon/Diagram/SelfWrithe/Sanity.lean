/-
Tests for the self-writhe of a component of a plane diagram.
-/
import Canon.Diagram.SelfWrithe
import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Diagram.SelfWritheSum
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.TangentAngle

/-!
# Tests for the self-writhe

* For a diagram with one component the self-writhe is the writhe; so the round circle has
  self-writhe `0`, the diagram of the curl, with its positive crossing, has self-writhe `1` and
  its mirror image has self-writhe `-1`.
* A component without double points has self-writhe `0`: both components of two circles linked
  by two positive crossings have self-writhe `0`, although the writhe of this diagram is `2`;
  crossings between different components are not counted.
* The mirror image changes the sign of the self-writhe.
* A component has finitely many double points, and its self-writhe is the number of the positive
  ones minus the number of the negative ones.
* The writhe of a diagram is the sum of the self-writhes of its components plus the signed number
  of the crossings between different components; for the vertical projection of a link in `ℝ³`
  this is the sum of the self-writhes plus twice the total linking number.
-/

namespace Diagram.PlaneDiagram

open scoped Manifold

variable {n : ℕ}

/-- Property. For a diagram with one component the self-writhe is the writhe. -/
theorem selfWrithe_eq_writhe (D : PlaneDiagram 1) : D.selfWrithe 0 = D.writhe := by
  rw [selfWrithe, writhe, D.setOf_self_double_eq_crossings]

/-- Property. A component that does not cross itself has self-writhe `0`, whatever its crossings
with the other components. -/
theorem selfWrithe_eq_zero_of_injective (D : PlaneDiagram n) (i : Fin n)
    (h : ∀ s t, D i s = D i t → SameParam i i s t) : D.selfWrithe i = 0 := by
  rw [selfWrithe, D.setOf_self_double_eq_empty i h]
  simp

/-- Value. The round circle `t ↦ (cos t, sin t)` has self-writhe `0`: its blackboard framing is
the framing `0` of the unknot. -/
theorem selfWrithe_roundCircle (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) : D.selfWrithe 0 = 0 := by
  obtain rfl := D.eq_roundCircle hD
  rw [selfWrithe_eq_writhe]
  exact roundCircle.writhe_eq_zero_of_crossings_eq_empty crossings_roundCircle

/-- Value. The figure eight `t ↦ (cos t, sin 2t)` with the branch through the parameter `π / 2`
over the branch through `3π / 2`, a diagram of the unknot with one positive crossing, has
self-writhe `1`: its blackboard framing is the framing `1`. -/
theorem selfWrithe_curlDiagram (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[Real.cos t, Real.sin (2 * t)]) (ho : D.IsOver 0 (Real.pi / 2)) :
    D.selfWrithe 0 = 1 := by
  obtain rfl := Knot.eq_curlDiagram D hD ho
  rw [selfWrithe_eq_writhe, Knot.writhe_curlDiagram]

/-- Property. The mirror image changes the sign of the self-writhe of every component. -/
theorem selfWrithe_mirror (D : PlaneDiagram n) (i : Fin n) :
    D.mirror.selfWrithe i = -D.selfWrithe i := by
  have h : ∀ p, D.mirror.localWrithe p = -D.localWrithe p := D.localWrithe_mirror
  have hs : {p | ∃ s t, D.mirror i s = p ∧ D.mirror i t = p ∧ ¬ SameParam i i s t} =
      {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t} := rfl
  rw [selfWrithe, selfWrithe, hs]
  exact (finsum_mem_congr rfl fun p _ => h p).trans
    (finsum_mem_neg_distrib _ (D.finite_setOf_self_double i))

/-- Value. The figure eight `t ↦ (cos t, sin 2t)` with the branch through the parameter `π / 2`
under the branch through `3π / 2`, whose crossing is negative, has self-writhe `-1`. -/
theorem selfWrithe_mirror_curlDiagram (D : PlaneDiagram 1)
    (hD : ∀ t, D 0 t = !₂[Real.cos t, Real.sin (2 * t)]) (ho : ¬ D.IsOver 0 (Real.pi / 2)) :
    D.selfWrithe 0 = -1 := by
  obtain rfl := Knot.eq_mirror_curlDiagram D hD ho
  rw [selfWrithe_mirror, selfWrithe_curlDiagram Knot.curlDiagram (Knot.curlDiagram_apply 0)
    Knot.curlDiagram_isOver_pi_div_two]

/-- Example. The three curves above are plane diagrams: there are diagrams with one component
drawn on the round circle, with self-writhe `0`, and on the figure eight `t ↦ (cos t, sin 2t)`
with the branch through `π / 2` over, with self-writhe `1`, and with that branch under, with
self-writhe `-1`. -/
theorem exists_selfWrithe_eq :
    (∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧ D.selfWrithe 0 = 0) ∧
    (∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.cos t, Real.sin (2 * t)]) ∧
      D.IsOver 0 (Real.pi / 2) ∧ D.selfWrithe 0 = 1) ∧
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.cos t, Real.sin (2 * t)]) ∧
      ¬ D.IsOver 0 (Real.pi / 2) ∧ D.selfWrithe 0 = -1 :=
  ⟨⟨roundCircle, roundCircle_apply 0, selfWrithe_roundCircle _ (roundCircle_apply 0)⟩,
    ⟨Knot.curlDiagram, Knot.curlDiagram_apply 0, Knot.curlDiagram_isOver_pi_div_two,
      selfWrithe_curlDiagram _ (Knot.curlDiagram_apply 0) Knot.curlDiagram_isOver_pi_div_two⟩,
    ⟨Knot.curlDiagram.mirror, Knot.curlDiagram_apply 0,
      fun h => h.2 Knot.curlDiagram_isOver_pi_div_two,
      selfWrithe_mirror_curlDiagram _ (Knot.curlDiagram_apply 0)
        fun h => h.2 Knot.curlDiagram_isOver_pi_div_two⟩⟩

/-- Value. Both components of the two circles linked by two positive crossings have
self-writhe `0`: each of them is a curve without double points. -/
theorem selfWrithe_bigonDiagram (i : Fin 2) :
    (Witness.bigonDiagram true false true).selfWrithe i = 0 :=
  selfWrithe_eq_zero_of_injective _ i (sameParam_of_bigonDiagram_eq true false true i)

/-- Non-example. The self-writhes of the components do not add up to the writhe of the diagram:
for the two circles linked by two positive crossings the writhe is `2`. -/
theorem sum_selfWrithe_bigonDiagram_ne_writhe :
    ∑ i, (Witness.bigonDiagram true false true).selfWrithe i ≠
      (Witness.bigonDiagram true false true).writhe := by
  rw [Witness.writhe_bigonDiagram_true]
  simp [selfWrithe_bigonDiagram]

/-- Non-example. Crossings between different components are not counted: there is a diagram
with two components, of writhe `2`, both of whose components have self-writhe `0`. -/
theorem exists_selfWrithe_eq_zero_writhe_eq_two :
    ∃ D : PlaneDiagram 2, D.writhe = 2 ∧ ∀ i, D.selfWrithe i = 0 :=
  ⟨Witness.bigonDiagram true false true, Witness.writhe_bigonDiagram_true false true,
    selfWrithe_bigonDiagram⟩

/-- Property. A component of a diagram has finitely many double points, so that the sum in its
self-writhe is a finite sum. -/
theorem finite_setOf_selfCrossing (D : PlaneDiagram n) (i : Fin n) :
    {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t}.Finite :=
  D.finite_setOf_self_double i

/-- Property. The self-writhe of a component is the number of its positive double points minus
the number of its negative double points. -/
theorem selfWrithe_eq_sub (D : PlaneDiagram n) (i : Fin n) :
    D.selfWrithe i =
      ({p | (∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t) ∧
          D.localWrithe p = 1}.ncard : ℤ) -
        ({p | (∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t) ∧
          D.localWrithe p = -1}.ncard : ℤ) :=
  D.finsum_mem_localWrithe_eq_sub (D.setOf_self_double_subset i)

/-- Property. The writhe of a diagram is the sum of the self-writhes of its components plus, for
every pair of different components, the signed number of the crossings at which they meet. -/
theorem writhe_eq_sum_selfWrithe_add (D : PlaneDiagram n) :
    D.writhe = ∑ i, D.selfWrithe i +
      ∑ i, ∑ j, if i < j then
        ∑ᶠ p ∈ D.crossings ∩ (Set.range (D i) ∩ Set.range (D j)), D.localWrithe p else 0 :=
  D.writhe_eq_sum_self_add_sum_mixed

/-- Property. The writhe of the vertical projection of a link in `ℝ³` is the sum of the
self-writhes of the components plus twice the total linking number of the link: the blackboard
framings of the components add up to the writhe minus twice the total linking number. -/
theorem IsProjectionOf.writhe_eq_sum_selfWrithe_add {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) :
    D.writhe = ∑ i, D.selfWrithe i + 2 * L.totalLinkingNumber :=
  hD.writhe_eq_sum_self_add

end Diagram.PlaneDiagram
