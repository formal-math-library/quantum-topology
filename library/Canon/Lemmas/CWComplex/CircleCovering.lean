/-
The universal covering of the circle and the lifts of its two cells.
-/
import Canon.Lemmas.CWComplex.Circle
import Canon.EulerStructure.FundamentalFamily
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The universal covering of the circle

The projection `ℝ → ℝ / ℤ` is a regular covering of the circle `UnitAddCircle`; its group of
covering transformations is the group of the translations by integers, which Mathlib gives as
`Multiplicative (AddSubgroup.zmultiples (1 : ℝ))`.  For the CW structure
`UnitAddCircle.cwComplex` of the circle, with one vertex and one edge, the lifts of the vertex
are the integers and the lifts of the edge are the intervals `[b, b + 1]`, `b` an integer.

## Main definitions and results

* `UnitAddCircle.isQuotientCoveringMap_coe`: the projection is a quotient covering map.
* `UnitAddCircle.deck k`: the translation by the integer `k`, as an element of the group, and
  `UnitAddCircle.deckEquiv`, the isomorphism of the integers with the group.
* `UnitAddCircle.vertexLift a`, `UnitAddCircle.edgeLift b`: the lifts of the two cells.
* `UnitAddCircle.fundamentalFamily a b`: the fundamental family of cells with these lifts.
* `UnitAddCircle.exists_eq_fundamentalFamily`: every fundamental family is one of them.
-/

open Metric Set

namespace UnitAddCircle

/-- The projection `ℝ → ℝ / ℤ` is a quotient covering map for the action of the group of the
translations by integers. -/
theorem isQuotientCoveringMap_coe :
    IsQuotientCoveringMap ((↑) : ℝ → UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _

/-- The translation `x ↦ k + x` of the line by the integer `k`, as an element of the group of
covering transformations of the circle. -/
def deck (k : ℤ) : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) :=
  Multiplicative.ofAdd ⟨(k : ℝ), AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp⟩⟩

/-- The element `deck k` translates by `k`. -/
theorem deck_smul (k : ℤ) (x : ℝ) : deck k • x = (k : ℝ) + x := rfl

/-- The translation by `0` is the unit of the group. -/
theorem deck_zero : deck 0 = 1 := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  simp [deck]

/-- The translation by a sum is the product of the translations. -/
theorem deck_add (k l : ℤ) : deck (k + l) = deck k * deck l := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  simp [deck]

/-- Translations by different integers are different. -/
theorem deck_injective : Function.Injective deck := by
  intro k l h
  have h1 : ((Multiplicative.toAdd (deck k) : AddSubgroup.zmultiples (1 : ℝ)) : ℝ) =
      ((Multiplicative.toAdd (deck l) : AddSubgroup.zmultiples (1 : ℝ)) : ℝ) := by rw [h]
  have h2 : (k : ℝ) = l := h1
  exact_mod_cast h2

/-- Every element of the group is a translation by an integer. -/
theorem deck_surjective : Function.Surjective deck := by
  intro g
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (Multiplicative.toAdd g).2
  refine ⟨k, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [← hk]
  simp [deck]

/-- The isomorphism of the group of integers with the group of covering transformations of
the circle, sending `k` to the translation by `k`. -/
noncomputable def deckEquiv :
    Multiplicative ℤ ≃* Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun k : Multiplicative ℤ => deck (Multiplicative.toAdd k))
      (fun a b => deck_add _ _))
    ⟨fun _ _ h => Multiplicative.toAdd.injective (deck_injective h),
      fun g => (deck_surjective g).imp fun k hk => by exact hk⟩

/-- The value of `deckEquiv`. -/
theorem deckEquiv_apply (k : Multiplicative ℤ) : deckEquiv k = deck (Multiplicative.toAdd k) :=
  rfl

/-- The translation by `k` is the `k`-th power of the translation by `1`. -/
theorem deck_eq_zpow (k : ℤ) : deck k = deck 1 ^ k := by
  have h : deck k = deckEquiv (Multiplicative.ofAdd (1 : ℤ) ^ k) := by
    rw [deckEquiv_apply, ← ofAdd_zsmul]
    simp
  rw [h, map_zpow]
  rfl

/-- A real number lies over the point `0` of the circle exactly when it is an integer. -/
theorem coe_eq_zero_iff (x : ℝ) : (x : UnitAddCircle) = 0 ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]
  simp

/-- Adding an integer does not change the class modulo `1`. -/
theorem coe_add_intCast (x : ℝ) (k : ℤ) : ((x + k : ℝ) : UnitAddCircle) = x := by
  rw [AddCircle.coe_add, (coe_eq_zero_iff k).2 ⟨k, rfl⟩, add_zero]

/-- Two real numbers with the same class modulo `1` differ by an integer. -/
theorem exists_eq_add_intCast {x y : ℝ} (h : (x : UnitAddCircle) = y) :
    ∃ k : ℤ, x = y + k := by
  have h1 : ((x - y : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (coe_eq_zero_iff _).1 h1
  exact ⟨k, by linarith⟩

/-- The lift of the vertex of the circle at the integer `a`. -/
def vertexLift (a : ℤ) : C(closedBall (0 : Fin 0 → ℝ) 1, ℝ) :=
  ContinuousMap.const _ (a : ℝ)

/-- The lift of the edge of the circle that starts at the integer `b`: the map
`x ↦ (x + 1) / 2 + b` from `[-1, 1]` onto `[b, b + 1]`. -/
noncomputable def edgeLift (b : ℤ) : C(closedBall (0 : Fin 1 → ℝ) 1, ℝ) :=
  ⟨fun x => (x.1 0 + 1) * 2⁻¹ + b,
    ((((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).add continuous_const).mul
      continuous_const).add continuous_const⟩

/-- The value of the lift of the vertex. -/
theorem vertexLift_apply (a : ℤ) (v : closedBall (0 : Fin 0 → ℝ) 1) : vertexLift a v = a := rfl

/-- The value of the lift of the edge. -/
theorem edgeLift_apply (b : ℤ) (x : closedBall (0 : Fin 1 → ℝ) 1) :
    edgeLift b x = (x.1 0 + 1) * 2⁻¹ + b := rfl

section Family

attribute [local instance] cwComplex

open Topology.RelCWComplex

/-- The fundamental family of cells of the line over the circle that consists of the vertex `a`
and of the edge `[b, b + 1]`. -/
noncomputable def fundamentalFamily (a b : ℤ) :
    Topology.CWComplex.FundamentalFamily ((↑) : ℝ → UnitAddCircle) :=
  .mk (AddCircle.isCoveringMap_coe (1 : ℝ))
    (fun n => match n with
      | 0 => fun _ => vertexLift a
      | 1 => fun _ => edgeLift b
      | _ + 2 => fun i => Empty.elim i)
    (fun n => match n with
      | 0 => fun _ _ => (coe_eq_zero_iff _).2 ⟨a, rfl⟩
      | 1 => fun _ _ => coe_add_intCast _ b
      | _ + 2 => fun i => Empty.elim i)

/-- The vertex of the family `fundamentalFamily a b`. -/
theorem fundamentalFamily_lift_zero (a b : ℤ) (i : cell (univ : Set UnitAddCircle) 0) :
    (fundamentalFamily a b).lift 0 i = vertexLift a := rfl

/-- The edge of the family `fundamentalFamily a b`. -/
theorem fundamentalFamily_lift_one (a b : ℤ) (i : cell (univ : Set UnitAddCircle) 1) :
    (fundamentalFamily a b).lift 1 i = edgeLift b := rfl

/-- Every lift of the vertex of the circle is the constant map at an integer. -/
theorem exists_eq_vertexLift (f : C(closedBall (0 : Fin 0 → ℝ) 1, ℝ))
    (hf : ∀ v, ((f v : ℝ) : UnitAddCircle) = 0) : ∃ a : ℤ, f = vertexLift a := by
  obtain ⟨a, ha⟩ := (coe_eq_zero_iff _).1 (hf ⟨0, mem_closedBall_self zero_le_one⟩)
  refine ⟨a, ?_⟩
  ext v
  have hv : v = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (Subsingleton.elim _ _)
  rw [hv, vertexLift_apply, ha]

/-- Every lift of the characteristic map of the edge of the circle is the parametrisation of
an interval `[b, b + 1]`, `b` an integer. -/
theorem exists_eq_edgeLift (f : C(closedBall (0 : Fin 1 → ℝ) 1, ℝ))
    (hf : ∀ x : closedBall (0 : Fin 1 → ℝ) 1,
      ((f x : ℝ) : UnitAddCircle) = (((x.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle)) :
    ∃ b : ℤ, f = edgeLift b := by
  have hmem : ∀ x : closedBall (0 : Fin 1 → ℝ) 1,
      f x - (x.1 0 + 1) * 2⁻¹ ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    intro x
    obtain ⟨k, hk⟩ := exists_eq_add_intCast (hf x)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [hk]; simp⟩
  have hcont : Continuous fun x : closedBall (0 : Fin 1 → ℝ) 1 =>
      (⟨f x - (x.1 0 + 1) * 2⁻¹, hmem x⟩ : AddSubgroup.zmultiples (1 : ℝ)) :=
    Continuous.subtype_mk (f.continuous.sub
      ((((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).add continuous_const).mul
        continuous_const)) _
  have : PreconnectedSpace (closedBall (0 : Fin 1 → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : Fin 1 → ℝ) 1).isPreconnected
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.1
    (hmem ⟨0, mem_closedBall_self zero_le_one⟩)
  refine ⟨b, ?_⟩
  ext x
  have h1 := congrArg (fun z : AddSubgroup.zmultiples (1 : ℝ) => (z : ℝ))
    (PreconnectedSpace.constant ‹_› hcont (x := x)
      (y := ⟨0, mem_closedBall_self zero_le_one⟩))
  simp only at h1
  rw [edgeLift_apply]
  have h2 : (b : ℝ) = f ⟨0, mem_closedBall_self zero_le_one⟩ - ((0 : Fin 1 → ℝ) 0 + 1) * 2⁻¹ := by
    rw [← hb]
    simp
  linarith

/-- Every fundamental family of cells of the line over the circle consists of a vertex `a` and
an edge `[b, b + 1]`, for integers `a` and `b`. -/
theorem exists_eq_fundamentalFamily
    (f : Topology.CWComplex.FundamentalFamily ((↑) : ℝ → UnitAddCircle)) :
    ∃ a b : ℤ, f = fundamentalFamily a b := by
  obtain ⟨a, ha⟩ := exists_eq_vertexLift (f.lift 0 vertex) (fun v => f.apply_lift 0 vertex v)
  obtain ⟨b, hb⟩ := exists_eq_edgeLift (f.lift 1 edge) (fun x => f.apply_lift 1 edge x)
  refine ⟨a, b, ?_⟩
  refine Topology.CWComplex.FundamentalFamily.ext ?_
  funext n i
  match n, i with
  | 0, i => exact ha
  | 1, i => exact hb
  | _ + 2, i => exact Empty.elim i

end Family

end UnitAddCircle
