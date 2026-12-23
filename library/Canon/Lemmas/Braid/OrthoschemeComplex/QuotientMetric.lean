import Canon.Lemmas.Links2.Metric.Glued
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The quotient metric

The classes of an equivalence relation on a metric space form a metric space, in which the distance
is the infimum of the lengths of chains.  For the orbits of a group of isometries it is the infimum
of the distances of points of the orbits, and the projection is open.

## Main results

* `Published2.Metric.QuotientSpace`: the space of classes with the quotient metric.
* `Published2.Metric.QuotientSpace.edist_le_of_comp_mk`: a map of classes does not increase
  distances when it does not do so on points.
* `Published2.Metric.QuotientSpace.edist_mk_orbitRel`: the distance of two orbits.
* `Published2.Metric.QuotientSpace.isOpenMap_mk`: the projection to the orbits is open.
-/

open scoped ENNReal

namespace Published2.Metric

/-- The space of the classes of an equivalence relation on a metric space, with the quotient
metric. -/
def QuotientSpace {X : Type*} (s : Setoid X) : Type _ := Quotient s

namespace QuotientSpace

section mk

variable {X : Type*} {s : Setoid X}

/-- The class of a point. -/
def mk (s : Setoid X) (x : X) : QuotientSpace s := Quotient.mk s x

theorem mk_surjective (s : Setoid X) : Function.Surjective (mk s) := Quotient.mk_surjective

theorem mk_eq_mk {x y : X} : mk s x = mk s y ↔ s x y := Quotient.eq

end mk

variable {X Y G : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {s : Setoid X}

noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace (QuotientSpace s) where
  edist := gluedEDist fun _ : Unit => mk s
  edist_self := gluedEDist_self
  edist_comm := gluedEDist_comm
  edist_triangle := gluedEDist_triangle

/-- The projection does not increase distances. -/
theorem edist_mk_le (x y : X) : edist (mk s x) (mk s y) ≤ edist x y :=
  gluedEDist_map_le (φ := fun _ : Unit => mk s) () x y

/-- A map of classes does not increase distances when it does not do so on points. -/
theorem edist_le_of_comp_mk {f : QuotientSpace s → Y}
    (hf : ∀ x y, edist (f (mk s x)) (f (mk s y)) ≤ edist x y) (z w : QuotientSpace s) :
    edist (f z) (f w) ≤ edist z w := by
  refine le_iInf₂ fun L h => ?_
  induction h with
  | nil z => rw [edist_self]
  | cons i x y _ ih => exact (edist_triangle _ _ _).trans (add_le_add (hf x y) ih)

variable [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- Chains of orbits lift to chains of points. -/
theorem exists_edist_le {L : ℝ≥0∞} {z w : QuotientSpace (MulAction.orbitRel G X)}
    (h : IsChain (fun _ : Unit => mk (MulAction.orbitRel G X)) L z w) {x : X} (hx : mk _ x = z) :
    ∃ y, mk _ y = w ∧ edist x y ≤ L := by
  induction h generalizing x with
  | nil z => exact ⟨x, hx, (edist_self x).le⟩
  | cons i a b _ ih =>
    obtain ⟨y, hy, hle⟩ := ih rfl
    obtain ⟨g, rfl⟩ := mk_eq_mk.1 hx
    exact ⟨g • y, hy ▸ mk_eq_mk.2 ⟨g, rfl⟩, (edist_triangle _ (g • b) _).trans
      (add_le_add (edist_smul_left g a b).le ((edist_smul_left g b y).le.trans hle))⟩

/-- **The distance of two orbits.** -/
theorem edist_mk_orbitRel (x y : X) :
    edist (mk (MulAction.orbitRel G X) x) (mk _ y) = ⨅ g : G, edist x (g • y) := by
  refine le_antisymm (le_iInf fun g => ?_) (le_iInf₂ fun L h => ?_)
  · rw [← mk_eq_mk.2 (show MulAction.orbitRel G X (g • y) y from ⟨g, rfl⟩)]
    exact edist_mk_le x _
  · obtain ⟨z, hz, hle⟩ := exists_edist_le h rfl
    obtain ⟨g, rfl⟩ := mk_eq_mk.1 hz
    exact iInf_le_of_le g hle

/-- The projection to the space of orbits is open. -/
theorem isOpenMap_mk : IsOpenMap (mk (MulAction.orbitRel G X)) := by
  refine isOpenMap_iff_nhds_le.2 fun x U hU => ?_
  obtain ⟨ε, hε, h⟩ := EMetric.mem_nhds_iff.1 (Filter.mem_map.1 hU)
  refine EMetric.mem_nhds_iff.2 ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨y, rfl⟩ := mk_surjective _ z
  rw [Metric.mem_eball, edist_comm, edist_mk_orbitRel, iInf_lt_iff] at hz
  obtain ⟨g, hg⟩ := hz
  rw [← mk_eq_mk.2 (show MulAction.orbitRel G X (g • y) y from ⟨g, rfl⟩)]
  exact h (by rwa [Metric.mem_eball, edist_comm])

end QuotientSpace

end Published2.Metric
