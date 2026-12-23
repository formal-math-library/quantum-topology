import Canon.BlobComplex.BoundaryValue
import Canon.BlobComplex.Cylinder.Sanity
import Canon.Lemmas.ChainFactorization.Blob.MapModel

/-!
# Tests for boundary values

* A point and the circle have one boundary value; for maps to `T` the interval has `T × T`.
* A map restricts to a boundary value exactly if it has its values at the ends.
-/

noncomputable section

open Set Topology

namespace BlobComplex.BoundaryValueSanity

open ManifoldSanity MapModel CylinderSanity

variable {n : ℕ}

/-- In dimension zero there is one boundary value. -/
theorem boundaryValue_point (S : SystemOfFields n) :
    Subsingleton (S.BoundaryValue point) ∧ Nonempty (S.BoundaryValue point) :=
  ⟨inferInstanceAs (Subsingleton PUnit), ⟨PUnit.unit⟩⟩

/-- The circle has one boundary value. -/
theorem boundaryValue_circle (S : SystemOfFields n) :
    Nonempty (Unique (S.BoundaryValue circle)) :=
  S.nonempty_unique_field circle.boundary (Nat.zero_le n)
    ⟨fun x => TopManifold.boundary_unitAddCircle.subset x.2⟩

variable (T : Type) [TopologicalSpace T]

/-- An end of the interval, in the boundary. -/
def endAt (v : unitInterval) (hv : (v : ℝ) = 0 ∨ (v : ℝ) = 1) : interval.boundary :=
  ⟨(v : interval), (mem_rim_interval_iff v).2 hv⟩

/-- For maps to `T` a boundary value of the interval is a pair of values. -/
theorem boundaryValue_interval :
    Nonempty ((maps 1 T).BoundaryValue interval ≃ T × T) := by
  have : DiscreteTopology interval.boundary :=
    interval.boundary.isTopologicalManifold.discreteTopology
  let a := endAt 0 (Or.inl rfl)
  let b := endAt 1 (Or.inr rfl)
  have cases : ∀ x : interval.boundary, x = a ∨ x = b := by
    intro x
    rcases (mem_rim_interval_iff x.1).1 x.2 with hx | hx
    exacts [Or.inl (Subtype.ext (Subtype.ext hx)), Or.inr (Subtype.ext (Subtype.ext hx))]
  have hab : b ≠ a := fun he => one_ne_zero (α := ℝ)
    (congrArg (fun x : interval.boundary => ((show unitInterval from x.1) : ℝ)) he)
  classical
  refine ⟨⟨fun f => (f.1 a, f.1 b),
    fun v => ⟨⟨fun x => if x = a then v.1 else v.2, continuous_of_discreteTopology⟩, zero_le_one⟩,
    fun f => MapField.ext fun x => ?_, fun v => ?_⟩⟩
  · rcases cases x with rfl | rfl
    · exact if_pos rfl
    · exact if_neg hab
  · exact Prod.ext (if_pos rfl) (if_neg hab)

/-- For maps to `Bool` the interval has four boundary values and two fields. -/
theorem card_boundaryValue_interval :
    Nonempty ((maps 1 Bool).BoundaryValue interval ≃ Fin 4) := by
  obtain ⟨e⟩ := boundaryValue_interval Bool
  exact ⟨e.trans ((finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)⟩

/-- A map restricts to a boundary value exactly if it has its values at the ends. -/
theorem hasBoundary_interval (f : MapField 1 T interval)
    (d : (maps 1 T).BoundaryValue interval) :
    (maps 1 T).HasBoundary f d ↔ ∀ x : interval.boundary, f.1 x.1 = d.1 x :=
  ⟨fun h x => congrArg (fun g : MapField 1 T interval.boundary => g.1 x) h,
    fun h => MapField.ext h⟩

/-- A constant field does not restrict to a different constant. -/
theorem not_hasBoundary_constant :
    ¬ (maps 1 Bool).HasBoundary (Y := interval) ⟨ContinuousMap.const _ true, le_rfl⟩
      ⟨ContinuousMap.const _ false, zero_le_one⟩ := fun h =>
  Bool.noConfusion ((hasBoundary_interval Bool _ _).1 h (endAt 0 (Or.inl rfl)))

/-- In dimension zero every field restricts. -/
theorem hasBoundary_point (S : SystemOfFields n) (a : S.Field point) (d : S.BoundaryValue point) :
    S.HasBoundary a d :=
  trivial

end BlobComplex.BoundaryValueSanity

end
