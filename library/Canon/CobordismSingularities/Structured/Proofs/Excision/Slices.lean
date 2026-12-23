import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Structured.Proofs.Excision.Config

/-!
# The doubles in a configuration of structured strata

As in the framed case, the points of a configuration of codimension `j` over one point of the
sphere give back the double of the stratum: a family of bordisms of dimension `n - j`, symmetric
in the radial coordinates, with the same values at mirror points.  In the orthant the vectors of
every representative of the value form a basis of its tangent space.

## Main definitions

* `CobordismSingularities.Structured.Excision.doublePart σ β j`: the double of the stratum `j`.
* `CobordismSingularities.Structured.Excision.doubleValue σ j p`: the value at a point of a double.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfigPart.isBordismFamilyOfDim_doublePart`.
* `CobordismSingularities.Structured.Excision.IsConfigPart.span_vec`: the vectors span the
  tangent spaces.
-/

open CategoryTheory Set Filter Module Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (coordPart fold liftVector liftLinear IsStandIn placeCoord
  placePoint dropPoint coordPart_placeCoord isStandIn_placeCoord continuous_placePoint IsTurnable)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n k}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m} {j : ℕ}

variable (σ β) in
/-- The double of the stratum of codimension `j` of a part: its points over the standard point of
the sphere. -/
def doublePart (j : ℕ) : Set (Point n a.len) :=
  placePoint j ⁻¹' σ.family.part β

/-- The value of a configuration at a point of a double. -/
def doubleValue (σ : StructuredFamily (fieldStructure (configType X)) m K a) (j : ℕ)
    (p : {p : Point n a.len // placePoint j p ∈ σ.family.total}) : ConfigValue X :=
  value σ ⟨_, p.2⟩

/-- The values vary continuously on the doubles. -/
theorem continuous_doubleValue : Continuous (doubleValue (X := X) σ j) :=
  (σ.str : TangentField (configType X) σ.family.total).continuous_value.comp
    (((continuous_placePoint j).comp continuous_subtype_val).subtype_mk fun p ↦ p.2)

variable (h : IsConfigPart σ β)

include h

/-- The points over the standard point of the `j`-sphere are of codimension `j`. -/
theorem IsConfigPart.codim_place {p : Point n a.len} (hp : p ∈ doublePart σ β j) :
    codim (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩) = j := by
  have ht := (h.standIn ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp).tag
  exact (Nat.cast_injective (R := ℝ) (ht.symm.trans (by simp [placePoint, placeCoord])))

/-- The double uses only the coordinates of its stratum. -/
theorem IsConfigPart.doublePart_support {p : Point n a.len} (hp : p ∈ doublePart σ β j) {q : ℕ}
    (hq : q ∉ stratumCoords k j) : p.1.1 q = 0 := by
  have hs := h.support ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp q
  rw [show codim (value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩) = j from h.codim_place hp] at hs
  simpa [placePoint, coordPart_placeCoord] using hs hq

/-- A point of codimension `j` of the part lies over a point of the double, with the same
value. -/
theorem IsConfigPart.place_dropPoint (hj : j ≤ n) {p : Point n a.len} (hp : p ∈ σ.family.part β)
    (hc : codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) = j) :
    ∃ hd : dropPoint p ∈ doublePart σ β j,
      doubleValue σ j ⟨_, σ.family.mem_total_of_mem_part hd⟩ =
        value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ := by
  obtain ⟨h', hv⟩ := h.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
    (placeCoord n j (coordPart n p.1.1)) (hc.symm ▸ isStandIn_placeCoord hj _)
    (by simp [foldedCoord, coordPart_placeCoord])
  exact ⟨h', hv⟩

/-- Conversely a point of the double gives all the points over the sphere. -/
theorem IsConfigPart.mem_part_of_standIn {p : Point n a.len} (hp : p ∈ doublePart σ β j)
    {y : ℕ → ℝ} (hy : IsStandIn n j y) (hcoord : coordPart n y = p.1.1) :
    ∃ hq : ((y, p.1.2), p.2) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part hq⟩ =
        doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩ :=
  h.invariant ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp y
    (((h.codim_place hp)).symm ▸ hy)
    (by simp [foldedCoord, placePoint, hcoord, coordPart_placeCoord])

/-- The parts of configurations are turnable. -/
theorem IsConfigPart.isTurnable (j : ℕ) : IsTurnable (σ.family.part β) j where
  standIn p hp := ⟨_, h.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp⟩
  turn _ hp _ hy hc := (h.mem_part_of_standIn hp hy hc).1

/-- **Doubles are bordisms.** The double of the stratum `j` of a part is a family of bordisms of
dimension `n - j` cut by the intervals of the configuration. -/
theorem IsConfigPart.isBordismFamilyOfDim_doublePart (hj : j ≤ n) :
    IsBordismFamilyOfDim (n - j) σ.family.intervals (doublePart σ β j) :=
  (h.isTurnable j).isBordismFamilyOfDim (σ.family.isBordismFamily β) hj

/-- The tangent spaces of a double consist of the vectors tangent to the configuration. -/
theorem IsConfigPart.verticalTangent_doublePart (hj : j ≤ n) {p : Point n a.len}
    (hp : p ∈ doublePart σ β j) :
    verticalTangent (doublePart σ β j) p =
      (verticalTangent σ.family.total (placePoint j p)).comap (liftLinear n) := by
  rw [← σ.family.verticalTangent_part (show placePoint j p ∈ σ.family.part β from hp)]
  exact ((h.isTurnable j).verticalTangent_eq (σ.family.isBordismFamily β) hj hp).1

/-- **Vectors of doubles.** At a point in the orthant the first `n - j` vectors of a
representative of the value form a basis of the tangent space of the double. -/
theorem IsConfigPart.span_vec {p : Point n a.len} {j : Fin (k + 1)} (hj : (j : ℕ) ≤ n)
    (hp : p ∈ doublePart σ β j) (hpos : ∀ q < k - (j : ℕ), 0 ≤ p.1.1 q) {r : StratumRep X j}
    (hr : doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩ = mkValue j r) :
    let v := fun d : Fin (n - j) ↦ r.vec (d.castLE (Nat.sub_le n j))
    LinearIndependent ℝ v ∧ Submodule.span ℝ (range v) = verticalTangent (doublePart σ β j) p := by
  intro v
  obtain ⟨hli, hd, -⟩ := h.frame ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp (by
    show ∀ q < k - codim (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩),
      0 ≤ coordPart n (placeCoord n j p.1.1) q
    rw [h.codim_place hp, coordPart_placeCoord]
    exact hpos) j r hr
  refine ⟨hli, (h.isTurnable j).span_eq (σ.family.isBordismFamily β) hj hp hli fun d ↦ ?_⟩
  rw [σ.family.verticalTangent_part (show placePoint j p ∈ σ.family.part β from hp)]
  exact (hd _).1

end CobordismSingularities.Structured.Excision
