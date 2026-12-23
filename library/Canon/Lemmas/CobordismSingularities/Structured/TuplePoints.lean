import Canon.Lemmas.CobordismSingularities.Structured.WallPoints

/-!
# The points of the strata of a structured tuple

What gluing the strata to one stratified space uses: the coordinates and signs of the points, and
that collapsing a wall sends a point to one of the stratum of its codimension.

## Main results

* `StructuredShape.Tuple.strataPoints_coords`: the points lie in the coordinates of their stratum.
* `StructuredShape.Tuple.strataPoints_radial_nonneg`: their radial coordinates are not negative.
* `StructuredShape.Tuple.collapse_mem`: a point on a wall lies over a point of that stratum.
-/

open Bundle HigherBord

namespace CobordismSingularities.StructuredShape.Tuple

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} (p : X.Tuple m K l)

/-- The points of a stratum have no coordinates outside those of the stratum. -/
theorem strataPoints_coords (j : Fin (k + 1)) (β : Fin m) {z : X.Graph j l}
    (hz : z ∈ p.strata j β) {q : ℕ} (hq : q ∉ stratumCoords k (j : ℕ)) : z.1.1.1 q = 0 :=
  (p.2.2.1 j β z hz q hq).1

/-- The radial coordinates of the codimensions beyond that of a stratum are not negative. -/
theorem strataPoints_radial_nonneg (j : Fin (k + 1)) (β : Fin m) {z : X.Graph j l}
    (hz : z ∈ p.strata j β) {i : Fin k} (hij : (j : ℕ) ≤ (i : ℕ)) :
    0 ≤ z.1.1.1 (radialCoord k i) := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
  change z ∈ p.1.2.1 j β at hz
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  show 0 ≤ extendZero r q.1.1.1 (radialCoord k i)
  unfold extendZero
  split
  · exact q.2.2 ⟨_, ‹_›⟩ (by show k - ((i : ℕ) + 1) < k - (j : ℕ); omega)
  · exact le_rfl

/-- A point on the wall of codimension `i + 1` collapses to a point of that stratum. -/
theorem collapse_mem {j : Fin (k + 1)} (β : Fin m) {z : X.Graph j l} (hz : z ∈ p.strata j β)
    {i : Fin k} (hij : (j : ℕ) ≤ (i : ℕ)) (h0 : z.1.1.1 (radialCoord k i) = 0) :
    ∃ zS ∈ p.strata i.succ β,
      zS.1.1 = ((stratumCoords k ((i : ℕ) + 1)).indicator z.1.1.1, z.1.1.2) := by
  obtain ⟨j, hj⟩ := j
  let j' : Fin ((i : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le hij⟩
  obtain ⟨ι, hW, -, -, hproj, -⟩ := p.2.2.2.1 i j' β
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.1 i j' β
  obtain ⟨zS, hS, zE, -, pt, hpt, a, b, -, -, h1, -, -⟩ :=
    (hε z (lt_of_eq_of_lt h0 (hpos _ (p.subset_box _ β hz)))).1 hz
  refine ⟨zS, hS, Prod.ext ?_ (congrArg (fun y : TotalInf n l => y.2) h1).symm⟩
  change _ ∈ p.1.2.2 i j' β at hpt
  rw [hW] at hpt
  obtain ⟨s, hs, hse⟩ := hpt
  have hp : ι s = pt := congrArg Prod.snd hse
  have hi := (hproj s hs).1
  have hr := (hproj s hs).2.2.1
  rw [hp] at hi hr
  have hx := congrArg (fun y : TotalInf n l => y.1) h1
  have ha : a = 0 := by
    have := congrFun hx (radialCoord k i)
    simpa [h0, hr] using this.symm
  refine (congrArg (fun y => y.1.1.1.1) hse : s.1.1.1 = zS.1.1.1).symm.trans (hi.symm.trans ?_)
  refine congrArg _ ?_
  rw [show z.1.1.1 = _ from hx, ha, Pi.single_zero, zero_add]

end CobordismSingularities.StructuredShape.Tuple
