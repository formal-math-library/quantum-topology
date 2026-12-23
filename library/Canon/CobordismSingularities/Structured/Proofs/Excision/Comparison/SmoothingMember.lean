import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MemberBanded
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Feet
import Canon.CobordismLow.Structured.Proofs.Continuous.Transport

/-!
# The members along a smoothing of the doubles

Let the doubles of the members of a family of configurations be smoothed as banded strata: each
point of a smoothed double has a foot in the double, near it against the width of the bands.  The
members along the smoothing consist of the points with a stand-in over the smoothed doubles, in
the part of their feet, and the strata move by the inverses of the feet, with the derivatives of
these as linear maps of vectors.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsDoubleSmoothing`: smoothings of doubles.
* `CobordismSingularities.Structured.Excision.smoothingFoot`, `smoothingMember`: feet and members.
* `CobordismSingularities.Structured.Excision.smoothingMove`, `smoothingMoveMap`: moves and maps.

## Main results

* `smoothingFoot_of_standIn`, `mem_smoothingMember_iff`.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart IsStandIn chartBox)
open CobordismSingularities.StrataSmoothing (StrataCoords foot IsFootFamily)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l M : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}

/-- A smoothing of the doubles of the members as banded strata, which keeps them over `H`: the
feet are near against the widths of the bands and over nearby times, the smoothed doubles are cut
over intervals enlarged by `δ`, and they are smooth at the end. -/
structure IsDoubleSmoothing (hk : k ≤ M) (v : ExtSimplex l → ConfigMember X m K)
    (G : ParamFamily n n m K (ExtSimplex l)) (H : Set (Fin l → ℝ)) (δ : C((Fin l → ℝ), ℝ))
    (ω : (Fin n → ℝ) × (Fin l → ℝ) → ℝ) (Γ : Set ((Fin l → ℝ) → Fin l → ℝ))
    (g : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) → (Fin M → ℝ) × (Fin n → ℝ))
    (W : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ)))
    (Z : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I))) : Prop where
  /-- The width is continuous on the box. -/
  continuousOn_width : ContinuousOn ω (chartBox G.grid)
  /-- The width is positive on the box. -/
  width_pos : ∀ x ∈ chartBox G.grid, 0 < ω x
  /-- The doubles have bands of the width. -/
  strata : (configCoords n hk).IsBandedStrata (fun j ↦ n - (j : ℕ))
    (fun j : Fin (k + 1) ↦ doubleSet (M := M) v j) {q | (q.1.2, q.2) ∈ chartBox G.grid}
    fun q ↦ ω (q.1.2, q.2)
  /-- The defects of the doubles are banded. -/
  defect : (configCoords n hk).IsBandedDefect Γ (fun j : Fin (k + 1) ↦ doubleSet (M := M) v j)
    (fun q ↦ ω (q.1.2, q.2)) g W
  /-- The smoothed doubles have bands of a quarter of the width. -/
  zeros : (configCoords n hk).IsBandedStrata (fun j ↦ n - (j : ℕ)) Z
    {z | (z.1.2, z.2.1) ∈ chartBox G.grid} fun z ↦ ω (z.1.2, z.2.1) / 4
  /-- Each smoothed double has feet in its double. -/
  feet : ∀ j : Fin (k + 1),
    IsFootFamily (n - (j : ℕ)) (doubleSet (M := M) v j) (g j) (W j) (Z j)
  /-- The smoothed doubles are compact over compact sets of times and parameters. -/
  compact : ∀ j, ∀ C : Set ((Fin n → ℝ) × ((Fin l → ℝ) × I)),
    (∀ x ∈ C, (x.1, x.2.1) ∈ chartBox G.grid) → IsCompact C →
      IsCompact (Z j ∩ (fun z ↦ (z.1.2, z.2)) ⁻¹' C)
  /-- A point is near its foot. -/
  dist_lt : ∀ j, ∀ z ∈ Z j,
    dist z.1 (foot (g j) z) < min 1 (ω ((foot (g j) z).2, z.2.1) / 64)
  /-- The widths at a point and at its foot differ by less than a factor two. -/
  width_near : ∀ j, ∀ z ∈ Z j, ω ((foot (g j) z).2, z.2.1) < 2 * ω (z.1.2, z.2.1)
  /-- The feet over times near one of the box are over a compact set of the box. -/
  time_near : ∀ x ∈ chartBox G.grid, ∃ O C, IsOpen O ∧ x ∈ O ∧ IsCompact C ∧
    C ⊆ chartBox G.grid ∧ ∀ j, ∀ z ∈ Z j, (z.1.2, z.2.1) ∈ O →
      ((foot (g j) z).2, z.2.1) ∈ C
  /-- The margin is positive. -/
  margin_pos : ∀ s, 0 < δ s
  /-- The smoothed doubles surject onto the times over the enlarged intervals. -/
  cuts : ∀ j, ∀ z ∈ Z j, ∀ i b, z.1.2 i ∈
    Icc (G.grid.lo i b ((ExtSimplex.chart l).symm z.2.1) - δ z.2.1)
      (G.grid.hi i b ((ExtSimplex.chart l).symm z.2.1) + δ z.2.1) →
    ∀ w, ∃ u ∈ StrataCoords.tangent (Z j) z, CobordismLow.lastTimes M i u = w
  /-- Over `H` the doubles are kept. -/
  mem_iff_of_mem : ∀ (j : Fin (k + 1)), ∀ s ∈ H, ∀ e (t : I),
    (e, (s, t)) ∈ Z j ↔ (e, s) ∈ doubleSet (M := M) v j
  /-- At the end the smoothed doubles are smooth families. -/
  smooth_one : ∀ j : Fin (k + 1), IsSmoothFamilyOn (n - (j : ℕ))
    {q : ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) | (q.1, (q.2, (1 : I))) ∈ Z j} univ

variable (M) in
/-- The coordinates in the doubles of a point of a member. -/
def doubleCoords (e : Ambient n) : (Fin M → ℝ) × (Fin n → ℝ) :=
  (fun p ↦ e.1 (n + 2 + p), e.2)

/-- The point with coordinates `x` in the doubles over the stand-in of a point. -/
def overStandIn (e : Ambient n) (x : (Fin M → ℝ) × (Fin n → ℝ)) : Ambient n :=
  (fun p ↦ if p < n + 2 then e.1 p else extendZero M x.1 (p - (n + 2)), x.2)

open Classical in
variable (k) in
/-- The codimension written in the stand-in of a point. -/
def standInTag (e : Ambient n) : Fin (k + 1) :=
  if h : ∃ j : Fin (k + 1), e.1 0 = ((j : ℕ) : ℝ) then h.choose else 0

/-- A point with a stand-in has its tag. -/
theorem standInTag_eq {e : Ambient n} {j : Fin (k + 1)} (h : IsStandIn n j e.1) :
    standInTag k e = j := by
  have hex : ∃ j' : Fin (k + 1), e.1 0 = ((j' : ℕ) : ℝ) := ⟨j, h.tag⟩
  rw [standInTag, dif_pos hex]
  exact Fin.val_injective (Nat.cast_injective (hex.choose_spec.symm.trans h.tag))

variable (g : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) → (Fin M → ℝ) × (Fin n → ℝ))

/-- The foot of a point along a smoothing: the same stand-in over the foot of its coordinates. -/
def smoothingFoot (e : Ambient n) (q : ExtSimplex l × I) : Ambient n :=
  overStandIn e (foot (g (standInTag k e)) (doubleCoords M e, (ExtSimplex.chart l q.1, q.2)))

/-- The foot of a point with a stand-in. -/
theorem smoothingFoot_of_standIn {e : Ambient n} {j : Fin (k + 1)} (h : IsStandIn n j e.1)
    (q : ExtSimplex l × I) : smoothingFoot g e q =
      overStandIn e (foot (g j) (doubleCoords M e, (ExtSimplex.chart l q.1, q.2))) := by
  rw [smoothingFoot, standInTag_eq h]

variable (v : ExtSimplex l → ConfigMember X m K)
  (Z : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)))

/-- The members along a smoothing: the same intervals, and in each part the points with stand-ins
over the smoothed doubles whose feet are in the part. -/
def smoothingMember (q : ExtSimplex l × I) : FamilyMember n m K where
  lo := (v q.1).base.lo
  hi := (v q.1).base.hi
  part β := {e | (∀ p, n + 2 + M ≤ p → e.1 p = 0) ∧
    (∃ j : Fin (k + 1), IsStandIn n j e.1 ∧
      (doubleCoords M e, (ExtSimplex.chart l q.1, q.2)) ∈ Z j) ∧
    smoothingFoot g e q ∈ (v q.1).base.part β}

/-- The points of a part of a member along a smoothing, at a given tag. -/
theorem mem_smoothingMember_iff {q : ExtSimplex l × I} {β : Fin m} {e : Ambient n}
    {j : Fin (k + 1)} (h : IsStandIn n j e.1) (h0 : ∀ p, n + 2 + M ≤ p → e.1 p = 0) :
    e ∈ (smoothingMember g v Z q).part β ↔
      (doubleCoords M e, (ExtSimplex.chart l q.1, q.2)) ∈ Z j ∧
        smoothingFoot g e q ∈ (v q.1).base.part β := by
  refine ⟨fun ⟨_, ⟨j', hj', hZ⟩, hf⟩ ↦ ⟨?_, hf⟩, fun ⟨hZ, hf⟩ ↦ ⟨h0, ⟨j, h, hZ⟩, hf⟩⟩
  rwa [← standInTag_eq h, standInTag_eq hj']

variable (F : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) →
  (Fin M → ℝ) × (Fin n → ℝ))

/-- The moves of the folded points of the strata (`memberStrata`) by maps of the coordinates of the
doubles. A folded point has no stand-in and starts with these coordinates: see
`smoothingMove_coordPart`. -/
def smoothingMove (q : ExtSimplex l × I) (j : ℕ) (x : Ambient n) : Ambient n :=
  if h : j < k + 1 then
    inclLinear n M (F ⟨j, h⟩ (projLinear n M x, (ExtSimplex.chart l q.1, q.2)))
  else x

/-- The derivatives of the moves, as linear maps of vectors. -/
def smoothingMoveMap (q : ExtSimplex l × I) (j : ℕ) (x : Ambient n) :
    Ambient n →ₗ[ℝ] Ambient n :=
  if h : j < k + 1 then
    (inclLinear n M).toLinearMap ∘ₗ
      (fibreDeriv (F ⟨j, h⟩) (projLinear n M x, (ExtSimplex.chart l q.1, q.2))).toLinearMap ∘ₗ
      (projLinear n M).toLinearMap
  else LinearMap.id

/-- The move of a stratum. -/
theorem smoothingMove_coe (q : ExtSimplex l × I) (j : Fin (k + 1)) (x : Ambient n) :
    smoothingMove F q j x =
      inclLinear n M (F j (projLinear n M x, (ExtSimplex.chart l q.1, q.2))) :=
  dif_pos j.isLt

/-- Without its stand-in a point of a member is moved by its coordinates in the doubles. -/
theorem smoothingMove_coordPart (q : ExtSimplex l × I) (j : Fin (k + 1)) (e : Ambient n) :
    smoothingMove F q j (coordPart n e.1, e.2) =
      inclLinear n M (F j (doubleCoords M e, (ExtSimplex.chart l q.1, q.2))) :=
  smoothingMove_coe F q j _

/-- The linear map of a stratum. -/
theorem smoothingMoveMap_apply (q : ExtSimplex l × I) (j : Fin (k + 1)) (x w : Ambient n) :
    smoothingMoveMap F q j x w = inclLinear n M
      (fibreDeriv (F j) (projLinear n M x, (ExtSimplex.chart l q.1, q.2)) (projLinear n M w)) := by
  simp only [smoothingMoveMap, dif_pos j.isLt]
  rfl

end CobordismSingularities.Structured.Excision
