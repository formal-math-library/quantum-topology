import Canon.Bridge.Proofs.ShadowStateSum.Rows.Walk

/-!
# The steps on the bundle of a singular germ

Between the core of its vertex and its edge the bundle of three of a germ passes a list of steps,
from the core outwards: thetas, crosses of the first two or the last two legs, and thetas with a
sector on their first leg.  Two crosses make a turn, so three turns bring each leg first once, and
the listing of the second end of an edge is reached by at most three crosses more.

## Main definitions

* `Canon.ShadowRow.GermStep`, `Canon.ShadowRow.GermState`: the steps and the bundles between them.
* `Canon.ShadowRow.HasSector`: a sector starts at a leg.
* `Canon.ShadowRow.relistSteps`, `Canon.ShadowRow.stepList`, `Canon.ShadowRow.germSteps`: the
  lists of steps.
* `Canon.ShadowRow.stateAt`: the bundle on the core's side of a step.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex

namespace Canon.ShadowRow

/-- The steps on a bundle of three. -/
inductive GermStep
  | theta
  | cross (high : Bool)
  | mid
  deriving DecidableEq

/-- A bundle between two steps: its legs in order, and those whose sector lies further out. -/
structure GermState where
  /-- The leg at a place. -/
  order : Fin 3 → Fin 3
  /-- The legs whose sector lies between this bundle and the edge. -/
  passed : Fin 3 → Bool

/-- The bundle on the core's side of a step from that on the other side. -/
def GermStep.apply : GermStep → GermState → GermState
  | theta, s => s
  | cross high, s => ⟨s.order ∘ cond high (Equiv.swap 0 1) (Equiv.swap 1 2), s.passed⟩
  | mid, s => ⟨s.order, Function.update s.passed (s.order 0) true⟩

/-- A turn, from the core outwards. -/
def turnSteps : List GermStep := [.cross false, .cross true]

/-- The crosses that bring the listing `π` to the listing in order, from the core outwards. -/
def relistSteps (π : Fin 3 → Fin 3) : List GermStep :=
  if π = ![0, 1, 2] then []
  else if π = ![1, 0, 2] then [.cross true]
  else if π = ![0, 2, 1] then [.cross false]
  else if π = ![2, 0, 1] then [.cross false, .cross true]
  else if π = ![1, 2, 0] then [.cross true, .cross false]
  else [.cross true, .cross false, .cross true]

/-- The steps of a germ, from the core to the edge: `turned` at the core, the legs with sectors
`sectors`, the listing `π` at the edge. -/
def stepList (turned : Bool) (sectors : Fin 3 → Bool) (π : Fin 3 → Fin 3) : List GermStep :=
  let midStep := fun i ↦ cond (sectors i) [GermStep.mid] []
  .theta :: cond turned turnSteps [] ++ turnSteps ++ midStep 2 ++ turnSteps ++ midStep 1 ++
    turnSteps ++ midStep 0 ++ relistSteps π ++ [.theta]

/-- The bundle on the core's side of the step `j` of a list, from that at the edge. -/
def stateFrom (L : List GermStep) (π : Fin 3 → Fin 3) (j : ℕ) : GermState :=
  (L.drop j).foldr GermStep.apply ⟨π, fun _ ↦ false⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  (ε : T.RegionOrientation) (F : T.GermFrame)

/-- A leg of the germ `v x` starts a sector with nodes. -/
def HasSector (v x : E) (i : Fin 3) : Prop :=
  ε.toFun ![v, x, F.side v x i] = 1 ∧ 0 < sectorLength ε v (F.side v x i)

open Classical in
/-- The listing of the legs of the germ `v x` at its edge: that of the frame at the first end, the
mirror of that of the first end at the second. -/
def edgeOrder (v x : E) : Fin 3 → Fin 3 :=
  if F.isFirst v x then id
  else fun k ↦ Function.invFun (F.side v x) (F.side x v k.rev)

/-- The germ `v x` is the third or the fourth at a true vertex, which the core takes turned. -/
def IsTurnedGerm (v x : E) : Prop :=
  (T.branches v).ncard = 4 ∧ ∃ p : Fin 4, 2 ≤ p ∧ F.quadNumbering v p = x

open Classical in
/-- The steps of the germ `v x`, from the core to the edge. -/
def germSteps (v x : E) : List GermStep :=
  stepList (decide (IsTurnedGerm F v x)) (fun i ↦ decide (HasSector ε F v x i)) (edgeOrder F v x)

/-- The bundle on the core's side of the step `j`; at the length of the list it is the edge's. -/
def stateAt (v x : E) (j : ℕ) : GermState :=
  stateFrom (germSteps ε F v x) (edgeOrder F v x) j

end Canon.ShadowRow
