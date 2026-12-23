/-
The copies of the static construction of null caps and their disjointness from translates.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyInput
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Copies disjoint from their translates

A layout on a lifted capped body names finitely many copies of caps and children and moves, each
at a position in the deck group, with their numbers. The set made of them is disjoint from all its
nontrivial translates as soon as a number determines a position and three conditions hold: no copy
lies between the numbers of a move aiming at it, and of two sheets at a plumbing exactly one
covers the other, by a hole or by a small puncture.

## Main definitions

* `DiscEmbedding.CopyLayout`, `DiscEmbedding.CopyLayout.support`: the copies and their union.

## Main results

* `DiscEmbedding.CopyLayout.disjoint_smul_support`: the union is disjoint from its translates.
-/

open Set Complex
open scoped Pointwise

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E]

/-- The plumbing read from the other sheet. -/
def revSite {κ : Type*} : κ × ℂ × κ × ℂ × G × Bool → κ × ℂ × κ × ℂ × G × Bool
  | (k, x, k', y, g, b) => (k', y, k, x, g⁻¹, b)

/-- **A layout of copies** on a lifted capped body. -/
structure CopyLayout (A : CopyInput G E) where
  /-- The copies of caps. -/
  CapCopy : Type
  /-- The copies of children. -/
  StageCopy : Type
  /-- The moves. -/
  Move : Type
  /-- The cap of which a copy is taken. -/
  cap : CapCopy → Σ c, A.J c × Bool
  /-- The position of a copy of a cap. -/
  capPos : CapCopy → G
  /-- The offset of a copy of a cap. -/
  capVal : CapCopy → ℝ
  /-- The child of which a copy is taken. -/
  stage : StageCopy → A.ι × Bool
  /-- The position of a copy of a child. -/
  stagePos : StageCopy → G
  /-- The offset of a copy of a child. -/
  stageVal : StageCopy → ℝ
  /-- The copy in which the hole of a move lies. -/
  src : Move → CapCopy
  /-- The plumbing at which it lies. -/
  site : Move → (Σ c, A.J c × Bool) × ℂ × (Σ c, A.J c × Bool) × ℂ × G × Bool
  /-- The radius of the hole. -/
  r : Move → ℝ
  /-- The radius of the torus of the caps. -/
  p : Move → ℝ
  /-- The radius of the torus of the children. -/
  q : Move → ℝ
  /-- The place at which the meridian slides away. -/
  y₀ : Move → ℝ
  /-- The arc in the target cap along which the hole slides. -/
  arc : Move → Set ℂ
  /-- The arc in the child along which the meridian slides. -/
  path : ∀ m, Set (A.Ω₁ (site m).2.2.1.1)
  /-- The small punctures: the copy in which, the plumbing, the copy round which. -/
  Small : CapCopy → (Σ c, A.J c × Bool) × ℂ × (Σ c, A.J c × Bool) × ℂ × G × Bool → CapCopy → Prop
  /-- The offset of the root. -/
  a₀ : ℝ
  /-- The radius of the small punctures. -/
  ε : ℝ

namespace CopyLayout

variable {A : CopyInput G E} (L : CopyLayout A)

/-- The cap at which a move aims. -/
def target (m : L.Move) : Σ c, A.J c × Bool := (L.site m).2.2.1

/-- The position of a move: that of the sheet met at its hole. -/
def movePos (m : L.Move) : G := L.capPos (L.src m) * (L.site m).2.2.2.2.1

/-- The points of the disc kept by a copy of a cap. -/
def sheetDomain (i : L.CapCopy) : Set ℂ :=
  {x | ‖x‖ + L.capVal i ≤ 1 ∧ (∀ m, L.src m = i → L.r m ≤ squareNorm (x - (L.site m).2.1)) ∧
    ∀ s j, L.Small i s j →
      L.ε ≤ squareNorm (x - s.2.1 - sheetFlip s.2.2.2.2.2 (diagPoint (L.capVal j)))}

/-- The points of the child kept by a copy of it. -/
def stageDomain (i : L.StageCopy) : Set (A.Ω₁ (L.stage i)) :=
  {ω | ∀ s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), ∀ ρ ∈ Ico 0 A.δ,
    ω = A.rim (L.stage i) s ρ → L.stageVal i ≤ ρ}

/-- The pieces in the charts of caps: copies and slides of holes. -/
def capChartPart (g : G) (k : Σ c, A.J c × Bool) : Set (ℂ × ℂ) :=
  {u | (∃ i, L.capPos i = g ∧ L.cap i = k ∧ u.1 ∈ L.sheetDomain i ∧
      u.2 = diagPoint (L.capVal i)) ∨
    ∃ m, L.movePos m = g ∧ L.target m = k ∧ u.1 ∈ L.arc m ∧ ‖u.1‖ ≤ 1 ∧ squareNorm u.2 = L.r m}

/-- The pieces in the charts of children: copies, tori and slides of meridians. -/
def childChartPart (g : G) (c : A.ι × Bool) : Set (A.Ω₁ c × ℂ) :=
  {u | (∃ i, ∃ h : L.stage i = c, L.stagePos i = g ∧ u.1 ∈ h ▸ L.stageDomain i ∧
      u.2 = diagPoint (L.stageVal i)) ∨
    (∃ m, ∃ h : (L.target m).1 = c, L.movePos m = g ∧ ∃ z ∈ torusSquare,
      u.1 = h ▸ A.τ _ (L.target m).2.1 z ∧
        (z, u.2) ∈ bandTorus (L.target m).2.2 (L.r m) (L.p m)) ∨
    ∃ m, ∃ h : (L.target m).1 = c, L.movePos m = g ∧ u.1 ∈ h ▸ L.path m ∧
      squareNorm u.2 = L.p m}

/-- The pieces in the chart of the root: its copy, with the bands by which its second curves reach
their sides, and the tori. -/
def rootChartPart (g : G) : Set (A.Ω₀ × ℂ) :=
  {u | g = 1 ∧ (u.2 = diagPoint L.a₀ ∨
      ∃ i, ∃ z ∈ torusSquare, u.1 = A.σ i z ∧ (z, u.2) ∈ rootBand L.a₀) ∨
    ∃ m, L.movePos m = g ∧ ∃ z ∈ torusSquare, u.1 = A.σ (L.target m).1.1 z ∧
      (z, u.2) ∈ bandTorus (L.target m).1.2 (L.p m) (L.q m)}

/-- The union of all pieces. -/
def support : Set E :=
  (⋃ g, ⋃ k, (fun u => g • A.φ₂ k u) '' L.capChartPart g k) ∪
    (⋃ g, ⋃ c, (fun u => g • A.φ₁ c u) '' L.childChartPart g c) ∪
      ⋃ g, (fun u => g • A.φ₀ u) '' L.rootChartPart g

/-- The hole or a small puncture of the copy `i` at the plumbing covers the copy `j`. -/
def Covers (i : L.CapCopy) (s : (Σ c, A.J c × Bool) × ℂ × (Σ c, A.J c × Bool) × ℂ × G × Bool)
    (j : L.CapCopy) : Prop :=
  L.Small i s j ∨ ∃ m, L.src m = i ∧ L.site m = s ∧ L.capVal j < L.r m

/-- **The conditions on a layout.** -/
structure IsValid : Prop where
  /-- The punctures are not empty. -/
  ε_pos : 0 < L.ε
  /-- The offset of the root is small and positive. -/
  a₀_mem : L.a₀ ∈ Ioo 0 A.δ
  /-- The offsets of copies of caps are small and positive. -/
  capVal_mem : ∀ i, L.capVal i ∈ Ioo 0 A.δ
  /-- The offsets of copies of children are small and positive. -/
  stageVal_mem : ∀ i, L.stageVal i ∈ Ioo 0 A.δ
  /-- The numbers of a move increase. -/
  move_mem : ∀ m, 0 < L.r m ∧ L.r m < L.p m ∧ L.p m < L.q m ∧ L.q m < A.δ ∧
    A.δ ≤ L.y₀ m ∧ L.y₀ m < 1 / 2
  /-- A hole lies at a plumbing of its copy. -/
  site_mem : ∀ m, L.site m ∈ A.pairs ∧ (L.site m).1 = L.cap (L.src m)
  /-- In the box of a plumbing the arc of a move is the fibre ray of its copy. -/
  arc_box : ∀ m, ∀ s ∈ A.pairs, ∀ x ∈ L.arc m, s.1 = L.target m →
    squareNorm (x - s.2.1) < A.δ → s = revSite (L.site m) ∧
      (sheetFlip s.2.2.2.2.2 (x - s.2.1)).im = L.capVal (L.src m) ∧
      L.capVal (L.src m) ≤ (sheetFlip s.2.2.2.2.2 (x - s.2.1)).re
  /-- In the collar of the cap the arc is a ray at the angle `p`. -/
  arc_collar : ∀ m, ∀ s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), ∀ ρ ∈ Ico 0 A.δ,
    collarPoint s ρ ∈ L.arc m → s = L.p m ∧ L.p m ≤ ρ
  /-- Near curves the meridian slides away along its line. -/
  path_near : ∀ m j, ∀ z ∈ torusSquare, z ∈ nearCurves A.δ →
    A.τ (L.target m).1 j z ∈ L.path m → j = (L.target m).2.1 ∧
      acrossCoord (L.target m).2.2 z = L.y₀ m ∧ L.p m ≤ alongCoord (L.target m).2.2 z
  /-- In the collar of the child the slide is a ray at the angle `q`. -/
  path_collar : ∀ m, ∀ s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), ∀ ρ ∈ Ico 0 A.δ,
    A.rim (L.target m).1 s ρ ∈ L.path m → s = L.q m ∧ L.q m ≤ ρ
  /-- An offset determines the position. -/
  cap_cap : ∀ i j, L.capVal i = L.capVal j → L.capPos i = L.capPos j
  /-- An offset determines the position. -/
  cap_stage : ∀ i j, L.capVal i = L.stageVal j → L.capPos i = L.stagePos j
  /-- An offset determines the position. -/
  stage_stage : ∀ i j, L.stageVal i = L.stageVal j → L.stagePos i = L.stagePos j
  /-- The offset of the root determines the position. -/
  stage_root : ∀ i, L.stageVal i = L.a₀ → L.stagePos i = 1
  /-- A torus radius determines the position. -/
  cap_p : ∀ i m, L.capVal i = L.p m → L.capPos i = L.movePos m
  /-- A torus radius determines the position. -/
  stage_q : ∀ i m, L.stageVal i = L.q m → L.stagePos i = L.movePos m
  /-- The numbers of moves determine the position. -/
  move_move : ∀ m m', L.r m = L.r m' ∨ L.p m = L.p m' ∨ L.q m = L.q m' →
    L.movePos m = L.movePos m'
  /-- The kinds of numbers differ. -/
  ne_of_kind : ∀ m, L.a₀ ≠ L.q m ∧ L.a₀ ≠ L.p m ∧ (∀ i, L.capVal i ≠ L.r m) ∧
    ∀ i, L.stageVal i ≠ L.p m
  /-- No copy of the target lies between a hole and its torus. -/
  not_between : ∀ m i, L.cap i = L.target m → ¬(L.r m ≤ L.capVal i ∧ L.capVal i ≤ L.p m)
  /-- No copy of the parent of the target lies between the two tori of a move. -/
  not_between_stage : ∀ m i, L.stage i = (L.target m).1 →
    ¬(L.p m ≤ L.stageVal i ∧ L.stageVal i ≤ L.q m)
  /-- Of two sheets of different translates at a plumbing one covers the other. -/
  covers : ∀ s ∈ A.pairs, ∀ i j, L.cap i = s.1 → L.cap j = s.2.2.1 →
    L.capPos j ≠ L.capPos i * s.2.2.2.2.1 → L.Covers i s j ∨ L.Covers j (revSite s) i
  /-- Two holes at one plumbing do not cover one another. -/
  not_both : ∀ m m', L.site m' = revSite (L.site m) →
    ¬(L.capVal (L.src m') ≤ L.r m ∧ L.capVal (L.src m) ≤ L.r m')

end CopyLayout

end DiscEmbedding
