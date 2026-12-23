/-
Figures put inside the band of a band layout.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.LayoutSplice
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandEdge

/-!
# Figures inside a band

A part of the sheet of a band layout and of another sheet is the outside of the band
`|a| ≤ 1/4`.  A figure inside the band has pieces and segments off this part and two exits, each
with a line, read by the height, which continues into the arc on its side of the band.

## Main definitions

* `DefectTQFT.FRS.BandFill`: such figures.
* `DefectTQFT.FRS.bandLineSpan`: the heights on a line.
-/

open CategoryTheory RibbonGraphB Set
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The heights on the line to the side `b` from the height `t`, up to the edge of the band. -/
def bandLineSpan (t : Bool → ℝ) (b : Bool) : Set ℝ :=
  {a | side b * t b ≤ side b * a ∧ side b * a < 1}

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

/-- The end of a new segment on a line: a slot of the edge, or the upper end of the segment across
the band. -/
def BandLayout.lineStop (B : BandLayout hf D) : Option Bool → ℝ
  | none => -1 / 2 - B.edge.piece.a 1
  | some b => if b then B.height 1 else -1 / 2 + B.edge.piece.a 0

/-- Pieces and segments on `Y` off the image of the outside of the band, two exits of them, and
lines from these to the arc. -/
structure BandFill (B : BandLayout hf D) (P : SheetPart X Y)
    (hc : range B.collar.map ⊆ P.toPart.source) where
  source_eq : P.toPart.source = B.outside
  /-- The set. -/
  carrier : Set Y.carrier
  boundary_subset : (𝓡∂ 2).boundary Y.carrier ⊆ carrier
  faces : ∀ y ∉ carrier, Nonempty (connectedComponentIn carrierᶜ y ≃ₜ ℝ × ℝ)
  mem_iff : ∀ x ∈ B.outside, P.toPart x ∈ carrier ↔ x ∈ B.layout.carrier
  /-- The places inside. -/
  Inner : Type
  [fintypeInner : Fintype Inner]
  /-- Their numbers of rays. -/
  size : Inner → ℕ
  /-- Their points. -/
  point : Inner → Y.carrier
  /-- Their discs. -/
  disc : Inner → Net.Disc Y.carrier
  /-- Their rays. -/
  angle : ∀ n, Fin (size n) → ℝ → ℝ
  /-- Their regions. -/
  region : Inner → Set Y.carrier
  /-- Their bulk insertions. -/
  marks : Inner → Set Y.Bulk
  /-- Their pieces. -/
  piece : ∀ n, Piece (P.mapCollar B.collar hc) carrier (region n) (marks n) (point n) (disc n)
    (angle n)
  centre : ∀ n, (disc n).centrePt = point n
  injective_point : Function.Injective point
  star : ∀ n, Net.IsStar carrier (disc n) (angle n)
  region_apart : ∀ n n', n ≠ n' → Disjoint (region n) (region n')
  region_outside : ∀ n, Disjoint (region n) P.toPart.target
  disc_outside : ∀ n, Disjoint (disc n).carrier P.toPart.target
  bulk_iff : ∀ b, b ∈ range P.bulk ↔ ∀ n, b ∉ marks n
  bulk_unique : ∀ n n' b, b ∈ marks n → b ∈ marks n' → n = n'
  /-- The segments inside. -/
  InnerSeg : Type
  [fintypeInnerSeg : Fintype InnerSeg]
  /-- Their curves. -/
  curve : InnerSeg → ℝ → Y.carrier
  /-- The rays of their ends. -/
  slot : InnerSeg × Bool → Σ n, Fin (size n)
  /-- The rays on which the lines start. -/
  exit : Bool → Σ n, Fin (size n)
  slot_injective : Function.Injective slot
  exit_injective : Function.Injective exit
  range_slot : range slot = (range exit)ᶜ
  smooth : ∀ σ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (curve σ) (Icc 0 1)
  regular : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve σ) (Icc 0 1) s 1 ≠ 0
  injective : ∀ σ σ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    curve σ s = curve σ' s' → σ = σ' ∧ s = s'
  curve_mem : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∈ carrier ∧
    curve σ s ∈ (𝓡∂ 2).interior Y.carrier ∧ curve σ s ∉ range point ∧
    curve σ s ∉ P.toPart.target
  curve_point : ∀ σ e, curve σ (level e) = (disc (slot (σ, e)).1).rayCurve (angle _)
    (slot (σ, e)).2 ((piece (slot (σ, e)).1).a (slot (σ, e)).2)
  velocity : ∀ σ e, ∃ t > (0 : ℝ), -outward e •
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve σ) (Icc 0 1) (level e) 1 :
      EuclideanSpace ℝ (Fin 2)) = t •
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      ((disc (slot (σ, e)).1).rayCurve (angle _) (slot (σ, e)).2)
      (Icc 0 (disc (slot (σ, e)).1).radius) ((piece (slot (σ, e)).1).a (slot (σ, e)).2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))
  directed : ∀ σ e, (piece (slot (σ, e)).1).out (slot (σ, e)).2 = !e
  tail : ∀ n σ, ∀ s ∈ Icc (0 : ℝ) 1, curve σ s ∈ (disc n).carrier →
    ∃ e j, slot (σ, e) = ⟨n, j⟩ ∧ ∃ ρ ∈ Icc ((piece n).a j) (disc n).radius,
      curve σ s = (disc n).rayCurve (angle n) j ρ ∧
      ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc ((piece n).a j) ρ,
        curve σ s' = (disc n).rayCurve (angle n) j ρ'
  /-- The heights at which the lines start. -/
  top : Bool → ℝ
  top_lt : ∀ b, side b * top b < 1 / 4
  /-- The lines. -/
  line : Bool → ℝ → Y.carrier
  line_smooth : ∀ b, ∀ a ∈ bandLineSpan top b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (line b) a
  line_regular : ∀ b, ∀ a ∈ bandLineSpan top b,
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (line b) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0
  line_injective : ∀ b b', ∀ a ∈ bandLineSpan top b, ∀ a' ∈ bandLineSpan top b',
    line b a = line b' a' → b = b' ∧ a = a'
  line_mem : ∀ b, ∀ a ∈ bandLineSpan top b, line b a ∈ carrier ∧
    line b a ∈ (𝓡∂ 2).interior Y.carrier ∧ line b a ∉ range point
  line_ne_curve : ∀ b, ∀ a ∈ bandLineSpan top b, ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, line b a ≠ curve σ s
  line_outside : ∀ b, ∀ a ∈ bandLineSpan top b, side b * a ≤ 1 / 4 → line b a ∉ P.toPart.target
  line_old : ∀ b a, side b * a ∈ Ioo (1 / 4) 1 → line b a = P.toPart (B.arc a)
  exit_out : ∀ b, (piece (exit b).1).out (exit b).2 = true
  exit_point : ∀ b, line b (top b) =
    (disc (exit b).1).rayCurve (angle _) (exit b).2 ((piece (exit b).1).a (exit b).2)
  exit_velocity : ∀ b, ∃ t > (0 : ℝ), side b •
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (line b) (top b) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = t •
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((disc (exit b).1).rayCurve (angle _) (exit b).2)
      (Icc 0 (disc (exit b).1).radius) ((piece (exit b).1).a (exit b).2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))
  exit_tail : ∀ n b, ∀ a ∈ bandLineSpan top b, line b a ∈ (disc n).carrier →
    ∃ j, exit b = ⟨n, j⟩ ∧ ∃ ρ ∈ Icc ((piece n).a j) (disc n).radius,
      line b a = (disc n).rayCurve (angle n) j ρ ∧
      ∀ a' ∈ uIcc (top b) a, ∃ ρ' ∈ Icc ((piece n).a j) ρ,
        line b a' = (disc n).rayCurve (angle n) j ρ'
  cover : ∀ y ∈ carrier, y ∉ P.toPart.target →
    (∃ n, y = point n) ∨
    (∃ n j, ∃ ρ ∈ Ioo 0 ((piece n).a j), y = (disc n).rayCurve (angle n) j ρ) ∨
    (∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, curve σ s = y) ∨
    ∃ b, ∃ a ∈ bandLineSpan top b, side b * a ≤ 1 / 4 ∧ line b a = y

namespace BandFill

variable {B : BandLayout hf D} {P : SheetPart X Y} {hc : range B.collar.map ⊆ P.toPart.source}
  (F : BandFill B P hc)

instance instFintypeInner : Fintype F.Inner := F.fintypeInner

instance instFintypeInnerSeg : Fintype F.InnerSeg := F.fintypeInnerSeg

omit [RightRigidCategory C] in
include F in
theorem mem_source {x : X.carrier} (h : x ∈ B.outside) : x ∈ P.toPart.source :=
  F.source_eq.symm ▸ h

omit [RightRigidCategory C] in
include F in
theorem mem_target {x : X.carrier} (h : x ∈ B.outside) : P.toPart x ∈ P.toPart.target :=
  P.toPart.map_source (F.mem_source h)

omit [RightRigidCategory C] in
include F in
theorem eq_of_apply_eq {x x' : X.carrier} (h : x ∈ B.outside) (h' : x' ∈ B.outside)
    (e : P.toPart x = P.toPart x') : x = x' :=
  P.toPart.injOn (F.mem_source h) (F.mem_source h') e

/-- The side of a line to be run through. -/
def lineSide (o : Option Bool) : Bool :=
  o.getD false

/-- The start of a new segment on a line: the lower end of the segment across the band, or an
exit. -/
def lineStart : Option Bool → ℝ
  | none => B.height 0
  | some b => F.top b

omit [RightRigidCategory C] in
theorem edge_a_mem (j : Fin 2) : B.edge.piece.a j ∈ Ioo (0 : ℝ) (1 / 8) :=
  B.edge.radius_eq ▸ B.edge.piece.a_mem j

omit [RightRigidCategory C] in
/-- The heights of a new segment on a line lie on it. -/
theorem between_mem_bandLineSpan (o : Option Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    between (F.lineStart o) (B.lineStop o) s ∈ bandLineSpan F.top (lineSide o) := by
  have h0 := B.height_zero
  have h1 := B.height_one
  have ha0 := (edge_a_mem (B := B) 0)
  have ha1 := (edge_a_mem (B := B) 1)
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  have hs' := between_mem_uIcc (lo := F.lineStart o) (hi := B.lineStop o) hs
  rcases o with _ | _ | _ <;>
    simp only [lineStart, BandLayout.lineStop, lineSide, Option.getD, bandLineSpan,
    side, mem_ofPred_eq, if_true, Bool.false_eq_true, if_false] at hs' ⊢ <;>
    rcases mem_uIcc.1 hs' with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, ha0.1, ha0.2, ha1.1, ha1.2]

end BandFill

end DefectTQFT.FRS

end
