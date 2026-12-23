import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthData
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Rows
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Narrow

/-!
# The form of a birth

A part has the form of a birth with axis `p` when it has a patch in which the last time is a
function with a fold along the axis of `p` on all of the coordinates, the times of the rows up to
`p` are the coordinates moved along the axis, the last of them being `p` itself, and the data at
the points of the axis lie in a given condition also with the second derivative along the axis
shrunk towards zero.

The form passes to pieces and to open parts.

## Main definitions

* `CobordismGeneral.Generation.IsTimedCoord`: the coordinates with a time.
* `CobordismGeneral.Generation.IsBirthChart p Q σ W dom φ F sh`: a chart of the form.
* `CobordismGeneral.Generation.birthFormPart p Q`: the form as a condition on parts.

## Main results

* `CobordismGeneral.Generation.IsBirthChart.piece`, `IsBirthChart.restrict`.
* `CobordismGeneral.Generation.birthFormPart_mono`, `birthFormPart_univ`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {n N : ℕ}

/-- A coordinate is timed when it is one of those up to the axis and its row has a time: only
the first one at the top index has none. -/
def IsTimedCoord (p i : Fin (n + 1)) : Prop :=
  i ≤ p ∧ (p : ℕ) + 1 ≤ n + i

variable {m m' : ℕ} {k k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- A chart of the form of a birth with axis `p` and condition `Q`: a patch, the last time `F` and
the shift `sh` of the rows along the axis. -/
structure IsBirthChart (p : Fin (n + 1)) (Q : CriticalData (n + 1) → Prop)
    (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a)
    (W : Set (Point (n + 1) a.len))
    (dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len))
    (φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1))
    (F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ)
    (sh : ℝ × Canon.TopologicalSimplex a.len → Coord (n + 1)) : Prop where
  /-- The map is a patch of the part. -/
  isPatch : IsPatchOf σ.family.total W dom φ
  /-- The function is smooth along the fibres. -/
  smooth : IsSmoothAlongFibres F univ
  /-- The shift is smooth along the fibres. -/
  smooth_shift : IsSmoothAlongFibres sh univ
  /-- The function has a fold along the axis. -/
  isAxisFunction : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p
  /-- The axis itself is not moved. -/
  shift_axis : ∀ z, sh z p = 0
  /-- The last time is the function. -/
  last : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q
  /-- The times of the rows are the coordinates up to the axis, moved along it. -/
  row : ∀ q ∈ dom, ∀ i : Fin ((p : ℕ) + 1), (p : ℕ) + 1 ≤ n + i →
    (φ q).2 (rowDir i) = q.1 (i.castLE p.isLt) + sh (q.1 p, q.2) (i.castLE p.isLt)
  /-- The data on the axis, with the second derivative along it shrunk, lie in the condition. -/
  data : ∀ q ∈ dom, q.1 = Pi.single p (q.1 p) → ∀ x : σ.family.total,
    inclPoint N (φ q, q.2) = x.1 → ∀ M : Fin (n + 1) → Coord (n + 1),
      (∀ i, inclLinear (n + 1) N (fibreDeriv φ q (M i)) = (value σ x).1 i) →
        ∀ c ∈ uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)),
          Q (ofJet (axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
            ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ q)) M
            (value σ x).2 c))

variable {p : Fin (n + 1)} {Q : CriticalData (n + 1) → Prop} {i : ℕ}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m' k' b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {W : Set (Point (n + 1) a.len)} {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ}
  {sh : ℝ × Canon.TopologicalSimplex a.len → Coord (n + 1)}

/-- A chart of the form restricts to an open part of its part. -/
theorem IsBirthChart.restrict (h : IsBirthChart p Q σ W dom φ F sh)
    {W' : Set (Point (n + 1) a.len)} (hW : IsOpen W') (hle : W' ∩ σ.family.total ⊆ W) :
    IsBirthChart p Q σ W' (dom ∩ (fun q ↦ inclPoint N (φ q, q.2)) ⁻¹' W') φ F sh where
  isPatch := h.isPatch.restrict hW hle
  smooth := h.smooth
  smooth_shift := h.smooth_shift
  isAxisFunction := h.isAxisFunction
  shift_axis := h.shift_axis
  last q hq := h.last q hq.1
  row q hq := h.row q hq.1
  data q hq := h.data q hq.1

/-- A chart of the form passes to pieces. -/
theorem IsBirthChart.piece (h : IsBirthChart p Q σ W dom φ F sh) (hτ : Stage.IsPiece i σ τ u) :
    IsBirthChart p Q τ ((fun q : Point (n + 1) b.len ↦ ((q.1, u q.2) : Point (n + 1) a.len)) ⁻¹' W)
      {q | (q.1, u q.2) ∈ dom ∧ inclPoint N (φ (q.1, u q.2), q.2) ∈ τ.family.total}
      (fun q ↦ φ (q.1, u q.2)) (fun q ↦ F (q.1, u q.2)) (fun z ↦ sh (z.1, u z.2)) where
  isPatch := h.isPatch.piece hτ
  smooth := (h.smooth.pullback u.continuous).mono fun _ _ ↦ trivial
  smooth_shift := (h.smooth_shift.pullback u.continuous).mono fun _ _ ↦ trivial
  isAxisFunction s := h.isAxisFunction (u s)
  shift_axis z := h.shift_axis _
  last q hq := h.last _ hq.1
  row q hq := h.row _ hq.1
  data q hq hax x hx M hM := by
    have he : value τ x = value σ ⟨(x.1.1, u x.1.2), hτ.mem_total x.1 x.2⟩ := hτ.value_eq x.1 x.2
    rw [he] at hM ⊢
    refine h.data (q.1, u q.2) hq.1 hax _ ?_ M hM
    change inclPoint N (φ (q.1, u q.2), u q.2) = (x.1.1, u x.1.2)
    rw [← hx]
    simp [inclPoint_eq]

/-- The parts with the form of a birth with axis `p` and condition `Q`. -/
def birthFormPart (p : Fin (n + 1)) (Q : CriticalData (n + 1) → Prop) :
    Tower.PartProperty (labelType (n + 1)) :=
  fun _ _ a σ W ↦ ∃ (N : ℕ) (dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len))
    (φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1))
    (F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ)
    (sh : ℝ × Canon.TopologicalSimplex a.len → Coord (n + 1)),
      IsBirthChart p Q σ W dom φ F sh

/-- A piece of a part with the form has it again. -/
theorem birthFormPart_piece (hτ : Stage.IsPiece i σ τ u) (h : birthFormPart p Q σ W) :
    birthFormPart p Q τ
      ((fun q : Point (n + 1) b.len ↦ ((q.1, u q.2) : Point (n + 1) a.len)) ⁻¹' W) := by
  obtain ⟨N, dom, φ, F, sh, h⟩ := h
  exact ⟨N, _, _, _, _, h.piece hτ⟩

variable (σ)

/-- The form passes to smaller open sets. -/
theorem birthFormPart_mono (W W' : Set (Point (n + 1) a.len)) (hW' : IsOpen W') (hle : W' ⊆ W)
    (h : birthFormPart p Q σ W) : birthFormPart p Q σ W' := by
  obtain ⟨N, dom, φ, F, sh, h⟩ := h
  exact ⟨N, _, φ, F, sh, h.restrict hW' (inter_subset_left.trans hle)⟩

/-- The form on a set containing the family is the form on everything. -/
theorem birthFormPart_univ (W : Set (Point (n + 1) a.len)) (hW : σ.family.total ⊆ W)
    (h : birthFormPart p Q σ W) : birthFormPart p Q σ univ := by
  obtain ⟨N, dom, φ, F, sh, h⟩ := h
  exact ⟨N, _, φ, F, sh, h.restrict isOpen_univ (inter_subset_right.trans hW)⟩

end CobordismGeneral.Generation
