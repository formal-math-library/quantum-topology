/-
Colourings of framed tangles with a vertical part.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Pieces
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Vertical

/-!
# Colourings along vertical lines

A colouring of a framed tangle is constant along vertical lines.  Hence it does not matter for the
colourings how long a vertical part of a tangle is.

## Main definitions

* `FieldTheoryResults.FramedCurves.Presses ψ s M L`: the map `ψ` of the heights presses the vertical part of
  `M` at the heights in `s`, and `L` contains the result.

## Main results

* `FieldTheoryResults.FramedCurves.Presses.isRow`: the rows of `M` are rows of `L`.
* `FieldTheoryResults.FramedCurves.Presses.colour_eq`: colourings are constant along the vertical lines.
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b c d w : List Bool} {L : FramedCurves k a b} {M : FramedCurves k c d}
  {S : Type*} [MulAction ℤˣ S] {ψ : ℝ → ℝ} {s : Set ℝ}

theorem sameRow_mapCoord (x : EuclideanSpace ℝ (Fin (k + 2))) : SameRow (mapCoord height ψ x) x :=
  fun i => mapCoord_of_ne (Fin.castSucc_ne_last i) x

/-- A vertical line. -/
theorem continuous_line (x : EuclideanSpace ℝ (Fin (k + 2))) :
    Continuous fun u : ℝ => mapCoord height (fun _ => u) x :=
  (PiLp.continuous_toLp 2 fun _ => ℝ).comp (continuous_const.update height continuous_id)

/-- The framed tangle `M` is vertical at the heights in `s`.  The map `ψ` changes only these
heights, and `L` agrees with `M` at its values. -/
structure Presses (ψ : ℝ → ℝ) (s : Set ℝ) (M : FramedCurves k c d) (L : FramedCurves k a b) :
    Prop where
  continuous : Continuous ψ
  mapsTo : MapsTo ψ (Icc 0 1) (Icc 0 1)
  ordConnected : s.OrdConnected
  isStandard : ∃ w, IsStandard M.carrier M.frameAt s w
  eq_or_mem (r) : ψ r = r ∨ r ∈ s ∧ ψ r ∈ s
  agree (x) (hx : x height ∈ range ψ) : (x ∈ L.carrier ↔ x ∈ M.carrier) ∧
    (x ∈ L.carrier → L.frameAt x = M.frameAt x)

namespace Presses

variable (h : Presses ψ s M L)

include h

theorem mem_iff (x : EuclideanSpace ℝ (Fin (k + 2))) :
    (x ∈ M.carrier ↔ mapCoord height ψ x ∈ M.carrier) ∧
      (x ∈ M.carrier → M.frameAt x = M.frameAt (mapCoord height ψ x)) := by
  rcases h.eq_or_mem (x height) with h1 | ⟨h1, h2⟩
  · rw [(sameRow_mapCoord x).eq (by rw [mapCoord_self, h1])]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  · obtain ⟨w, hw⟩ := h.isStandard
    have h3 := hw.sameRow (fun i => (sameRow_mapCoord x i).symm) h1 (by rwa [mapCoord_self])
    exact ⟨h3.1, fun hx => (h3.2 hx).1⟩

theorem keepsBases : KeepsBases (mapCoord height ψ) M L where
  continuous := continuous_mapCoord h.continuous
  mem x hx _ := (h.agree _ ⟨_, (mapCoord_self x).symm⟩).1.2 ((h.mem_iff x).1.1 hx)
  height_mem x _ hx := by
    rw [mapCoord_self]
    exact h.mapsTo hx
  frameAt_eq x hx _ := by
    have h1 := h.agree (mapCoord height ψ x) ⟨_, (mapCoord_self x).symm⟩
    rw [h1.2 (h1.1.2 ((h.mem_iff x).1.1 hx)), (h.mem_iff x).2 hx]

theorem exists_map_eq {z : lifts L} (hz : ψ (z.1.1 height) = z.1.1 height) :
    ∃ y, h.keepsBases.map y = z := by
  have h1 := h.agree z.1.1 ⟨_, hz⟩
  refine ⟨⟨z.1, h1.1.1 z.2.1, z.2.2.1, by rw [← h1.2 z.2.1]; exact z.2.2.2⟩,
    Subtype.ext (Prod.ext ?_ rfl)⟩
  exact (sameRow_mapCoord _).eq ((mapCoord_self _).trans hz)

/-- Rows are pressed to rows. -/
theorem isRow {t : ℝ} {l : List (lifts M)} (hl : IsRow M t w l) :
    IsRow L (ψ t) w (l.map h.keepsBases.map) := by
  refine hl.map _ (mapCoord_of_ne row_ne_height) fun x hx => ⟨fun ht => ?_, ?_⟩
  · have h1 : mapCoord height ψ (mapCoord height (fun _ => t) x) = x :=
      SameRow.eq (fun i => (sameRow_mapCoord _ i).trans (sameRow_mapCoord _ i))
        (by rw [mapCoord_self, mapCoord_self, ht])
    refine ⟨_, (h.mem_iff _).1.2 ?_, mapCoord_self x, h1⟩
    rw [h1]
    exact (h.agree x ⟨t, ht.symm⟩).1.1 hx
  · rintro ⟨y, -, rfl, rfl⟩
    exact mapCoord_self y

/-- Colourings are constant along vertical lines. -/
theorem colour_eq (C : Colouring M S) {y y' : lifts M}
    (e : h.keepsBases.map y = h.keepsBases.map y') : C.colour y = C.colour y' := by
  have e1 : mapCoord height ψ y.1.1 = mapCoord height ψ y'.1.1 :=
    congrArg (fun z : lifts L => z.1.1) e
  have e2 : y.1.2 = y'.1.2 := congrArg (fun z : lifts L => z.1.2) e
  have h1 : SameRow y.1.1 y'.1.1 := fun i => by
    rw [← sameRow_mapCoord (ψ := ψ) y.1.1 i, e1]
    exact sameRow_mapCoord _ i
  have h2 : ψ (y.1.1 height) = ψ (y'.1.1 height) := by
    rw [← mapCoord_self (φ := ψ), e1, mapCoord_self]
  by_cases h3 : y.1.1 height = y'.1.1 height
  · exact congrArg C.colour (Subtype.ext (Prod.ext (h1.eq h3) e2))
  have h4 : y.1.1 height ∈ s ∧ y'.1.1 height ∈ s := by
    rcases h.eq_or_mem (y.1.1 height) with h4 | ⟨h4, h4'⟩ <;>
    rcases h.eq_or_mem (y'.1.1 height) with h5 | ⟨h5, h5'⟩
    · exact absurd (h4.symm.trans (h2.trans h5)) h3
    · exact ⟨h4 ▸ h2 ▸ h5', h5⟩
    · exact ⟨h4, h5 ▸ h2 ▸ h4'⟩
    · exact ⟨h4, h5⟩
  obtain ⟨w, hw⟩ := h.isStandard
  let γ : uIcc (y.1.1 height) (y'.1.1 height) → lifts M := fun u =>
    ⟨(mapCoord height (fun _ => u.1) y.1.1, y.1.2), by
      have h6 := hw.sameRow (fun i => (sameRow_mapCoord (ψ := fun _ => u.1) y.1.1 i).symm) h4.1 (by
        rw [mapCoord_self]
        exact h.ordConnected.uIcc_subset h4.1 h4.2 u.2)
      refine ⟨h6.1.1 y.2.1, ?_, ?_⟩
      · rw [mapCoord_self]
        exact ordConnected_Icc.uIcc_subset y.2.2.1 y'.2.2.1 u.2
      · rw [← (h6.2 y.2.1).1]
        exact y.2.2.2⟩
  have hγ : Continuous γ := (((continuous_line y.1.1).comp continuous_subtype_val).prodMk
    continuous_const).subtype_mk _
  have : PreconnectedSpace (uIcc (y.1.1 height) (y'.1.1 height)) :=
    Subtype.preconnectedSpace isPreconnected_uIcc
  have h7 : ∀ {z : lifts M} (hz : z.1.1 height ∈ uIcc (y.1.1 height) (y'.1.1 height)),
      SameRow y.1.1 z.1.1 → y.1.2 = z.1.2 → γ ⟨_, hz⟩ = z := fun {z} hz h8 h9 => by
    have h10 : mapCoord height (fun _ => z.1.1 height) y.1.1 = z.1.1 :=
      SameRow.eq (fun i => (sameRow_mapCoord _ i).trans (h8 i)) (mapCoord_self y.1.1)
    exact Subtype.ext (Prod.ext h10 h9)
  exact (congrArg C.colour (h7 left_mem_uIcc (fun _ => rfl) rfl)).symm.trans
    (((C.isLocallyConstant.comp_continuous hγ).apply_eq_of_preconnectedSpace _ _).trans
      (congrArg C.colour (h7 right_mem_uIcc h1 e2)))

end Presses

end FieldTheoryResults.FramedCurves
