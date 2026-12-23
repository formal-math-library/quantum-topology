/-
The diagram that a cube shows over a straight row.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Substitution

/-!
# The diagram of a cube over a straight row

A cube stands on a straight row of ribbons.  Whatever graphs in space show one and the same thing
in the cube, isotopies inside it bring them into general position together: then they show one
diagram there, and it begins with the row.

## Main results

* `Canon.Skein.RibbonTangle.disjoint_column_cube`
* `Canon.Skein.RibbonTangle.IsCollared.exists_diagram`
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A column that stays below the cube or above it misses the open cube. -/
theorem disjoint_column_cube {a b : ℝ} (h : b ≤ -1 ∨ 1 ≤ a) :
    Disjoint (columnBox a b) modelBox := by
  refine disjoint_left.2 fun z ⟨_, _, hza, hzb⟩ hz => ?_
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz 1)
  exact h.elim (fun h => (hzb.trans h).not_gt h₁) fun h => (h.trans hza).not_gt h₂

/-- The whole picture is carried to itself by the identity. -/
private theorem map_id_eq (P : SpacePicture κ Coupon) : P.map id = P := by
  simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id,
    RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour]

/-- **One diagram over a row.**  Under a collared graph runs a straight row.  All graphs that show
in the cube what this one shows are moved, inside the open cube only, to graphs that draw there one
common diagram out of the row. -/
theorem IsCollared.exists_diagram {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {δ : ℝ}
    (hT : IsCollared id T δ) {t : List (TangleEnd κ)} {x : Fin t.length → ℝ}
    (hrow : IsStraightRow (RibbonPicture.ofGraph T.1) t x (-(1 + δ)) (-1)) :
    ∃ d : SlicedTangle κ Coupon t [], ∀ S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
      (RibbonPicture.ofGraph S.1).restrict closedBox =
          (RibbonPicture.ofGraph T.1).restrict closedBox →
        ∃ S' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space, S.IsIsotopic S' ∧
          IsDrawing ((RibbonPicture.ofGraph S'.1).restrict closedBox) d ∧
          ∀ U : Set Space, Disjoint U modelBox →
            (RibbonPicture.ofGraph S'.1).restrict U = (RibbonPicture.ofGraph S.1).restrict U := by
  let Same := {S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space //
    (RibbonPicture.ofGraph S.1).restrict (id '' closedBox) =
      (RibbonPicture.ofGraph T.1).restrict (id '' closedBox)}
  let T₀ : Same := ⟨T, rfl⟩
  have : Nonempty Same := ⟨T₀⟩
  obtain ⟨G, -, s, d, -, hd, hends, -, hmove⟩ := exists_common_drawing
    Skein.Closure.isPositiveEmbedding_identity (fun S : Same => hT.of_restrict_eq S.2)
    fun S S' => S.2.trans S'.2.symm
  simp only [image_id, map_id_eq] at hmove
  -- the diagram begins with the row, since the moved graph still stands on it
  obtain rfl : s = t := by
    obtain ⟨R, -, hR, hfix⟩ := hmove T₀
    have hbelow := hrow.congr (hfix _ (disjoint_column_cube (.inl le_rfl)))
    have hbottom := hbelow.hasEnds (y := -1) (U := closedBox) ⟨by linarith [hT.pos], le_rfl⟩
      fun z hz => ?_
    · rw [hR] at hbottom
      exact hends.unique hbottom
    · constructor
      · exact fun h => ⟨h 0, h 2⟩
      · rintro ⟨h0, h2⟩ k
        fin_cases k
        exacts [h0, by simp [hz], h2]
  refine ⟨d, fun S hS => ?_⟩
  obtain ⟨S', hiso, hshow, hfix⟩ := hmove ⟨S, by rwa [image_id]⟩
  exact ⟨S', hiso, hshow ▸ hd, hfix⟩

end Canon.Skein.RibbonTangle
