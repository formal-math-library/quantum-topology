/-
The exponents on the tetrahedra of the layers over the double of a region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.DoublePattern
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerLabel

/-!
# The exponents of the layers

A tetrahedron of a layer stands under the polar corner of a triangle on a sheet.  It has one unit
at an inner spoke and one at the edge over the other spoke, two at the edges over a rim, and at
one pair the edge under the pole has two.  The two sheets and the two triangles at a spoke share
so that every inner spoke gets one unit and every rim none.

## Main definitions

* `FieldTheoryResults.Orbifold.layerPositive`, `layerExponent`: the signs and exponents.
* `FieldTheoryResults.Orbifold.layerPair`, `polePair`: the edges of a tetrahedron of a layer.

## Main results

* `FieldTheoryResults.Orbifold.layerExponent_spoke`: what the triangles at a spoke give.
* `FieldTheoryResults.Orbifold.layerExponent_outer`: nothing on the outer lines.
* `FieldTheoryResults.Orbifold.sum_layerExponent_pole`: two under each pole.
-/

open Function

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-- **The sign of the tetrahedron of a layer** over a triangle on a sheet. -/
def layerPositive : RegionIndex g → Bool → Bool
  | .inl _, c => !c
  | .inr _, c => c

/-- **The exponents of the tetrahedron of a layer** over a triangle on a sheet. -/
def layerExponent : RegionIndex g → Bool → Fin 4 → Fin 4 → ℕ
  | .inl _, c =>
    bif c then edgeExponent 0 2 1 + edgeExponent 1 3 1
    else edgeExponent 0 3 1 + edgeExponent 1 2 1
  | .inr (k, false), c =>
    bif c then
      (bif decide (k = 0) then edgeExponent 1 2 1 + edgeExponent 1 3 1
      else edgeExponent 0 3 1 + edgeExponent 1 2 1)
    else bif decide (k = Fin.last g) then
      edgeExponent 1 2 1 + edgeExponent 1 3 1 + edgeExponent 0 1 2
    else edgeExponent 0 2 1 + edgeExponent 1 3 1
  | .inr (k, true), c =>
    bif c then
      (bif decide (k = Fin.last g) then edgeExponent 0 2 1 + edgeExponent 1 2 1
      else edgeExponent 0 3 1 + edgeExponent 1 2 1)
    else (bif decide (k = 0) then edgeExponent 0 2 1 + edgeExponent 1 2 1
      else edgeExponent 0 2 1 + edgeExponent 1 3 1) +
      bif decide (k = Fin.last g) then edgeExponent 2 3 2 else 0

/-- The edge between the pole and the new vertex. -/
def polePair (b : Bool) : Fin 4 × Fin 4 :=
  bif b then (2, 3) else (0, 1)

/-- The edge over the edge of the triangle opposite `l`: at the height of the triangle (`up`) or
to the new vertex. -/
def layerPair (b : Bool) (l : Fin 3) (up : Bool) : Fin 4 × Fin 4 :=
  bif b then
    ![bif up then (1, 3) else (1, 2), bif up then (0, 3) else (0, 2), (0, 1)] l
  else ![(2, 3), bif up then (0, 3) else (1, 3), bif up then (0, 2) else (1, 2)] l

/-- The position of the new vertex. -/
def layerFresh (b : Bool) : Fin 4 :=
  bif b then 2 else 1

/-- Every edge is under the pole or over an edge of the triangle. -/
theorem pair_cases : ∀ (b : Bool) (a a' : Fin 4), a < a' → (a, a') = polePair b ∨
    ∃ l up, (l = poleIdx b → up = true) ∧ (a, a') = layerPair b l up := by
  decide

/-- The edges are increasing and collapse to the edges of the triangle. -/
theorem layerPair_spec : ∀ (b : Bool) (l : Fin 3) (up : Bool),
    (layerPair b l up).1 < (layerPair b l up).2 ∧
      (poleIdx b).predAbove (layerPair b l up).1 = l.succAbove 0 ∧
      (poleIdx b).predAbove (layerPair b l up).2 = l.succAbove 1 ∧
      ((layerFresh b = (layerPair b l up).1 ∨ layerFresh b = (layerPair b l up).2) ↔
        (up = false ∧ l ≠ poleIdx b)) := by
  decide

/-- The edge under the pole collapses to the pole. -/
theorem polePair_spec : ∀ b : Bool, (polePair b).1 < (polePair b).2 ∧
    (poleIdx b).predAbove (polePair b).1 = poleIdx b ∧
      (poleIdx b).predAbove (polePair b).2 = poleIdx b ∧
      (layerFresh b = (polePair b).1 ∨ layerFresh b = (polePair b).2) := by
  decide

/-- A shared edge keeps its name and its side, save between the two sides of a gap. -/
theorem regionAcross_spoke {x x' : RegionIndex g} {l l' : Fin 3}
    (h : regionAcross x l = some (x', l')) (hl : l ≠ poleIdx (regionAbove x)) :
    l' = l ∧ regionAbove x' = regionAbove x := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;>
    simp only [regionAcross, if_neg (show ¬ l = poleIdx b from hl)] at h <;>
    split_ifs at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h <;>
    exact ⟨rfl, rfl⟩

/-- The edge opposite the pole stays the one opposite the pole. -/
theorem regionAcross_outer {x x' : RegionIndex g} {l' : Fin 3}
    (h : regionAcross x (poleIdx (regionAbove x)) = some (x', l')) :
    l' = poleIdx (regionAbove x') := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [regionAcross, regionAbove, if_true] at h
  · exact absurd h (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h
    rfl

/-- **Nothing on the outer lines.** -/
theorem layerExponent_outer (x : RegionIndex g) (c up : Bool) :
    layerExponent x c (layerPair (regionAbove x) (poleIdx (regionAbove x)) up).1
      (layerPair (regionAbove x) (poleIdx (regionAbove x)) up).2 = 0 := by
  rcases x with ⟨k, _ | _⟩ | ⟨k, _ | _⟩ <;> cases c <;>
    simp [layerExponent, layerPair, regionAbove, poleIdx, edgeExponent, Bool.cond_decide,
      ite_apply]

/-- **What the two triangles at a spoke give**: at the height of the triangle one unit at an
inner spoke and none at a rim, and no more than two at the edge to the new vertex. -/
theorem layerExponent_spoke (x : RegionIndex g) (c : Bool) (l : Fin 3)
    (hl : l ≠ poleIdx (regionAbove x)) (up : Bool) :
    layerExponent x c (layerPair (regionAbove x) l up).1 (layerPair (regionAbove x) l up).2 +
        layerExponent (doubleMate ((x, c), l)).1.1 (doubleMate ((x, c), l)).1.2
          (layerPair (regionAbove x) l up).1 (layerPair (regionAbove x) l up).2 =
      if (regionAcross x l).isSome then 1 else bif up then 0 else 2 := by
  rcases x with ⟨k, _ | _⟩ | ⟨k, _ | _⟩ <;> fin_cases l <;>
    simp [regionAbove, poleIdx] at hl ⊢ <;>
    simp only [doubleMate, regionAcross] <;>
    simp [poleIdx, leftIdx] <;> (try split_ifs) <;> cases c <;> cases up <;>
    simp [layerExponent, layerPair, edgeExponent, Bool.cond_decide, ite_apply]
  all_goals grind [Fin.ext_iff, Fin.lt_def]

/-- **Two under each pole**: all on one pair. -/
theorem sum_layerExponent_pole (b : Bool) :
    ∑ a : RegionIndex g × Bool, (if regionAbove a.1 = b then
        layerExponent a.1 a.2 (polePair b).1 (polePair b).2 else 0) = 2 := by
  rw [Finset.sum_eq_single ((.inr (Fin.last g, b), false) : RegionIndex g × Bool)]
  · cases b <;>
      simp [regionAbove, layerExponent, polePair, edgeExponent, Bool.cond_decide, ite_apply]
  · rintro ⟨⟨k, b'⟩ | ⟨k, b'⟩, c⟩ - hne <;> split_ifs with hb <;> try rfl
    all_goals obtain rfl : b' = b := hb
    · cases b' <;> cases c <;> simp [layerExponent, polePair, edgeExponent]
    · cases b' <;> cases c <;>
        simp [layerExponent, polePair, edgeExponent, Bool.cond_decide, ite_apply] at hne ⊢ <;>
        exact hne
  · intro h
    exact absurd (Finset.mem_univ _) h

end FieldTheoryResults.Orbifold

end
