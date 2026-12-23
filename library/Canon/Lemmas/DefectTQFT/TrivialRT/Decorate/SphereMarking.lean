/-
Markings of the sphere of a point label as markings of the link of a point.
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.SphereSymmetry

/-!
# The marking of a point label on the link

The sphere of a point label and the link of a point with this label have the same lines, sheets,
signs and turns, so a marking of the one is a marking of the other.

## Main results

* `DefectTQFT.PointLabel.exists_marking_linkModel`: the marking of the link.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] (x : PointLabel k) (ε : ℤˣ)

/-- A marking at a point of the sphere is one at this point of the link. -/
theorem PointLabel.exists_marking_linkModel (p : LineCell x.sphere) (μ : Marking p) :
    ∃ q : LineCell (x.linkModel ε), q.cell = p.cell ∧ q.label = p.label ∧
      ∃ μ' : Marking q, ∀ (s : {t : SurfaceCell (x.linkModel ε) // q.cell ⊆ t.cell})
        (t₀ : {t : SurfaceCell x.sphere // p.cell ⊆ t.cell}),
          s.1.cell = t₀.1.cell → (μ'.number s : ℕ) = μ.number t₀ := by
  let q : LineCell (x.linkModel ε) := LineCell.mk p.cell p.label
    (by rw [PointLabel.label_linkModel, p.label_eq]; rfl) p.card_eq
  let down : SurfaceCell (x.linkModel ε) → SurfaceCell x.sphere := fun s =>
    SurfaceCell.mk s.cell s.label (x.label_eq_of_linkModel ε (i := 2) (y := s.label) s.label_eq)
      s.card_eq
  let g : {t : SurfaceCell (x.linkModel ε) // q.cell ⊆ t.cell} ≃
      {t : SurfaceCell x.sphere // p.cell ⊆ t.cell} :=
    { toFun := fun s => ⟨down s.1, s.2⟩
      invFun := fun t => ⟨SurfaceCell.mk t.1.cell t.1.label
        (by rw [PointLabel.label_linkModel, t.1.label_eq]; rfl) t.1.card_eq, t.2⟩
      left_inv := fun s => Subtype.ext (SurfaceCell.ext_cell rfl)
      right_inv := fun t => Subtype.ext (SurfaceCell.ext_cell rfl) }
  have hneg : ∀ a b : ℤˣ, -ε * a * (-ε * b) = a * b := fun a b => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hop : (x.linkModel ε).orient p.cell = -ε * x.sphere.orient p.cell :=
    x.orient_linkModel ε ⟨_, p.label_eq, p.card_eq⟩
  have hsign : ∀ s : SurfaceCell (x.linkModel ε), sheetSign q s = sheetSign p (down s) := by
    intro s
    have hos : (x.linkModel ε).orient s.cell = -ε * x.sphere.orient s.cell :=
      x.orient_linkModel ε ⟨_, (down s).label_eq, (down s).card_eq⟩
    simp only [sheetSign, q, down, LineCell.cell_mk, SurfaceCell.cell_mk]
    rw [hop, hos]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hturn : ∀ a b, IsTurn q a b ↔ IsTurn p a b := by
    intro a b
    simp only [IsTurn, q, LineCell.cell_mk, PointLabel.label_linkModel, Option.isSome_map]
    refine and_congr_right fun hab => and_congr_right fun ha => and_congr_right fun hb =>
      and_congr_right fun h => ?_
    have htop : x.sphere.IsTop (insert a (insert b p.cell)) := by
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 h
      refine ⟨σ, hσ, ?_⟩
      have h1 := x.sphere.card_le hσ
      have h2 := σ.1.is_le
      have h3 := p.card_eq
      have h4 : a ∉ insert b p.cell := by simp [hab, ha]
      rw [card_insert_of_notMem h4, card_insert_of_notMem hb] at h1 ⊢
      omega
    rw [hop, x.orient_linkModel ε htop, hneg]
  have hnext : ∀ s t, IsNextSheet q s t → IsNextSheet p (down s) (down t) := by
    rintro s t ⟨hs, ht, a, b, r, ha, hb, hr, hrb⟩
    exact ⟨hs, ht, a, b, r, ha, hb,
      Relation.ReflTransGen.mono (fun c d h => ⟨(hturn c d).1 h.1, fun w hw =>
        h.2 (g.symm ⟨w, (subset_insert _ _).trans hw.ge⟩).1 hw⟩) _ _ hr, (hturn r b).1 hrb⟩
  refine ⟨q, rfl, rfl, ⟨g.trans μ.number, fun s => ?_, fun s t h => ?_⟩, fun s t₀ h => ?_⟩
  · rw [hsign]
    exact μ.sheet_eq (g s)
  · exact μ.next_eq (g s) (g t) (hnext _ _ h)
  · obtain rfl : t₀ = g s := Subtype.ext (SurfaceCell.ext_cell h.symm)
    rfl

end DefectTQFT
