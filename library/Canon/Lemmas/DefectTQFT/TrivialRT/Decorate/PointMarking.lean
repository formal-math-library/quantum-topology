/-
Markings at a point that are those of its label.
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Poles
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.SphereMarking

/-!
# An edge at a point

An identification of the link of a point with the sphere of its label carries the marking of the
label back to a marking of every edge at the point.

## Main results

* `DefectTQFT.exists_marking_pointVertex`: the marking of an edge at a point.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}

/-- An edge at a point has a chart there and a marking that agrees with that of the label. -/
theorem exists_marking_pointVertex (z : PointVertex K)
    (Φ : (K.link z.1.1).Iso (z.1.2.linkModel (K.orient {z.1.1}))) (e : LineCell K)
    (he : z.1.1 ∈ e.cell) :
    (∀ u, e.cell.erase z.1.1 = {u} → Equivalent ((K.link z.1.1).lineChart u)
      (LineMultimodule.lineSphere (P := PointLabel k) e.label)) ∧
    ∃ m : Marking e, ∀ (p : LineCell z.1.2.sphere) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) (u : ℕ),
        e.cell = {z.1.1, u} → Φ.MapsTo {u} p.cell →
        Φ.GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell →
          (m.number t : ℕ) = (z.1.2.marking p).number t₀ := by
  obtain ⟨u, hu, hcell⟩ := e.exists_cell_linkCell he
  obtain ⟨p, hp, hpuniq⟩ := existsUnique_mapsTo z Φ e he
  obtain ⟨q, hqc, -, μ₁, hμ₁⟩ :=
    z.1.2.exists_marking_linkModel (K.orient {z.1.1}) p (z.1.2.marking p)
  obtain ⟨b, hb⟩ := card_eq_one.1 (show q.cell.card = 1 by have := q.card_eq; omega)
  have hql : (z.1.2.linkModel (K.orient {z.1.1})).label {b} = some ⟨1, q.label⟩ := hb ▸ q.label_eq
  have hchart := equivalent_lineChart_of_isModelledAt (z.1.2.isModelledAt_linkModel
    (K.orient {z.1.1}) (v := b) (mem_faces.2 (by rw [hql]; rfl))) hql
  obtain ⟨hch, -, -, g, hg, hpull⟩ :=
    (e.linkCell he).exists_pullback Φ q hu hb (hqc ▸ hp) hchart
  refine ⟨fun u₁ hu₁ => ?_, ?_⟩
  · obtain rfl : u₁ = u := singleton_injective (hu₁.symm.trans hu)
    exact hch
  obtain ⟨μ₂, hμ₂⟩ := hpull μ₁
  refine ⟨μ₂.ofLink, fun p' t t₀ u' hcell' hmap hgerm => ?_⟩
  obtain rfl : u' = u := by
    have h : u ∈ ({z.1.1, u'} : Finset ℕ) := hcell' ▸
      hcell ▸ mem_insert_of_mem (mem_singleton_self u)
    rcases mem_insert.1 h with h | h
    · refine absurd (?_ : z.1.1 ∈ e.cell.erase z.1.1) (notMem_erase _ _)
      rw [show e.cell.erase z.1.1 = {u} from hu, h]
      exact mem_singleton_self _
    · exact (mem_singleton.1 h).symm
  obtain rfl : p' = p := hpuniq p' (by
    change Φ.MapsTo (e.cell.erase z.1.1) p'.cell
    rw [show e.cell.erase z.1.1 = {u'} from hu]
    exact hmap)
  rw [Marking.number_ofLink]
  refine (hμ₂ _).trans (hμ₁ _ t₀ ?_)
  exact Iso.GermMapsTo.unique (mem_faces.2 (by rw [(e.sheetsEquiv he t).1.label_eq]; rfl))
    (by have := (e.sheetsEquiv he t).1.card_eq; omega)
    ((e.sheetsEquiv he t).2 (hu ▸ mem_singleton_self _)) (hg _) hgerm

end DefectTQFT
