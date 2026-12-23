/-
Renumbering the regions of a picture.
-/
import Canon.BarNatan.PlanarArcDiagram

/-!
# Renumbering the regions of a planar arc diagram

The regions of a picture with a given wiring diagram stay the regions of the picture when they
are renumbered along a bijection and when the closed arcs are listed in another order.

## Main results

* `BarNatan.ArcDiagram.IsRegions.renumber`: renumbered regions are regions.
-/

namespace BarNatan

/-- Renumbering the regions along a bijection and listing the closed arcs in another order keeps
the regions of a picture. -/
theorem ArcDiagram.IsRegions.renumber {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    {D : ArcDiagram ι ks k} {n m : ℕ} {region : ArcEnd ι ks k → Fin n} {base : Option ι → Fin n}
    {sides : Fin D.loops → Sym2 (Fin n)} (h : D.IsRegions n region base sides)
    (eR : Fin n ≃ Fin m) (π : Fin D.loops ≃ Fin D.loops) {region' : ArcEnd ι ks k → Fin m}
    {base' : Option ι → Fin m} {sides' : Fin D.loops → Sym2 (Fin m)}
    (hr : ∀ x, region' x = eR (region x)) (hb : ∀ c, base' c = eR (base c))
    (hs : ∀ l, sides' l = (sides (π l)).map eR) : D.IsRegions m region' base' sides' := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩ := h
  refine ⟨h1, fun x => by rw [hr, hr, h2], ⟨fun q hq => by rw [hr, hb, h3 q hq],
    fun i p hp => by rw [hr, hb, h4 i p hp]⟩, fun f hf hl r r' => ?_, ?_⟩
  · have key := h5 (fun a => f (eR a)) (fun x => by simpa only [hr] using hf x) (fun l => by
      have := hl (π.symm l)
      rwa [hs, Equiv.apply_symm_apply, Sym2.map_map] at this) (eR.symm r) (eR.symm r')
    simpa only [Equiv.apply_symm_apply] using key
  · have hc : n = m := by simpa using Fintype.card_congr eR
    rw [← hc]
    exact h6

end BarNatan
