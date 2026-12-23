/-
Lemmas only: grid homology modulo a number vanishes above the genus.
-/
import Canon.Lemmas.Grid.PrimeCoefficients
import Canon.Lemmas.Grid.TileSurface.Exists

/-!
# The width of knot Floer homology modulo a number

Above the genus the integral hat groups of a knot vanish, so those modulo a number do.

## Main results

* `FarFloer.LensSpace.subsingleton_gridHomology_zmod_of_genus_lt`: the vanishing.
-/

open scoped DirectSum Manifold

noncomputable section

namespace FarFloer.LensSpace

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}
  {G : Grid.Diagram n}

/-- The hat groups modulo `m` of a knot vanish above the genus. -/
theorem subsingleton_gridHomology_zmod_of_genus_lt {m : ℕ} [NeZero m] (hG : G.Presents K)
    (S : Grid.SignAssignment n) (i : Fin n) {s : ℤ} (hs : (Knot.genus K : ℤ) < s) (d : ℤ) :
    Subsingleton (G.gridHomology (ZMod m) S.sign {i} d fun _ => (s : ℚ)) := by
  by_contra hne
  obtain ⟨e, he⟩ := G.exists_nontrivial_gridHomology_of_zmod S {i} _
    (not_subsingleton_iff_nontrivial.1 hne)
  have := G.le_genus_of_nontrivial K hG S i ((DirectSum.nontrivial_iff_exists _).2 ⟨e, he⟩)
  omega

end FarFloer.LensSpace

end
