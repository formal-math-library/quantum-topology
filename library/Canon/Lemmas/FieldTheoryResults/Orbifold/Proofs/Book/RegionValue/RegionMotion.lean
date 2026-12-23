/-
Motions of the reference region to a region and the maps of slabs they give.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockLevel

/-!
# Motions of the reference region

A motion moves the straight points under the lens of the reference to those under the lens of a
region, on straight lines over the surface and about the middles.  Read at the height of each
time it carries a slab of the reference scene to the slab of the scene of the region.

## Main definitions

* `FieldTheoryResults.Orbifold.IsRegionMotion`: the motion.
* `FieldTheoryResults.Orbifold.regionMove`: the map of slabs.
-/

open Set Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **A motion of the reference region to a region.** -/
structure IsRegionMotion {n g a : ℕ} {h₀ : 1 + g ≤ g + 2} (h : a + g ≤ n)
    (δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) (K₀ : ℝ × ℝ × ℝ → ℂ)
    (W : ℝ → ℂ × ℝ → ℂ) : Prop where
  chart : IsRegionChart h δ fun p => W 1 (K₀ p, p.2.2)
  zero : ∀ r, W 0 r = r.1
  smooth : ∃ e > (0 : ℝ), ContDiffOn ℝ ∞ (Function.uncurry W)
      (Ioo (-e) (1 + e) ×ˢ ((fun p => (K₀ p, p.2.2)) '' openRounded g))
  middle : ∀ x, ∀ᶠ q in 𝓝 (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)), ∀ z,
      ∀ s ∈ Icc (0 : ℝ) 1,
        W s (regionPoint h₀ x q, z) = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q
  compatible : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ z, InjOn (fun w => W s (w, z))
        {w | (w, z) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g}) ∧
      ∀ r ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g,
        0 < (fderiv ℝ (fun w => W s (w, r.2)) r.1).det ∧
        (∃ x q, W s r = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q ∧
          r.2 ^ 2 < planeProfile g (δ x q)) ∧
        ∀ k : Fin g, W s r - ((s * ((a : ℝ) - 1) : ℝ) : ℂ) ∉
          segment ℝ (position (slots (g + 2)) (.leftEnd ⟨k + 1, by omega⟩))
            (position (slots (g + 2)) (.rightEnd ⟨k + 1, by omega⟩))

variable {n g : ℕ}

/-- The straight point of the slab moved by a motion read at the height of its time. -/
def regionMove (W : ℝ → ℂ × ℝ → ℂ) (t₀ m₀ t₂ m : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((W 1 (straightPoint p, heightOf ((m₀ - p.2.2) / (m₀ - t₀)))).re,
    (W 1 (straightPoint p, heightOf ((m₀ - p.2.2) / (m₀ - t₀)))).im,
    m - (m₀ - p.2.2) / (m₀ - t₀) * (m - t₂))

end FieldTheoryResults.Orbifold

end
