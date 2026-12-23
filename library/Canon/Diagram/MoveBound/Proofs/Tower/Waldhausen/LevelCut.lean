/-
A surface crossed once that sits at a level of a band family.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandFamily
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Lemmas.Port.Manifold.Open.EuclideanSubset
import Canon.Manifold3.Hierarchy.Proofs.CutUnique
import Canon.Manifold3.Hierarchy.Proofs.StageSound

/-!
# The cut along a level

If a subdivided copy of a space carries the flat surface of some numbers onto a level of a family
of bands, then what the flat bands of the numbers leave is what the open bands leave.

## Main results

* `LowDimensionalTopology.Tower.flatSet_eq_preimage_placedBand`: the flat surface as placed points.
* `LowDimensionalTopology.Tower.IsBandFamily.nonempty_homeomorph_cutComplement`: the two cuts agree.

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The flat surface is the placed points at the levels of their own discs. -/
theorem flatSet_eq_preimage_placedBand {τ : Type} {d : ℕ × List (List ℕ)}
    (V : τ → Fin 4 → Fin (d.1 + 1)) (x : τ × Fin 10 → ℕ) :
    flatSet V x = Subtype.val ⁻¹' placedBand V x {0} := by
  ext p
  simp [flatSet, placedBand]

/-- **A surface at a level leaves what the open bands leave.** -/
theorem IsBandFamily.nonempty_homeomorph_cutComplement {dY d : ℕ × List (List ℕ)} {K : ℕ}
    {S : Set (tetrahedraSpace dY)} {c : S × ℝ → tetrahedraSpace dY} (hb : IsBandFamily K S c)
    {a : ℝ} (ha : |a| < 1) (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace dY))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    (hν : ∃ ν, IsEdgeSideChoice V y ν) (Φ : tetrahedraSpace d ≃ₜ tetrahedraSpace dY)
    (hΦ : Φ '' (Subtype.val ⁻¹' placedBand V y {0}) = c '' {p | p.2 = a}) :
    Nonempty (cutComplement V y ≃ₜ ↥(c '' {p | |p.2| < 1})ᶜ) := by
  obtain ⟨ν, hν⟩ := hν
  obtain ⟨-, -, -, -, -, C, hC, hcut, hval⟩ :=
    exists_flatStage hd (hX.of_homeomorph Φ.symm) hV hy hν
  generalize (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ = X at hcut hval
  rw [hC, flatSet_eq_preimage_placedBand] at hcut
  have hcut' := TorusFamily.isCutAlong_image Φ hcut
  rw [hΦ] at hcut'
  have hcpt : IsCompact (c '' {p | p.2 = a}) := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hb.isCompact
    have hset : {p : S × ℝ | p.2 = a} = univ ×ˢ {a} := by ext p; simp
    exact hset ▸ (isCompact_univ.prod isCompact_singleton).image hb.isOpenEmbedding.continuous
  obtain ⟨ψ⟩ := nonempty_homeomorph_of_isCutAlong hcpt hcut' (hb.isCutAlong_level ha)
  rw [← hval]
  exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
    (Φ.image _)).trans ψ⟩

end LowDimensionalTopology.Tower
