/-
A manifold over a torus with a Poincaré sphere in it.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreManifold
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreProductHomology
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreSimplyConnected
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PuncturedAcyclic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Proofs.FlatProjection

/-!
# A manifold over a torus with a Poincaré sphere in it

## Main results

* `KirbySiebenmann.exists_isTorusManifold`: a manifold over a torus whose cover is simply connected
  without second homology, and which is a punctured Poincaré sphere times a surface over a strip of
  the torus.
-/

open Filter Topology

namespace KirbySiebenmann

/-- **A manifold over a torus with a Poincaré sphere in it.**  Its cover `W` is simply connected
without second homology. Near `x 3 = 1 / 2` it is the product of the punctured Poincaré sphere `P`
and a plane. -/
theorem exists_isTorusManifold :
    ∃ (n : ℕ) (W : Set ((Fin 5 → ℝ) × (Fin n → ℝ))) (P : Set ((Fin 3 → ℝ) × (Fin n → ℝ))),
      IsTorusManifold W ∧ SimplyConnectedSpace W ∧ HasTrivialSecondHomology W ∧
      IsPuncturedPoincareSphere P ∧
      ∀ x v, |x 3 - 1 / 2| < 1 / 10 → ((x, v) ∈ W ↔ (![x 0, x 1, x 4], v) ∈ P) := by
  obtain ⟨f, hf, hP⟩ := exists_isFlatProjection
  have : PathConnectedSpace {x | f x = 0} := hP.acyclic.1
  obtain ⟨ε, hε, hs⟩ := hf.exists_hasStraightSection
  obtain ⟨R, -, hR, hR'⟩ := hf.exists_radius
  obtain ⟨p, hp, h1, h2⟩ := ((eventually_mem_nhdsWithin.and (Ioo_mem_nhdsGT hε)).and
    (hf.simplyConnectedSpace_fibreProduct.and
      (hasTrivialSecondHomology_fibreProduct hf hP.acyclic))).exists
  obtain ⟨n, hn, h1, h2⟩ := ((eventually_gt_atTop (max p (10 * R))).and (h1.and h2)).exists
  obtain ⟨hpn, hRn⟩ := max_lt_iff.1 hn
  have hp0 : 0 < p := hp.1
  exact ⟨2, fibreProduct f (plugMap p n), {x | f x = 0}, isTorusManifold_fibreProduct hf hs hR hR'
    hp0 hpn (by linarith [hp.2.2]) (by linarith), h1, h2, hP, fun _ _ => mem_fibreProduct_iff p n⟩

end KirbySiebenmann
