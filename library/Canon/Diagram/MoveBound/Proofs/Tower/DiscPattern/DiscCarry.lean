/-
Discs carried by maps with few pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ConeMap
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage

/-!
# A disc carried back from a model

A map with few pieces and a piecewise affine inverse takes a proper disc of a polyhedral manifold
made of boundedly many convex cells to one made of boundedly many.

## Main results

* `LowDimensionalTopology.Tower.exists_disc_carry`.
-/

open Set Canon

noncomputable section

namespace LowDimensionalTopology.Tower

variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ U] in
/-- The hull of four points goes to few hulls. -/
theorem HasPiecesOn.exists_image_fourHulls {K : ℕ} {g : U → W} {Q : Fin 4 → U}
    (hg : HasPiecesOn K g (convexHull ℝ (range Q)))
    (hc : ContinuousOn g (convexHull ℝ (range Q))) :
    ∃ T : Finset (Finset W), T.card ≤ (128 + 2 * (Module.finrank ℝ W * K ^ 2) + 2) ^ 12 ∧
      g '' convexHull ℝ (range Q) = ⋃ s ∈ T, convexHull ℝ (s : Set W) := by
  classical
  obtain ⟨α, c, hα⟩ := exists_affineMap_corners Q
  have hmaps : MapsTo α (convexHull ℝ (range c)) (convexHull ℝ (range Q)) :=
    hα ▸ mapsTo_image α _
  obtain ⟨T, hcard, hT, -, hun, -⟩ := (isPolyhedronWith_convexHull c).exists_complex_affine
    ((hg.comp (hasPiecesOn_affine α _) hmaps).mono (mul_one K).le)
    (hc.comp α.continuous_of_finiteDimensional.continuousOn hmaps)
  choose A hA using fun s : T => (hT s.1 s.2).2.2.2.2
  refine ⟨Finset.univ.image fun s : T => s.1.image (A s), Finset.card_image_le.trans
    ((Finset.card_univ.trans (Fintype.card_coe T)).trans_le (hcard.trans (by rw [mul_one]))), ?_⟩
  rw [← hα, ← image_comp, hun, image_iUnion₂, Finset.set_biUnion_finset_image]
  refine subset_antisymm (iUnion₂_subset fun s hs => ?_) (iUnion₂_subset fun s _ => ?_)
  · refine subset_iUnion₂_of_subset ⟨s, hs⟩ (Finset.mem_univ _) ?_
    rw [Finset.coe_image, ← (A _).image_convexHull, (hA ⟨s, hs⟩).image_eq]
  · refine subset_iUnion₂_of_subset s.1 s.2 ?_
    rw [Finset.coe_image, ← (A s).image_convexHull, ← (hA s).image_eq]

/-- **A disc carried by a map with few pieces.** -/
theorem exists_disc_carry {X : Set U} (hX : IsPLManifoldSet 3 X) {g : U → W} {g' : W → U} {K : ℕ}
    (hg : HasPiecesOn K g X) (hgc : ContinuousOn g X) (hg' : IsPiecewiseAffineOn g' (g '' X))
    (hinv : LeftInvOn g' g X) {R : Set U} {R' : Set W} (hR : MapsTo g R R')
    {j : (Fin 2 → ℝ) → U} (hj : IsPLDiscIn X R j) {ι : Type*} [Fintype ι] {Q : ι → Fin 4 → U}
    (hS : j '' plBall 2 = ⋃ i, convexHull ℝ (range (Q i))) :
    ∃ (m : ℕ) (tri : Fin m → Finset W),
      m ≤ Fintype.card ι * (128 + 2 * (Module.finrank ℝ W * K ^ 2) + 2) ^ 12 ∧
      IsPLDiscIn (g '' X) R' (g ∘ j) ∧
      (g ∘ j) '' plBall 2 = ⋃ i, convexHull ℝ (tri i : Set W) := by
  classical
  have hQX : ∀ i, convexHull ℝ (range (Q i)) ⊆ X := fun i =>
    (subset_iUnion (fun i => convexHull ℝ (range (Q i))) i).trans
      (hS ▸ hj.mapsTo.image_subset)
  choose T hT himg using fun i => HasPiecesOn.exists_image_fourHulls (hg.mono_set (hQX i))
    (hgc.mono (hQX i))
  let e := Fintype.equivFin (Σ i, T i)
  refine ⟨_, fun k => ((e.symm k).2 : Finset W), ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum fun i _ => (Fintype.card_coe (T i)).trans_le (hT i)).trans ?_
    simp
  · have hpl := (hg.isPiecewiseAffineOn hgc).comp hj.isPiecewiseAffineOn hj.mapsTo
    refine ⟨hpl, hinv.injOn.comp hj.injOn hj.mapsTo, (mapsTo_image g X).comp hj.mapsTo, ?_, ?_⟩
    · rw [(isPLManifoldSet_image hX (hg.isPiecewiseAffineOn hgc) hg' hinv).2, image_comp,
        image_comp, ← hinv.injOn.image_inter hj.mapsTo.image_subset (fun y hy => hy.1),
        hj.inter_plBoundary]
    · rw [image_comp]
      exact (image_mono hj.rim_subset).trans hR.image_subset
  · rw [image_comp, hS, image_iUnion]
    simp only [himg]
    refine subset_antisymm (iUnion_subset fun i => iUnion₂_subset fun s hs => ?_)
      (iUnion_subset fun k => ?_)
    · refine subset_iUnion_of_subset (e ⟨i, s, hs⟩) ?_
      rw [Equiv.symm_apply_apply]
    · exact subset_iUnion_of_subset (e.symm k).1
        (subset_iUnion₂_of_subset _ (e.symm k).2.2 subset_rfl)

end LowDimensionalTopology.Tower
