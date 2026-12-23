/-
The small translates in a triple of two-handles are isotopic circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Isotopy

/-!
# Small translates of attaching circles

In a Heegaard triple subordinate to a framed link, the circles of the last family that are not
framings are small translates of circles of the second family.  They are homotopic to these circles
off the basepoint and the other circles, and by the theorem below isotopic to them there.

## Main results

* `FloerAnalysis.isTwoHandleTriple_iff_exists_ambientIsotopy`: the triples in terms of isotopies.
-/

open Set
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The triples of two-handles in terms of isotopies.**  A triple of attaching circles in general
position is subordinate to a framed link with `n` components exactly when, after a renumbering, `n`
circles of `b` meet their partners in `c` once and each of the others is carried onto its partner,
which it meets twice, by an isotopy of the surface.  The support of the isotopy is compact and
misses the basepoint and all other circles of the two families. -/
theorem isTwoHandleTriple_iff_exists_ambientIsotopy {d n : ℕ} {a b c : Fin d → Circle → S} {z : S} :
    IsTwoHandleTriple a b c z n ↔ IsPointedTriple a b c z ∧
      ∃ (σ : Equiv.Perm (Fin d)) (M : Finset (Fin d)), M.card = n ∧
        (∀ i j, j ≠ σ i → Disjoint (range (b i)) (range (c j))) ∧
        (∀ i ∈ M, (range (b i) ∩ range (c (σ i))).ncard = 1) ∧
        ∀ i ∉ M, (range (b i) ∩ range (c (σ i))).ncard = 2 ∧
          ∃ L : Set S, IsCompact L ∧ z ∉ L ∧ (∀ j ≠ i, Disjoint L (range (b j))) ∧
            (∀ j ≠ σ i, Disjoint L (range (c j))) ∧
            ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ, A.map 1 '' range (b i) = range (c (σ i)) := by
  refine and_congr_right fun h => ⟨fun h' => ?_, ?_⟩
  · have : CompactSpace S := Surface.IsOfType.compactSpace h.1
    exact FloerTheory.AbsoluteGrading.exists_ambientIsotopy_translate h.2.2.1 h.2.2.2.1 h'
  · rintro ⟨σ, M, hM, hdis, hone, htwo⟩
    refine ⟨σ, M, hM, hdis, hone, fun i hi => ?_⟩
    obtain ⟨h2, L, -, hz, hb, hc, A, hA⟩ := htwo i hi
    refine ⟨h2, fun p => A.map p.1 (b i p.2), A.contMDiff_map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((h.2.2.1.1 i).isEmbedding.continuous.comp continuous_snd)), fun u => A.map_zero _,
      (A.map 1).injective.comp (h.2.2.1.1 i).isEmbedding.injective, ?_, ?_⟩
    · rw [← hA, ← range_comp]
      rfl
    · rintro ⟨t, u⟩ hp
      -- a point off the support stays where it is
      have hL {y : S} (hy : y ∉ L) (h' : A.map t (b i u) = y) : b i u = y :=
        (A.map t).injective (h'.trans (A.map_eq_self t y hy).symm)
      rcases hp with hp | (hp | hp) | hp | hp
      · exact h.2.2.1.2.2.2 (mem_iUnion.2 ⟨i, u, hL hz hp⟩)
      · exact hp
      · obtain ⟨j, hj, v, hv⟩ := mem_iUnion₂.1 hp
        exact disjoint_left.1 (h.2.2.1.2.1 (Ne.symm hj)) ⟨u, rfl⟩
          ⟨v, hv.trans (hL (fun h' => disjoint_left.1 (hb j hj) h' ⟨v, hv⟩) rfl).symm⟩
      · exact hp
      · obtain ⟨j, hj, v, hv⟩ := mem_iUnion₂.1 hp
        exact disjoint_left.1 (hdis i j hj) ⟨u, rfl⟩
          ⟨v, hv.trans (hL (fun h' => disjoint_left.1 (hc j hj) h' ⟨v, hv⟩) rfl).symm⟩

end FloerAnalysis
