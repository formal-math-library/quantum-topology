/-
Degenerations of holomorphic strips of a bordered diagram to east infinity: the proof.
-/
import Canon.BorderedFloer.CurveEnds.Statements
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.EndsLink
import Canon.Lemmas.BorderedFloer.Strips.Assembly.GenericEnds

/-!
# Degenerations to east infinity: the proof

## Main results

* `BorderedFloer.finite_moduliSpace_and_even_ends_proved`
-/

namespace BorderedFloer

open AnalyticBorderedDiagram
open scoped Manifold

/-- **Degenerations of strips to east infinity.**

Route: the published proof, in the space of all embedded curves of a class at once, seen through
their images, which determine them (`AnalyticBorderedDiagram.bijOn_image`), and their maps to
the symmetric product.
* Transversality is `Strips.exists_isGδ_dense_goodMaps` for embedded curves and
  `Strips.exists_isGδ_dense_levelWeight` for the simple curves that can appear as limits;
  intersected in `Strips.exists_isGδ_dense_generic`.
* Compactness and the restriction of the degenerations are `Strips.exists_limitLevels` with the
  count `Strips.LimitLevels.count_le`.  The additivity of the index and the maximality of the
  embedded index are replaced by the adjunction for simple curves
  (`Strips.Adjunction.exists_adjunction`), which gives `Strips.LimitLevels.index_eq`; this gives
  the limits in index one (`Strips.exists_translate_tendsto_of_index_one`) and two
  (`Strips.exists_end_of_index_two`), without boundary degenerations.
* Gluing two stories is `Strips.IsTwoStoryNhds.exists_isEnd`.
* Gluing at east infinity is `Strips.exists_isEndAt_of_join_or_shuffle` for join and odd shuffle
  ends and `Strips.exists_isEndAt_of_collision` for collisions.  These depart from the published
  proof: each end is shown to be exactly one end of the orbit space, so no space is cropped and
  no neighbourhood is smeared.
* The count modulo two is `Strips.even_ends_of_gluedEnds`, for the line as model of the orbit
  space. -/
theorem finite_moduliSpace_and_even_ends_proved {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) (hH : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun
        (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
      ∀ (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (H.occupied x) ρs →
        (H.embeddedIndex x y n ρs = 1 → (H.moduliSpace J x y n ρs).Finite) ∧
        (H.embeddedIndex x y n ρs = 2 →
          ((H.twoStoryEnds J x y n ρs).Finite ∧ (H.joinCurveEnds J x y n ρs).Finite ∧
            (H.oddShuffleEnds J x y n ρs).Finite ∧ (H.collisionEnds J x y n ρs).Finite) ∧
          Even ((H.twoStoryEnds J x y n ρs).ncard + (H.joinCurveEnds J x y n ρs).ncard +
            (H.oddShuffleEnds J x y n ρs).ncard + (H.collisionEnds J x y n ρs).ncard)) := by
  intro V hVo hpV hVc
  obtain ⟨G, hG, hGd, h⟩ := Strips.finite_images_and_even_ends H hH V hVo hpV hVc
  refine ⟨G, hG, hGd, fun J hJ (x y : H.Generator) n ρs hne hm => ?_⟩
  have hJV : J.1 ∈ H.admissibleStructures := ⟨V, hVo.mem_nhds hpV, J.2⟩
  have h₁ := bijOn_twoStoryEnds hJV x y n ρs
  have h₂ := bijOn_joinCurveEnds hJV x y n ρs
  have h₃ := bijOn_oddShuffleEnds hJV x y n ρs
  have h₄ := bijOn_collisionEnds hJV x y n ρs
  rw [(bijOn_image hJV x y n ρs).finite_iff_finite, h₁.finite_iff_finite,
    h₂.finite_iff_finite, h₃.finite_iff_finite, h₄.finite_iff_finite, h₁.ncard_eq, h₂.ncard_eq,
    h₃.ncard_eq, h₄.ncard_eq]
  exact h J hJ x y n ρs hne hm

end BorderedFloer
