/-
Degenerations of holomorphic strips of a bordered diagram to east infinity, by their images.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.AtRegular
import Canon.Lemmas.BorderedFloer.Strips.Assembly.CollisionEnd
import Canon.Lemmas.BorderedFloer.Strips.Gluing.TwoStoryEnd

/-!
# Degenerations to east infinity for images of curves

For a generic structure the images of the curves of index one are finitely many up to translation,
and a space of images of index two has evenly many ends.

## Main results

* `BorderedFloer.Strips.finite_images_and_even_ends`: the finiteness and the parity.
-/

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram
open scoped Manifold ENNReal

/-- **Degenerations of strips to east infinity, by images.**

Route: the published proof, in the space of all embedded curves of a class at once, seen through
their maps to the symmetric product.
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
theorem finite_images_and_even_ends {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) (hH : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J : H.StructureFamily =>
      ∀ (x y : H.Generator) (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
        (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (H.occupied x) ρs →
        (H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace J x y n ρs).Finite) ∧
        (H.embeddedIndex x y n ρs = 2 →
          ((H.imageStoryEnds J x y n ρs).Finite ∧ (H.imageJoinEnds J x y n ρs).Finite ∧
            (H.imageShuffleEnds J x y n ρs).Finite ∧
            (H.imageCollisionEnds J x y n ρs).Finite) ∧
          Even ((H.imageStoryEnds J x y n ρs).ncard + (H.imageJoinEnds J x y n ρs).ncard +
            (H.imageShuffleEnds J x y n ρs).ncard +
            (H.imageCollisionEnds J x y n ρs).ncard)) := by
  intro V hVo hpV hVc
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨G, hG, hGd, hgood⟩ := exists_isGδ_dense_generic (p := 4) hp hp' (hVo.mem_nhds hpV) hVc
  refine ⟨G, hG, hGd, fun K hK x y n ρs hne hm => ?_⟩
  obtain ⟨hgen, hchart, hmv⟩ := hgood K hK
  refine finite_and_even_ends_of_moves hH hVo hpV hVc K hp hp' hgen hchart hmv
    (fun e he x y n ρs _ _ _ v N hN s => hN.exists_isEnd (hVo.mem_nhds hpV) hVc K.2 hp hp'
      (fun a b m ρ hi => hchart a b m ρ 1 (.inl rfl) (by simpa using hi))
      (fun a b m ρ hi w hw => hmv a b m ρ hi w hw) he s)
    (fun x y n ρs hne hm htwo l hl w hw hend =>
      exists_isEndAt_of_collision hVo hpV hVc K hne hm htwo hp hp'
        (hchart x y n ρs 2 (.inr rfl) (by simpa using htwo))
        (fun σ hσ w hw => hmv x y n σ hσ w hw) hl hw hend) x y n ρs hne hm

end BorderedFloer.Strips
