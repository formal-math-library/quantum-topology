/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BorderedFloer.CountModule.CountedFinite
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.Strips.Assembly.GenericEnds

/-!
# The curves of index one are counted

For a generic almost complex structure on a provincially admissible diagram the embedded curves of
index one with given ends and chords are finitely many, and their count is their number.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.holdsForGenericStructure_curveCount_eq_card`

See more: Lipshitz–Ozsváth–Thurston, *Bordered Heegaard Floer homology*, Chapter 7.
-/

open Set HeegaardFloer
open scoped Manifold Topology

namespace BorderedFloer.AnalyticBorderedDiagram

/-- **The count of curves is a number of curves**: on a provincially admissible diagram, for a
generic admissible structure, the embedded curves of index one with given ends and chords are
finitely many, and their number modulo two is the count. -/
theorem holdsForGenericStructure_curveCount_eq_card {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) (hH : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J : H.StructureFamily =>
      ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
        ∃ s : Finset _, (∀ c, c ∈ s ↔
          ∃ n, H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J x y n ρs) ∧
            H.curveCount J x y ρs = s.card := by
  intro V hVo hpV hVc
  obtain ⟨G, hG, hGd, h⟩ := Strips.finite_images_and_even_ends H hH V hVo hpV hVc
  refine ⟨G, hG, hGd, fun J hJ x y ρs => ?_⟩
  have hJV : J.1 ∈ H.admissibleStructures := ⟨V, hVo.mem_nhds hpV, J.2⟩
  have hfin : {c | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J.1 x y n ρs}.Finite :=
    Finite.of_finite_image ((finite_counted hH (hVo.mem_nhds hpV) J.2
      (fun a b n ρ hne hm hi => (h J hJ a b n ρ hne hm).1 hi) x y ρs).subset
        (image_subset_iff.2 fun c ⟨n, hn, hc⟩ => ⟨n, hn, (bijOn_image hJV x y n ρs).mapsTo hc⟩))
      fun c ⟨_, _, hc⟩ c' ⟨_, _, hc'⟩ => MapClass.eq_of_image_eq hc hc'
  exact ⟨hfin.toFinset, fun c => hfin.mem_toFinset,
    congrArg Nat.cast (ncard_eq_toFinset_card _ hfin)⟩

end BorderedFloer.AnalyticBorderedDiagram
