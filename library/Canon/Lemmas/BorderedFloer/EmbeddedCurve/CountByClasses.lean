/-
The number of rigid curves of a bordered diagram is the sum over the classes of index one.
-/
import Canon.Lemmas.BorderedFloer.CountModule.GenericCount

/-!
# The count of rigid curves, class by class

On a provincially admissible diagram with a generic almost complex structure there are finitely many
embedded curves of index one with given ends and chords.  Each of them lies in exactly one class, so
that their number is the sum of the numbers of curves in the single classes.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.curveCount_eq_finsum`: the count class by class, if it is
  finite.
* `BorderedFloer.AnalyticBorderedDiagram.finite_and_curveCount_eq_finsum`: for a generic structure
  it is finite.
-/

open Set

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- A curve also lies in the class with the same multiplicities off the curves of the diagram and
zero on them. -/
theorem mem_moduliSpace_indicator {n : H.Surface → ℤ} {c : H.MapClass}
    (hc : c ∈ H.moduliSpace J x y n ρs) :
    c ∈ H.moduliSpace J x y ((H.alphaSet ∪ H.betaSet)ᶜ.indicator n) ρs := by
  obtain ⟨hJ, -⟩ := id hc
  obtain ⟨-, S, -, u, v, -, hn, -, -⟩ := exists_isEmbeddedCurve hc
  have he : EqOn n ((H.alphaSet ∪ H.betaSet)ᶜ.indicator n) (H.alphaSet ∪ H.betaSet)ᶜ :=
    fun a ha => (indicator_of_mem ha n).symm
  obtain ⟨c', hc', e⟩ := (bijOn_image hJ x y _ ρs).surjOn (moduliSpace_congr
    (fun a ha b hb => by rw [← he ha, ← he (connectedComponentIn_subset _ _ hb), hn.1 a ha b hb]) he
    ((bijOn_image hJ x y n ρs).mapsTo hc))
  exact MapClass.eq_of_image_eq hc' hc e ▸ hc'

/-- **The count of curves, class by class.**  If there are finitely many embedded curves of index
one, their number is the sum of the numbers of curves in the classes of index one.  A class is given
by its multiplicities, set to zero on the curves of the diagram. -/
theorem curveCount_eq_finsum
    (h : {c | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J x y n ρs}.Finite) :
    H.curveCount J x y ρs =
      ∑ᶠ n ∈ {n | (∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0) ∧ H.embeddedIndex x y n ρs = 1},
        ((H.moduliSpace J x y n ρs).ncard : ZMod 2) := by
  set I := {n | (∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0) ∧ H.embeddedIndex x y n ρs = 1} with hI
  set I' := {n ∈ I | (H.moduliSpace J x y n ρs).Nonempty} with hI'
  have hd : ∀ n ∈ I', ∀ n' ∈ I', ∀ c ∈ H.moduliSpace J x y n ρs,
      c ∈ H.moduliSpace J x y n' ρs → n = n' := fun n hn n' hn' c hc hc' => by
    have e := eqOn_of_mem_moduliSpace ((bijOn_image hc.1 x y n ρs).mapsTo hc)
      ((bijOn_image hc.1 x y n' ρs).mapsTo hc')
    funext a
    by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
    exacts [(hn.1.1 a ha).trans (hn'.1.1 a ha).symm, e ha]
  have hU : {c | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J x y n ρs} =
      ⋃ n ∈ I', H.moduliSpace J x y n ρs := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    refine ⟨fun ⟨n, hn, hc⟩ => ⟨_, ⟨⟨fun a ha => indicator_of_notMem (not_not_intro ha) n, ?_⟩, c,
      mem_moduliSpace_indicator hc⟩, mem_moduliSpace_indicator hc⟩, fun ⟨n, hn, hc⟩ =>
        ⟨n, hn.1.2, hc⟩⟩
    rw [← hn]
    exact embeddedIndex_congr fun a ha => indicator_of_mem ha n
  have hf : ∀ n ∈ I', (H.moduliSpace J x y n ρs).Finite := fun n hn =>
    h.subset fun c hc => ⟨n, hn.1.2, hc⟩
  have hfin : I'.Finite := by
    choose f hf using fun n : I' => n.2.2
    have := h.to_subtype
    refine finite_coe_iff.1 (Finite.of_injective (fun n => (⟨f n, n, n.2.1.2, hf n⟩ :
      {c | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J x y n ρs})) fun n n' e => ?_)
    have e' : f n = f n' := congrArg Subtype.val e
    exact Subtype.ext (hd n n.2 n' n'.2 _ (hf n) (e' ▸ hf n'))
  rw [curveCount, hU, hfin.ncard_biUnion hf fun n hn n' hn' hne =>
    disjoint_left.2 fun c hc hc' => hne (hd n hn n' hn' c hc hc')]
  refine ((Nat.castAddMonoidHom (ZMod 2)).map_finsum_mem _ hfin).trans
    (finsum_mem_inter_support_eq _ _ _ ?_)
  ext n
  refine ⟨fun hn => ⟨hn.1.1, hn.2⟩, fun hn =>
    ⟨⟨hn.1, nonempty_iff_ne_empty.2 fun e => hn.2 ?_⟩, hn.2⟩⟩
  simp [e]

/-- **The count of curves for a generic structure.**  On a provincially admissible diagram, for a
generic almost complex structure, there are finitely many embedded curves of index one with given
ends and chords, and their number is the sum of the numbers of curves in the classes of index one.
-/
theorem finite_and_curveCount_eq_finsum (hH : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J : H.StructureFamily => ∀ (x y : H.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      {c | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J x y n ρs}.Finite ∧
        H.curveCount J x y ρs =
          ∑ᶠ n ∈ {n | (∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0) ∧ H.embeddedIndex x y n ρs = 1},
            ((H.moduliSpace J x y n ρs).ncard : ZMod 2) := by
  intro V hV hp hc
  obtain ⟨G, hG, hGd, h⟩ := H.holdsForGenericStructure_curveCount_eq_card hH V hV hp hc
  refine ⟨G, hG, hGd, fun J hJ x y ρs => ?_⟩
  obtain ⟨s, hs, -⟩ := h J hJ x y ρs
  have hfin := s.finite_toSet.subset fun c hc => (hs c).2 hc
  exact ⟨hfin, curveCount_eq_finsum hfin⟩

end BorderedFloer.AnalyticBorderedDiagram
