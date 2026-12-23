import Canon.Bridge.Proofs.InfinityCat.IndExtension.Extension
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.InfinityCat.FamilyFibreOne
import Canon.Lemmas.InfinityCat.IndCompletionIso
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Fibrewise Ind-completions and base change

The base change of a fibrewise Ind-completion along a map of bases is a fibrewise Ind-completion:
the fibres and the transport functors of a base change are those of the family.

## Main results

* `InfinityCat.IsFibrewiseIndCompletion.of_isPullback`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- **Fibrewise Ind-completions are stable under base change.** -/
theorem IsFibrewiseIndCompletion.of_isPullback {S S' X X' Y Y' : SSet.{u}} {p : X ⟶ S}
    {q : Y ⟶ S} {i : X ⟶ Y} (hi : IsFibrewiseIndCompletion.{w} p q i) {g : S' ⟶ S}
    {t : X' ⟶ X} {p' : X' ⟶ S'} (sq : IsPullback t p' p g)
    {t' : Y' ⟶ Y} {q' : Y' ⟶ S'} (sq' : IsPullback t' q' q g) {i' : X' ⟶ Y'}
    (hip : i' ≫ q' = p') (hit : i' ≫ t' = t ≫ i) :
    IsFibrewiseIndCompletion.{w} p' q' i' := by
  obtain ⟨hp, hq, hpres, ⟨hiq, hind⟩, htr⟩ := hi
  have hp' := hp.of_isPullback sq
  have hq' := hq.of_isPullback sq'
  refine ⟨hp', hq', fun e he => IsCoCartesianEdge.of_isPullback sq' ?_, ⟨hip, fun s => ?_⟩,
    fun s s' f F hF => ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hit _) e) ▸
      hpres _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq e).2 he)
  · rw [fibreMap_eq_of_isPullback sq sq' hiq hip hit s]
    exact (hind (g.app _ s)).of_iso (fibreIsoOfIsPullback sq s).symm
      (fibreIsoOfIsPullback sq' s).symm (by simp)
  · obtain ⟨F₀, hF₀⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (f.map g)
    have := hq'.1
    exact ((htr _ _ _ F₀ hF₀).iso_comp_iso (fibreIsoOfIsPullback sq' s)
      (fibreIsoOfIsPullback sq' s').symm).of_areNaturallyEquivalent
        ((hF₀.of_isPullback sq' f).areNaturallyEquivalent hq' rfl hF)

end InfinityCat
