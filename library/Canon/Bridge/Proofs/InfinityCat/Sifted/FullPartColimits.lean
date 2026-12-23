import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.Sifted.PresheavesSiftedColimits
import Canon.Bridge.Proofs.InfinityCat.Sifted.SpacesFiniteProducts
import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftSifted
import Canon.InfinityCat.SiftedColimitPreservation
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.Transport.UliftCocone

/-!
# Sifted colimits in full parts, in every universe

The inclusion of a full part that is closed under small sifted colimits, in an infinity-category
having them, preserves them; and the lift to a larger universe of a map preserving small sifted
colimits preserves them.  So the lifted inclusion of the sifted cocompletion in the presheaves
preserves small sifted colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (4).

## Main results

* `InfinityCat.preservesSiftedColimits_fullSubcomplex_ι`
* `InfinityCat.PreservesSiftedColimits.ulift`
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- The inclusion of a full part closed under small sifted colimits preserves them, if the whole
has them. -/
theorem preservesSiftedColimits_fullSubcomplex_ι {X : SSet.{u}} [SSet.Quasicategory X]
    {P : Set (X _⦋0⦌)} (hX : HasSiftedColimits.{w} X)
    (hP : IsClosedUnderSiftedColimits.{w} (fullSubcomplex X P)) :
    PreservesSiftedColimits.{w} (fullSubcomplex X P).ι := fun K hK hs p c hc ↦ by
  obtain ⟨d, hd⟩ := hX K hK hs (p ≫ (fullSubcomplex X P).ι)
  exact mapsToColimit_fullSubcomplex_ι hd
    ((vertex_mem_fullSubcomplex_iff _).1 (hP K hK hs p d hd)) hc

/-- The lift to a larger universe of a map preserving small sifted colimits preserves them. -/
theorem PreservesSiftedColimits.ulift [UnivLE.{w, u}] {X Y : SSet.{u}} [SSet.Quasicategory X]
    [SSet.Quasicategory Y] {F : X ⟶ Y} (hF : PreservesSiftedColimits.{w} F) :
    PreservesSiftedColimits.{w} (SSet.uliftFunctor.{v}.map F) := fun A hA hs p' c' hc' ↦ by
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w} A
  obtain ⟨p, hp⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ p')
  obtain ⟨c, hc, hx⟩ := exists_cocone_of_ulift e hp.symm c'
  exact (mapsToColimit_ulift_iff hc hx F).2 (hF K hK
    ((isSifted_ulift_iff K).1 (hs.of_iso e.symm)) p c ((isColimitCocone_sset_ulift_iff hc hx).1 hc'))

/-- The lifted inclusion of the sifted cocompletion in the presheaves preserves small sifted
colimits. -/
theorem preservesSiftedColimits_ulift_siftedCocompletion_ι {C : SSet.{w + 1}}
    [SSet.Quasicategory (presheaves.{w} C)]
    [SSet.Quasicategory (siftedCocompletion C : SSet.{w + 1})]
    (hS : SSet.IsCocomplete.{w} kanComplexNerve.{w}) :
    PreservesSiftedColimits.{w}
      (SSet.uliftFunctor.{v, w + 1}.map (siftedCocompletion C).ι) :=
  PreservesSiftedColimits.ulift.{w, v, w + 1} (preservesSiftedColimits_fullSubcomplex_ι.{w, w + 1}
    (hasSiftedColimits_presheaves hS C)
    (isClosedUnderSiftedColimits_siftedCocompletion_of_isCocomplete hS))

end InfinityCat
