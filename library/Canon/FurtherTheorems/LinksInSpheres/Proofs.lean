/-
Khovanov–Rozansky homology extends to links in 3-spheres: the proof.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Proofs.DrawnLinks
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Proofs.Inputs
import Canon.FurtherTheorems.LinksInSpheres.Statements

/-!
# Khovanov–Rozansky homology for links in 3-spheres: the proof

The 3-sphere less a point sees a link in it as a link of space, which gives the homology.  A
cobordism acts by what is seen of it from a path off its surface.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_extendsKhR_proved`
-/

open FoamCat
open FloerLinks.Ball hiding linkMap
open KhovanovStudies.RingMachine (linkMap)

namespace FurtherTheorems.LinksInSpheres

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- For every `N ≥ 1` the integral Khovanov–Rozansky homology `KhR_N` extends to a link homology for
links in 3-spheres.

Route: as in the source, a link has the homology of the link of space that the 3-sphere less a point
sees, and a cobordism acts by what is seen of it from a path off its surface.  The source cites its
sweep-around theorem, here `sphereBlind`, and its results on links in 3-balls, here the rest of
`hasSphereInputs`.  The map does not depend on the path by `agree_of_isChartReading`.  Departures:
in place of flat sections over the complement of a link one marking is chosen for it, and the map of
the cylinder compares any two (`markingEquiv`); the paths are segments of product coordinates, and
two systems of coordinates are compared by isotopies of the shell (`agree_id`), not by generators of
the fundamental group of the complement; no step uses the framing of a cobordism, so every oriented
one has a map (`orientedMap`). -/
theorem exists_extendsKhR_proved (N : ℕ) (hN : 1 ≤ N) : ∃ F : LinkHomology, ExtendsKhR N F := by
  have hO : HasOneMovieMap N ℤ := hasOneMovieMap hN
  have H : HasSphereInputs N ℤ := hasSphereInputs hN
  refine ⟨sphereHomology H, fun _ _ => orientedMap H,
    ⟨fun _ _ _ _ _ _ _ _ => orientedMap_eq_comp H, fun _ _ C => (classMap_mk H C).symm⟩,
    fun X K hK => (valueEquiv H (euclideanMarking hK)).trans (drawnEquiv hO X),
    fun X K hK p x => ?_, fun X Y K K' hK hK' S C hC f => ?_⟩
  · have h := drawnEquiv_mem_part hO (valueEquiv_lof_mem_part H (euclideanMarking hK) p x)
    have e : p + (0, ((N : ℤ) - 1) * framingShift (ofSphereLink K).link) = framedDegree N X p :=
      Prod.ext (add_zero _)
        (congrArg (fun w => p.2 + ((N : ℤ) - 1) * w) (framingShift_of_isVerticalLink X hK))
    rw [e] at h
    exact h
  · have h : ∀ x, valueEquiv H (euclideanMarking hK')
        ((orientedMap H C).toLinearMap x) =
          linkMap H.maps S (valueEquiv H (euclideanMarking hK) x) := fun x =>
      (valueEquiv_orientedMap H ..).trans
        (LinearMap.congr_fun (cobordismMap_of_isEuclidean H hK hK' hC) _)
    refine (isMovieMap_iff hO H.maps).trans ⟨fun hf x => ?_, fun hf y => ?_⟩
    · exact (hf _).trans (congrArg (drawnEquiv hO Y) (h x).symm)
    · obtain ⟨x, rfl⟩ := (valueEquiv H (euclideanMarking hK)).surjective y
      exact (hf x).trans (congrArg (drawnEquiv hO Y) (h x))

end FurtherTheorems.LinksInSpheres
