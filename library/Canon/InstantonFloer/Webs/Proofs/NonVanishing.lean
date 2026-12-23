/-
`J♯` vanishes exactly for the webs with an embedded bridge: proof.
-/
import Canon.InstantonFloer.Webs.Statements
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Vanishing
import Canon.Lemmas.FurtherProofs.TightWeb.Assembly
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.Visible
import Canon.Lemmas.FurtherProofs.WebHomology.Empty
import Canon.Lemmas.FurtherProofs.WebHomology.FiniteClasses
import Canon.Lemmas.FurtherProofs.WebHomology.Official
import Canon.Lemmas.FurtherProofs.WebHomology.Proofs.Glue
import Canon.Lemmas.FurtherProofs.WebHomology.SharpData
import Canon.Lemmas.FurtherProofs.WebHomology.Split
import Canon.Lemmas.FurtherProofs.WebHomology.Proofs.Links

/-!
# Non-vanishing of `J♯`: the proof

## Main result

* `InstantonWeb.subsingleton_homology_iff_isEmbeddedBridge_proved`: **non-vanishing of `J♯`**.
-/

open FurtherProofs FurtherProofs.TightWeb FurtherProofs.WebHomology

namespace InstantonWeb

/-- Visibility is kept by the operations on webs. -/
private theorem isHereditary_isVisible : IsHereditary fun _ _ _ _ o K V => IsVisible o K V :=
  ⟨isVisible_link, isVisible_of_split, isVisible_of_forall_coneCharts,
    fun _ _ => isVisible_of_isTight⟩

attribute [local instance high] CommSemiring.toSemiring CommRing.toCommSemiring in
/-- **Non-vanishing of `J♯`.**

Route: the meridian of an embedded bridge bounds a disk, so no connection is flat and the homology
vanishes (`FurtherProofs.EmbeddedBridge.subsingleton_of_isEmbeddedBridge`).  For the other webs
the published proof compares markings by double covers, with a Gysin sequence
(`FurtherProofs.FreeTwoGroup.ker_le_range_of_isPGroup_two`), and treats the parts of a split web
one by one (`FurtherProofs.WebHomology.isVisible_of_split`).  Excision along spheres with three
marked points removes the vertices (`FurtherProofs.WebHomology.isVisible_of_forall_coneCharts`),
since the theta web that it splits off has homology of rank one
(`FurtherProofs.WebHomology.exists_isTheta`).  Excision along tori leads from the link that is
left to a closed manifold (`FurtherProofs.TightWeb.isVisible_of_isTight`), where integers replace
the coefficients modulo two
(`FurtherProofs.Orbifold.FloerSlice.exists_eq_vecMul_of_isExact_modTwo`).  By Dehn's lemma
(`Canon.Smoothing.exists_nullDisc`) the exterior of the link is a taut sutured manifold
(`FurtherProofs.TightWeb.exists_isTaut`), so Gabai's hierarchies
(`FurtherProofs.PropertyP.IsVisibility.apply_of_isTaut`) give closures with non-zero instanton
homology (`FurtherProofs.MonopoleKnot.Sides.exists_closure_isVisible`,
`FurtherProofs.InstantonKnot.IsVisible.suturedHomology_ne_bot`).

Departures: homology groups are not computed, only shown not to vanish.  For webs without vertices
this follows from a count modulo two (`FurtherProofs.WebHomology.isVisible_link`).  The Hopf link
in the ball is not traded for meridians of the link by the skein exact triangle: it is cut out of
the closed manifold together with the circles of the link
(`FurtherProofs.TightWeb.exists_isTorusCut`), and excision with further Hopf links in 3-spheres
fills them in (`FurtherProofs.TightWeb.IsHopfSum.not_isExact`).  The exterior is taut since
spheres, in place of disks, are made disjoint from those between the vertices
(`FurtherProofs.TightWeb.IsGluing.isTight`).  The hierarchy is one of a closure. -/
theorem subsingleton_homology_iff_isEmbeddedBridge_proved (K : Web) :
    Nonempty (SharpData K) ∧ ∀ a : SharpData K, Module.Finite (ZMod 2) a.homology ∧
      (Subsingleton a.homology ↔ ∃ e : K.Edge, K.IsEmbeddedBridge e) := by
  refine ⟨nonempty_sharpData K, fun a => ⟨?_, fun h => ?_, fun ⟨_, he⟩ =>
    EmbeddedBridge.subsingleton_of_isEmbeddedBridge he⟩⟩
  · have := finite_criticalClass a
    exact inferInstanceAs (Module.Finite (ZMod 2) (a.data.cycles ⧸ a.data.boundaries))
  · by_contra! hK
    exact not_subsingleton_iff_nontrivial.2 (nontrivial_of_isVisible
      (isHereditary_isVisible.of_not_isEmbeddedBridge K (not_exists.2 hK)) a) h

end InstantonWeb
