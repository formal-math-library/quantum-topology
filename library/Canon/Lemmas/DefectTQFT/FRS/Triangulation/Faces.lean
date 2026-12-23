/-
Complements under a map which shrinks parts of a compact set.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Faces under shrinking

A continuous map of a compact subset `Y` of a space onto a Hausdorff space, which is injective away
from a set `S`, is a homeomorphism away from `S` and its image.  So the components of the two
complements are the same.

## Main results

* `DefectTQFT.FRS.nonempty_homeomorph_connectedComponentIn`
-/

open Set

namespace DefectTQFT.FRS

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z] {Y S : Set X}
  {T : Set Z} {r : X → Z}

/-- The inverse of a continuous map of a compact set onto a Hausdorff space is continuous away from
the points with several preimages. -/
theorem exists_continuousOn_inverse (hY : IsCompact Y) (hr : ContinuousOn r Y)
    (hsurj : SurjOn r Y univ) (hT : ∀ x ∈ Y, r x ∈ T ↔ x ∈ S) (hinj : InjOn r (Y \ S)) :
    ∃ g : Z → X, ContinuousOn g Tᶜ ∧ MapsTo g Tᶜ (Y \ S) ∧ (∀ z ∈ Tᶜ, r (g z) = z) ∧
      ∀ x ∈ Y \ S, g (r x) = x := by
  choose g hgY hg using fun z => hsurj (mem_univ z)
  have hgS : MapsTo g Tᶜ (Y \ S) := fun z hz =>
    ⟨hgY z, fun h => hz (hg z ▸ (hT _ (hgY z)).2 h)⟩
  have hgr : ∀ x ∈ Y \ S, g (r x) = x := fun x hx => hinj
    (hgS fun h => hx.2 ((hT x hx.1).1 h)) hx (hg _)
  refine ⟨g, ?_, hgS, fun z _ => hg z, hgr⟩
  rw [continuousOn_iff_isClosed]
  intro F hF
  refine ⟨r '' (Y ∩ F), ((hY.inter_right hF).image_of_continuousOn
    (hr.mono inter_subset_left)).isClosed, ?_⟩
  ext z
  constructor
  · exact fun ⟨hz, hzT⟩ => ⟨⟨g z, ⟨hgY z, hz⟩, hg z⟩, hzT⟩
  · rintro ⟨⟨x, hx, rfl⟩, hzT⟩
    refine ⟨?_, hzT⟩
    rw [mem_preimage, hgr x ⟨hx.1, fun h => hzT ((hT x hx.1).2 h)⟩]
    exact hx.2

/-- **Faces under shrinking.**  A continuous map of a compact set `Y` onto a Hausdorff space, which
is injective away from a set `S` that separates `Y` from the rest, gives homeomorphisms of the
components of the complement of `S` in `Y` with the components of the complement of its image. -/
theorem nonempty_homeomorph_connectedComponentIn (hY : IsCompact Y) (hr : ContinuousOn r Y)
    (hsurj : SurjOn r Y univ) (hT : ∀ x ∈ Y, r x ∈ T ↔ x ∈ S) (hinj : InjOn r (Y \ S))
    (ho : IsOpen (Y \ S)) (ho' : IsOpen (Yᶜ \ S)) {x : X} (hx : x ∈ Y \ S) :
    Nonempty (connectedComponentIn Sᶜ x ≃ₜ connectedComponentIn Tᶜ (r x)) := by
  obtain ⟨g, hg, hgS, hrg, hgr⟩ := exists_continuousOn_inverse hY hr hsurj hT hinj
  have hxT : r x ∈ Tᶜ := fun h => hx.2 ((hT x hx.1).1 h)
  have hC : connectedComponentIn Sᶜ x ⊆ Y \ S := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho ho'
      (disjoint_left.2 fun y hy hy' => hy'.1 hy.1) (fun y hy => ?_)
      ⟨x, mem_connectedComponentIn hx.2, hx⟩
    have hyS := connectedComponentIn_subset _ _ hy
    by_cases h : y ∈ Y
    exacts [.inl ⟨h, hyS⟩, .inr ⟨h, hyS⟩]
  have hrC : MapsTo r (connectedComponentIn Sᶜ x) (connectedComponentIn Tᶜ (r x)) := by
    refine mapsTo_iff_image_subset.2 (IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ (hr.mono fun y hy => (hC hy).1))
      (mem_image_of_mem _ (mem_connectedComponentIn hx.2)) ?_)
    rintro _ ⟨y, hy, rfl⟩ h
    exact (hC hy).2 ((hT y (hC hy).1).1 h)
  have hgD : MapsTo g (connectedComponentIn Tᶜ (r x)) (connectedComponentIn Sᶜ x) := by
    refine mapsTo_iff_image_subset.2 (IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ (hg.mono (connectedComponentIn_subset _ _)))
      ⟨r x, mem_connectedComponentIn hxT, hgr x hx⟩ ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (hgS (connectedComponentIn_subset _ _ hz)).2
  exact ⟨{
    toFun := hrC.restrict
    invFun := hgD.restrict
    left_inv := fun y => Subtype.ext (hgr y (hC y.2))
    right_inv := fun z => Subtype.ext (hrg z (connectedComponentIn_subset _ _ z.2))
    continuous_toFun := (hr.mono fun y hy => (hC hy).1).mapsToRestrict hrC
    continuous_invFun := (hg.mono (connectedComponentIn_subset _ _)).mapsToRestrict hgD }⟩

end DefectTQFT.FRS
