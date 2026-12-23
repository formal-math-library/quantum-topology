/-
The action of mapping classes on the paths between boundary points.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledPaths

/-!
# Paths between boundary points

Homeomorphisms which are isotopic relative to the boundary have the same effect on the classes of
paths between boundary points.

## Main results

* `AdditionalLemmas.Lego.mapClass_eq_of_mk_eq`, `AdditionalLemmas.Lego.isKept_of_mk_eq`
-/

open Surface StableMappingClass
open Path.Homotopic (Quotient)
open scoped Manifold ContDiff

namespace AdditionalLemmas.Lego

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A B : homeoGroup o (∅ : Set S)}
  {x y : S}

/-- **Isotopic homeomorphisms** have one image of each class of paths between boundary points. -/
theorem mapClass_eq_of_mk_eq (h : HomeoMod.mk A = HomeoMod.mk B) (hx : x ∈ (𝓡∂ 2).boundary S)
    (hy : y ∈ (𝓡∂ 2).boundary S) (hAx : (A : S ≃ₜ S) x = x) (hAy : (A : S ≃ₜ S) y = y)
    (hBx : (B : S ≃ₜ S) x = x) (hBy : (B : S ≃ₜ S) y = y) (P : Quotient x y) :
    mapClass ((A : S ≃ₜ S) : C(S, S)) hAx hAy P = mapClass ((B : S ≃ₜ S) : C(S, S)) hBx hBy P := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 h)
  have hfix : ∀ z ∈ (𝓡∂ 2).boundary S, ∀ t, F (t, z) = z := fun z hz t => by
    obtain ⟨k, hk, hkF⟩ := hF t
    exact (hkF z).symm.trans (hk.2.1 z hz)
  refine mapClass_eq_of_homotopicRel ⟨⟨⟨F, h0, h1⟩, fun t z hz => ?_⟩⟩ hAx hAy hBx hBy P
  have hz' : z ∈ (𝓡∂ 2).boundary S := by
    rcases hz with rfl | rfl
    exacts [hx, hy]
  exact (hfix z hz' t).trans (A.2.2.1 z hz').symm

/-- Isotopic homeomorphisms keep the same classes of paths between boundary points. -/
theorem isKept_of_mk_eq (h : HomeoMod.mk A = HomeoMod.mk B) (hx : x ∈ (𝓡∂ 2).boundary S)
    (hy : y ∈ (𝓡∂ 2).boundary S) {P : Quotient x y} (hP : IsKept ((B : S ≃ₜ S) : C(S, S)) P) :
    IsKept ((A : S ≃ₜ S) : C(S, S)) P := by
  obtain ⟨hBx, hBy, hP⟩ := hP
  exact ⟨A.2.2.1 x hx, A.2.2.1 y hy, (mapClass_eq_of_mk_eq h hx hy _ _ hBx hBy P).trans hP⟩

end AdditionalLemmas.Lego
