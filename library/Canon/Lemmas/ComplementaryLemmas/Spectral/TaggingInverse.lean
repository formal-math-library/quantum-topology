import Canon.Lemmas.ComplementaryLemmas.Spectral.TaggingValues

/-!
# Classes of taggings and isomorphisms of rings

A map of functors over a ring map `π₀A → π₀A'` may carry a class of taggings to another. If the ring
map is an isomorphism and a homeomorphism, the inverse of the map of functors carries it back.

## Main results

* `ComplementaryLemmas.TaggingValue.carriesTaggings_symm`: inverses carry classes of taggings back.
* `ComplementaryLemmas.TaggingValue.isIdealOfDefinition_map`: isomorphisms of topological rings preserve
  ideals of definition.
-/

universe w v u

open CategoryTheory
open CommAlgCat (restrictScalars)

noncomputable section

namespace ComplementaryLemmas.TaggingValue

open AdicEInfinityRing

/-- A ring with an ideal of definition is a topological ring. -/
theorem isTopologicalRing_of_isIdealOfDefinition {S : Type*} [CommRing S] [TopologicalSpace S]
    {I : Ideal S} (hI : IsIdealOfDefinition I) : IsTopologicalRing S := by
  have h := hI.2
  unfold IsAdic at h
  rw [h]
  exact (Ideal.nonarchimedean I).toIsTopologicalRing

/-- The image of an ideal of definition under a homeomorphic isomorphism of rings. -/
theorem isIdealOfDefinition_map {S T : Type*} [CommRing S] [CommRing T] [TopologicalSpace S]
    [TopologicalSpace T] [IsTopologicalRing T] {φ : S →+* T} {ψ : T →+* S} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h : ∀ a, ψ (φ a) = a) (h' : ∀ a, φ (ψ a) = a) {I : Ideal S}
    (hI : IsIdealOfDefinition I) : IsIdealOfDefinition (I.map φ) := by
  have := isTopologicalRing_of_isIdealOfDefinition hI
  obtain ⟨h₁, h₂⟩ := isAdic_iff.1 hI.2
  have key (n : ℕ) (x : T) : x ∈ I.map φ ^ n ↔ ψ x ∈ I ^ n := by
    rw [← Ideal.map_pow]
    refine ⟨fun hx => ?_, fun hx => h' x ▸ Ideal.mem_map_of_mem φ hx⟩
    refine (Ideal.map_le_iff_le_comap (K := (I ^ n).comap ψ)).2 (fun a ha => ?_) hx
    rwa [Ideal.mem_comap, Ideal.mem_comap, h]
  refine ⟨hI.1.map _, isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩⟩
  · convert (h₁ n).preimage hψ using 1
    exact Set.ext (key n)
  · obtain ⟨n, hn⟩ := h₂ (φ ⁻¹' s) (hφ.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
    exact ⟨n, fun x hx => h' x ▸ hn ((key n x).1 hx)⟩

variable {P : Operad.EInfinityPair.{u}} {R₀ : Type u} [CommRing R₀] {V : Type v} [Category.{w} V]
  {A A' : AdicEInfinityRing P} {G₀ : CommAlgCat.{u} R₀ ⥤ V} {G : CommAlgCat.{u} A.pi0.ring ⥤ V}
  {G' : CommAlgCat.{u} A'.pi0.ring ⥤ V}

/-- The inverse of a map of functors over an isomorphism of rings carries classes of taggings
back. -/
theorem carriesTaggings_symm {φ : A.pi0.ring →+* A'.pi0.ring} {ψ : A'.pi0.ring →+* A.pi0.ring}
    (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ a, ψ (φ a) = a) (h' : ∀ a, φ (ψ a) = a)
    {θ : G' ⟶ restrictScalars φ ⋙ G} {η : G ⟶ restrictScalars ψ ⋙ G'} [∀ Y, Mono (θ.app Y)]
    (hη : ∀ Y, ∃ v : Y ⟶ (restrictScalars φ).obj ((restrictScalars ψ).obj Y),
      (∀ y, v.hom y = y) ∧ η.app Y ≫ θ.app ((restrictScalars ψ).obj Y) = G.map v)
    {c : Quot (Tagging.Rel (G₀ := G₀) (G := G))} {c' : Quot (Tagging.Rel (G₀ := G₀) (G := G'))}
    (H : CarriesTaggings φ θ c c') : CarriesTaggings ψ η c' c := by
  obtain ⟨t, t', J, hJ, hI, rfl, rfl, H⟩ := H
  obtain ⟨K, HK⟩ := isCompatible_iff.1 H
  have : IsTopologicalRing A.pi0.ring :=
    isTopologicalRing_of_isIdealOfDefinition t.isIdealOfDefinition
  have hK := isIdealOfDefinition_map hψ hφ h' h HK.isIdealOfDefinition
  have hle : t.I ≤ K.map ψ := fun a ha =>
    h a ▸ Ideal.mem_map_of_mem ψ (HK.le' (hI (Ideal.mem_map_of_mem φ ha)))
  refine ⟨t', t, K.map ψ, hK, Ideal.map_mono HK.le, rfl, rfl, isCompatible_iff.2 ⟨K.map ψ, hK, hle,
    le_rfl, fun {r a b} ha hb => ?_, fun {X Y} e he he' hY => ?_⟩⟩
  · obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (t'.μ r)
    have h₁ := HK.sub_mem ha'.symm (congrArg (Ideal.quotientMap J φ
      (Ideal.map_le_iff_le_comap.1 hI)) ha)
    have h₂ := (congrArg (Ideal.quotientMap (K.map ψ) ψ
      (Ideal.map_le_iff_le_comap.1 (Ideal.map_mono HK.le))) ha').trans hb
    have h₃ := Ideal.Quotient.eq.1 h₂
    have h₄ := Ideal.mem_map_of_mem ψ h₁
    rw [map_sub, h] at h₄
    convert (K.map ψ).sub_mem h₃ h₄ using 1
    ring
  · obtain ⟨v, hv, hv'⟩ := hη Y
    have hY' : ∀ a ∈ K, algebraMap _ ((restrictScalars ψ).obj Y) a = 0 :=
      fun a ha => hY _ (Ideal.mem_map_of_mem ψ ha)
    have h₁ := HK.fits (fits_map he') hY'
    refine (cancel_mono (θ.app ((restrictScalars ψ).obj Y))).1 ?_
    rw [value_tagging_map, HK.value_eq (restrict ψ e) (fits_map he') h₁ hY', value_tagging_map,
      Category.assoc, hv']
    exact value_map v he _ fun x => hv _

end ComplementaryLemmas.TaggingValue
