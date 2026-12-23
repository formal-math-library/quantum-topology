import Canon.Lemmas.ComplementaryLemmas.Syntomic.Composition
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.RingTheory.RingHom.FinitePresentation

/-!
# Syntomic morphisms of schemes

Syntomic morphisms are the morphisms that are given, on affine opens, by syntomic algebras. They are
stable under composition and base change, and so are syntomic-étale morphisms.

See more: Stacks Project, Tags 01UB, 01UH and 01UI.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory AlgebraicGeometry

namespace ComplementaryLemmas.Syntomic

/-- An algebra is a local complete intersection if it is one on the members of an open covering. -/
theorem isLocalCompleteIntersection_of_span {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {s : Set A} (hs : Ideal.span s = ⊤)
    (h : ∀ g ∈ s, Algebra.IsLocalCompleteIntersection k (Localization.Away g)) :
    Algebra.IsLocalCompleteIntersection k A := by
  refine isLocalCompleteIntersection_of_isMaximal fun m hm ↦ ?_
  obtain ⟨g, hg, hgm⟩ : ∃ g ∈ s, g ∉ m := by
    by_contra! hc
    exact hm.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  let A' := Localization.Away g
  have : (m.map (algebraMap A A')).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers g) A' m hm.isPrime
    ((Ideal.disjoint_powers_iff_notMem _ hm.isPrime.isRadical).2 hgm)
  obtain ⟨t, ht, n, c, hc, ⟨P⟩, hd⟩ :=
    exists_presentation_of_isLocalCompleteIntersection (h g hg) (m.map (algebraMap A A'))
  let a := (IsLocalization.Away.sec g t).1
  have ha : Associated (algebraMap A A' a) t := IsLocalization.Away.associated_sec_fst g t
  have : IsLocalization.Away (g * a) (Localization.Away t) :=
    IsLocalization.Away.mul_of_associated g a t ha
  let e : Localization.Away t ≃ₐ[A] Localization.Away (g * a) :=
    IsLocalization.algEquiv (Submonoid.powers (g * a)) _ _
  refine ⟨g * a, fun hga ↦ ht ((Ideal.mem_iff_of_associated ha).1 (Ideal.mem_map_of_mem _
    ((hm.isPrime.mem_or_mem hga).resolve_left hgm))), n, c, hc,
    ⟨P.ofAlgEquiv (e.restrictScalars k)⟩, ?_⟩
  rw [← hd, ringKrullDim_eq_of_ringEquiv e.toRingEquiv]

/-- Syntomic homomorphisms of rings. -/
def syntomicHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Algebra.IsSyntomic R S

/-- The structure map of an algebra is a syntomic homomorphism if the algebra is syntomic. -/
theorem syntomicHom_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    syntomicHom (algebraMap R S) ↔ Algebra.IsSyntomic R S := by
  rw [syntomicHom, toAlgebra_algebraMap]

/-- Syntomic homomorphisms are stable under composition. -/
theorem stableUnderComposition : RingHom.StableUnderComposition @syntomicHom.{u} := by
  intro R S T _ _ _ f g hf hg
  algebraize [f, g, g.comp f]
  exact isSyntomic_trans hf hg

/-- Localisation at an element is syntomic. -/
theorem holdsForLocalizationAway : RingHom.HoldsForLocalizationAway @syntomicHom.{u} := by
  intro R S _ _ _ r _
  exact syntomicHom_algebraMap.2 (isSyntomic_away (isSyntomic_self R) r)

/-- Syntomic homomorphisms respect isomorphisms. -/
theorem respectsIso : RingHom.RespectsIso @syntomicHom.{u} :=
  stableUnderComposition.respectsIso fun e ↦ holdsForLocalizationAway.of_bijective _ _ e.bijective

/-- Syntomic homomorphisms are stable under base change. -/
theorem isStableUnderBaseChange : RingHom.IsStableUnderBaseChange @syntomicHom.{u} := by
  refine .mk respectsIso ?_
  introv H
  rw [syntomicHom_algebraMap] at H ⊢
  exact isSyntomic_baseChange H S

/-- Syntomic homomorphisms can be recognised on an open covering of the target. -/
theorem ofLocalizationSpanTarget : RingHom.OfLocalizationSpanTarget @syntomicHom.{u} := by
  intro R S _ _ f s hs hf
  algebraize [f]
  have h (g) (hg : g ∈ s) : Algebra.IsSyntomic R (Localization.Away g) := by
    have := hf ⟨g, hg⟩
    rwa [← f.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_eq, syntomicHom_algebraMap] at this
  refine ⟨?_, ?_, fun p _ ↦ ?_⟩
  · exact RingHom.Flat.ofLocalizationSpanTarget f s hs fun g ↦
      @Algebra.IsSyntomic.flat _ _ _ _ (_) (hf g)
  · exact RingHom.finitePresentation_ofLocalizationSpanTarget f s hs fun g ↦
      @Algebra.IsSyntomic.finitePresentation _ _ _ _ (_) (hf g)
  · let i : S →ₐ[R] p.ResidueField ⊗[R] S := Algebra.TensorProduct.includeRight
    refine isLocalCompleteIntersection_of_span (s := i '' s) ?_ ?_
    · rw [← RingHom.coe_coe, ← Ideal.map_span, hs, Ideal.map_top]
    · rintro _ ⟨g, hg, rfl⟩
      exact isLocalCompleteIntersection_congr (IsLocalization.Away.tensorProductEquivTMulRight R
        p.ResidueField g (Localization.Away g)) ((h g hg).isLocalCompleteIntersection_fiber p)

/-- Being syntomic is a local property of homomorphisms of rings. -/
theorem propertyIsLocal : RingHom.PropertyIsLocal @syntomicHom.{u} where
  localizationAwayPreserves := isStableUnderBaseChange.localizationPreserves.away
  ofLocalizationSpanTarget := ofLocalizationSpanTarget
  ofLocalizationSpan := ofLocalizationSpanTarget.ofLocalizationSpan
    (stableUnderComposition.stableUnderCompositionWithLocalizationAway holdsForLocalizationAway).1
  StableUnderCompositionWithLocalizationAwayTarget :=
    (stableUnderComposition.stableUnderCompositionWithLocalizationAway holdsForLocalizationAway).2

/-- Syntomic morphisms are the morphisms that are given by syntomic algebras on affine opens. -/
instance hasRingHomProperty : HasRingHomProperty @Syntomic.{u} syntomicHom where
  isLocal_ringHomProperty := propertyIsLocal
  eq_affineLocally' := by
    have : HasRingHomProperty (affineLocally @syntomicHom.{u}) syntomicHom := ⟨propertyIsLocal, rfl⟩
    ext X Y f
    rw [HasRingHomProperty.iff_exists_appLE (P := affineLocally @syntomicHom.{u})
      (stableUnderComposition.stableUnderCompositionWithLocalizationAway
        holdsForLocalizationAway).1]
    exact ⟨fun h ↦ h.exists_affine, fun h ↦ ⟨h⟩⟩

instance isStableUnderComposition : MorphismProperty.IsStableUnderComposition @Syntomic.{u} :=
  HasRingHomProperty.stableUnderComposition stableUnderComposition

instance isStableUnderBaseChange_syntomic :
    MorphismProperty.IsStableUnderBaseChange @Syntomic.{u} :=
  HasRingHomProperty.isStableUnderBaseChange isStableUnderBaseChange

/-- The locus where `p` is invertible pulls back to the locus where `p` is invertible. -/
theorem preimage_basicOpen_natCast {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) :
    f ⁻¹ᵁ Y.basicOpen (p : Γ(Y, ⊤)) = X.basicOpen (p : Γ(X, ⊤)) := by
  rw [Scheme.preimage_basicOpen_top, map_natCast]

set_option backward.isDefEq.respectTransparency.types false in
/-- Syntomic-étale morphisms are stable under composition. -/
theorem syntomicEtale_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : ℕ)
    [hf : SyntomicEtale p f] [hg : SyntomicEtale p g] : SyntomicEtale p (f ≫ g) where
  toSyntomic := MorphismProperty.comp_mem @Syntomic f g hf.toSyntomic hg.toSyntomic
  etale_restrict := by
    have h (U : Y.Opens) (hU : U = Y.basicOpen (p : Γ(Y, ⊤))) : Etale (f ∣_ U) := by
      subst hU
      exact hf.etale_restrict
    rw [morphismRestrict_comp]
    exact MorphismProperty.comp_mem @Etale _ _ (h _ (preimage_basicOpen_natCast g p))
      hg.etale_restrict

/-- Syntomic-étale morphisms are stable under base change. -/
theorem syntomicEtale_of_isPullback {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} {g : Y' ⟶ Y} (h : IsPullback g' f' f g) (p : ℕ) [hf : SyntomicEtale p f] :
    SyntomicEtale p f' where
  toSyntomic := MorphismProperty.of_isPullback (P := @Syntomic) h hf.toSyntomic
  etale_restrict := by
    have e : Y'.basicOpen (p : Γ(Y', ⊤)) ≤ g ⁻¹ᵁ Y.basicOpen (p : Γ(Y, ⊤)) :=
      (preimage_basicOpen_natCast g p).ge
    have e' : f' ⁻¹ᵁ Y'.basicOpen (p : Γ(Y', ⊤)) ≤ g' ⁻¹ᵁ f ⁻¹ᵁ Y.basicOpen (p : Γ(Y, ⊤)) := by
      simp only [preimage_basicOpen_natCast, le_refl]
    have key := ((isPullback_morphismRestrict f' (Y'.basicOpen (p : Γ(Y', ⊤)))).paste_vert h.flip)
    rw [← Scheme.Hom.resLE_comp_ι g e, ← Scheme.Hom.resLE_comp_ι g' e'] at key
    refine MorphismProperty.of_isPullback (P := @Etale) (key.of_bot ?_
      (isPullback_morphismRestrict f (Y.basicOpen (p : Γ(Y, ⊤))))).flip hf.etale_restrict
    rw [← cancel_mono (Y.basicOpen (p : Γ(Y, ⊤))).ι, Category.assoc, Category.assoc,
      Scheme.Hom.resLE_comp_ι, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι,
      Category.assoc, ← h.w, ← Category.assoc, ← Scheme.Hom.resLE_comp_ι g' e', Category.assoc]

/-- If `p = 0` on `Y`, then each syntomic morphism to `Y` is syntomic-étale. -/
theorem syntomicEtale_of_natCast_eq_zero {X Y : Scheme.{u}} (f : X ⟶ Y) {p : ℕ}
    (hp : (p : Γ(Y, ⊤)) = 0) [Syntomic f] : SyntomicEtale p f where
  etale_restrict := by
    have : IsEmpty (Y.basicOpen (p : Γ(Y, ⊤))) := by
      rw [hp, Scheme.basicOpen_zero]
      exact ⟨fun y ↦ y.2⟩
    have := isIso_of_isEmpty (f ∣_ Y.basicOpen (p : Γ(Y, ⊤)))
    infer_instance

end ComplementaryLemmas.Syntomic
