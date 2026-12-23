import Canon.AlgebraicGeometry.Morphisms.Smooth
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Finite birational morphisms to regular schemes

A finite birational morphism from an integral scheme to a regular integral scheme is an isomorphism,
because a regular ring is integrally closed. So a proper birational morphism from an affine scheme to
a regular separated scheme is an isomorphism.
-/

universe u

open CategoryTheory Limits

namespace ComplementaryLemmas.MinimalSurface

open AlgebraicGeometry

/-- A regular domain is integrally closed. -/
theorem isIntegrallyClosed_of_isRegularRing (R : Type u) [CommRing R] [IsDomain R]
    [IsRegularRing R] : IsIntegrallyClosed R :=
  .of_localization_maximal fun p _ _ => by
    have := IsRegularRing.of_isLocalization p.primeCompl (Localization.AtPrime p)
    have := IsRegularLocalRing.uniqueFactorizationMonoid (Localization.AtPrime p)
    infer_instance

variable {X Y : Scheme.{u}}

/-- The ring of an affine open subset of a regular scheme is regular. -/
theorem isRegularRing_of_isAffineOpen [Y.IsRegular] {W : Y.Opens} (hW : IsAffineOpen W) :
    IsRegularRing Γ(Y, W) := by
  have := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  refine isRegularRing_iff.2 fun p hp => ?_
  let y : PrimeSpectrum Γ(Y, W) := ⟨p, hp⟩
  have hy : hW.fromSpec y ∈ W := hW.range_fromSpec.le (Set.mem_range_self _)
  let _ : Algebra Γ(Y, W) (Y.presheaf.stalk (hW.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨_, hy⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk (hW.fromSpec y)) p := hW.isLocalization_stalk' y hy
  have := Scheme.IsRegular.isRegularLocalRing_stalk (hW.fromSpec y)
  exact .of_ringEquiv (IsLocalization.algEquiv p.primeCompl
    (Y.presheaf.stalk (hW.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

/-- The spectrum of a regular ring is a regular scheme. -/
theorem isRegular_spec (R : CommRingCat.{u}) [IsRegularRing R] : (Spec R).IsRegular where
  isRegularLocalRing_stalk := by
    intro (x : PrimeSpectrum R)
    let _ : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    exact .of_ringEquiv (IsLocalization.algEquiv x.asIdeal.primeCompl
      (Localization.AtPrime x.asIdeal) ((Spec R).presheaf.stalk x)).toRingEquiv

set_option backward.isDefEq.respectTransparency false in
/-- A finite birational morphism from an integral scheme to a regular integral scheme is an
isomorphism. -/
theorem isIso_of_isFinite [IsIntegral X] [IsIntegral Y] [Y.IsRegular] (f : X ⟶ Y) [IsFinite f]
    (V : Y.Opens) (hV : (V : Set Y).Nonempty) [IsIso (f ∣_ V)] : IsIso f := by
  suffices H : ∀ W : Y.Opens, IsAffineOpen W → IsIso (f.app W) by
    rw [← MorphismProperty.isomorphisms.iff, IsZariskiLocalAtTarget.iff_of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme) (fun W : Y.affineOpens => W.1)
      (iSup_affineOpens_eq_top Y)]
    exact fun W => (isIso_morphismRestrict_iff_isIso_app f W.2).2 (H W W.2)
  intro W hW
  rw [ConcreteCategory.isIso_iff_bijective]
  obtain rfl | hW0 := eq_or_ne W ⊥
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0, Subsingleton.elim (α := Γ(X, ⊥)) _ _⟩⟩
  have hW1 : (W : Set Y).Nonempty := W.ne_bot_iff_nonempty.1 hW0
  have : Nonempty W := hW1.to_subtype
  obtain ⟨y, hyV, hyW⟩ := nonempty_preirreducible_inter V.2 W.2 hV hW1
  let U := V.ι ''ᵁ V.ι ⁻¹ᵁ W
  have hUW : U ≤ W := Set.image_preimage_subset _ _
  have hyU : y ∈ U := ⟨⟨y, hyV⟩, hyW, rfl⟩
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  obtain ⟨x, hx⟩ := (f ∣_ V).surjective ⟨y, hyV⟩
  have hxy : f x.1 = y := by
    have h1 : V.ι ((f ∣_ V) x) = f ((f ⁻¹ᵁ V).ι x) := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [hx] at h1
    exact h1.symm
  have : Nonempty (f ⁻¹ᵁ U : X.Opens) := ⟨⟨x.1, show f x.1 ∈ U by rwa [hxy]⟩⟩
  have hU : IsIso (f.app U) := by
    have h1 := morphismRestrict_app f V (V.ι ⁻¹ᵁ W)
    have h2 : IsIso (f.app U ≫ X.presheaf.map
      (eqToHom (image_morphismRestrict_preimage f V (V.ι ⁻¹ᵁ W))).op) := h1 ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (X.presheaf.map
      (eqToHom (image_morphismRestrict_preimage f V (V.ι ⁻¹ᵁ W))).op)
  let i : U ⟶ W := homOfLE hUW
  let j : f ⁻¹ᵁ U ⟶ f ⁻¹ᵁ W := (TopologicalSpace.Opens.map f.base).map i
  have hnat (b : Γ(Y, W)) : f.app U (Y.presheaf.map i.op b) = X.presheaf.map j.op (f.app W b) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, f.naturality]
    rfl
  have hU1 := (ConcreteCategory.isIso_iff_bijective _).1 hU
  have hi := map_injective_of_isIntegral Y i
  have hj := map_injective_of_isIntegral X j
  refine ⟨fun b c hbc => hi (hU1.1 ?_), fun a => ?_⟩
  · rw [hnat, hnat, hbc]
  obtain ⟨b', hb'⟩ := hU1.2 (X.presheaf.map j.op a)
  obtain ⟨p, hp, hpa⟩ := f.isIntegral_app W hW a
  have hpb : p.eval₂ (Y.presheaf.map i.op).hom b' = 0 := by
    refine hU1.1 ?_
    have h1 : (f.app U).hom.comp (Y.presheaf.map i.op).hom =
        (X.presheaf.map j.op).hom.comp (f.app W).hom := RingHom.ext hnat
    change (f.app U).hom _ = (f.app U).hom 0
    rw [Polynomial.hom_eval₂, h1, map_zero]
    change p.eval₂ _ (f.app U b') = 0
    rw [hb']
    exact (Polynomial.hom_eval₂ p (f.app W).hom (X.presheaf.map j.op).hom a).symm.trans
      (by rw [hpa, map_zero])
  have := isRegularRing_of_isAffineOpen hW
  have := isIntegrallyClosed_of_isRegularRing Γ(Y, W)
  have := functionField_isFractionRing_of_isAffineOpen Y W hW
  have hgerm (b : Γ(Y, W)) : Y.germToFunctionField U (Y.presheaf.map i.op b) =
      algebraMap Γ(Y, W) Y.functionField b :=
    TopCat.Presheaf.germ_res_apply Y.presheaf i _ _ b
  have hint : IsIntegral Γ(Y, W) (Y.germToFunctionField U b') := by
    have h1 : algebraMap Γ(Y, W) Y.functionField =
        (Y.germToFunctionField U).hom.comp (Y.presheaf.map i.op).hom :=
      RingHom.ext fun b => (hgerm b).symm
    refine ⟨p, hp, ?_⟩
    rw [h1]
    exact (Polynomial.hom_eval₂ p _ (Y.germToFunctionField U).hom b').symm.trans
      (by rw [hpb, map_zero])
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨b, hj ?_⟩
  rw [← hnat, Y.germToFunctionField_injective U ((hgerm b).trans hb), hb']

/-- A proper birational morphism from an integral affine scheme to a regular separated integral scheme
is an isomorphism. -/
theorem isIso_of_isProper_of_isAffine [IsIntegral X] [IsAffine X] [IsIntegral Y] [Y.IsRegular]
    [Y.IsSeparated] (f : X ⟶ Y) [IsProper f] (V : Y.Opens) (hV : (V : Set Y).Nonempty)
    [IsIso (f ∣_ V)] : IsIso f :=
  have : IsAffineHom f := MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated)
    f (terminal.from Y) inferInstance inferInstance
  have : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
  isIso_of_isFinite f V hV

end ComplementaryLemmas.MinimalSurface
