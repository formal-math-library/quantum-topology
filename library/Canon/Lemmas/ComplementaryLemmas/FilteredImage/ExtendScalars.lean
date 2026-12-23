import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Extension of scalars of étale sheaves along an isomorphism of rings

Extension of scalars of étale sheaves of modules along a bijective ring homomorphism is an
equivalence. On the spectrum of a separably closed field there is a nonzero étale sheaf of modules
over every nonzero ring.

## Main results

* `ComplementaryLemmas.FilteredImage.isEquivalence_extendScalars`
* `ComplementaryLemmas.FilteredImage.exists_not_isZero`
-/

noncomputable section

namespace ComplementaryLemmas.FilteredImage

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

variable (X : Scheme.{u}) {S T : Type u} [CommRing S] [CommRing T]

/-- Restriction of scalars preserves étale sheaves. -/
theorem hasSheafCompose_restrictScalars (f : S →+* T) :
    X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars.{u} f) :=
  have : PreservesLimitsOfSize.{u, u + 1} (ModuleCat.restrictScalars.{u} f) :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).rightAdjoint_preservesLimits
  inferInstance

/-- Extension of scalars of étale sheaves is additive. -/
theorem additive_extendScalars (f : S →+* T) :
    (Sheaf.composeAndSheafify X.smallEtaleTopology
      (ModuleCat.extendScalars.{u, u, u} f)).Additive :=
  have : (ModuleCat.extendScalars.{u, u, u} f).Additive :=
    (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
  inferInstance

/-- Restriction of scalars of étale sheaves along a ring isomorphism is an equivalence. -/
theorem isEquivalence_restrictScalars (e : S ≃+* T) :
    have := hasSheafCompose_restrictScalars X e.toRingHom
    (sheafCompose X.smallEtaleTopology
      (ModuleCat.restrictScalars.{u} e.toRingHom)).IsEquivalence := by
  have := hasSheafCompose_restrictScalars X e.toRingHom
  have := hasSheafCompose_restrictScalars X e.symm.toRingHom
  have : (sheafCompose X.smallEtaleTopology
      (ModuleCat.restrictScalars.{u} e.toRingHom)).EssSurj :=
    ⟨fun Y ↦
      ⟨(sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{u} e.symm.toRingHom)).obj Y,
        ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso (Functor.isoWhiskerLeft Y.obj
          (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.symm).unitIso.symm)⟩⟩⟩
  exact { }

/-- **Extension of scalars of étale sheaves along a bijective ring map is an equivalence.** -/
theorem isEquivalence_extendScalars (f : S →+* T) (hf : Function.Bijective f) :
    (Sheaf.composeAndSheafify X.smallEtaleTopology
      (ModuleCat.extendScalars.{u, u, u} f)).IsEquivalence := by
  have := hasSheafCompose_restrictScalars X f
  have : (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{u} f)).IsEquivalence :=
    isEquivalence_restrictScalars X (RingEquiv.ofBijective f hf)
  exact (Sheaf.adjunction X.smallEtaleTopology
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f)).isEquivalence_left_of_isEquivalence_right

/-- **On the spectrum of a separably closed field there is a nonzero étale sheaf of modules** over
every nonzero ring. -/
theorem exists_not_isZero (Ω : Type u) [Field Ω] [IsSepClosed Ω] (S : Type u) [CommRing S]
    [Nontrivial S] :
    ∃ M : Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} S), ¬ IsZero M := by
  let Φ := Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))
  refine ⟨Φ.skyscraperSheafFunctor.obj (ModuleCat.of S S), fun h ↦ ?_⟩
  let U : (Spec (.of Ω)).Etale := .mk (𝟙 _)
  have x : Φ.fiber.obj U := Over.homMk (𝟙 _)
  have h₁ : IsZero (∏ᶜ fun _ : Φ.fiber.obj U ↦ ModuleCat.of S S) :=
    ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).map_isZero h)
  have h₂ : IsZero (ModuleCat.of S S) :=
    .of_epi (Pi.π (fun _ : Φ.fiber.obj U ↦ ModuleCat.of S S) x) h₁
  exact not_subsingleton S (ModuleCat.subsingleton_of_isZero h₂)

end ComplementaryLemmas.FilteredImage

end
