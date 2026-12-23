import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Étale charts

Flatness may be checked on étale charts, étale charts may be changed to another base, and a smooth
scheme over a ring is étale-locally étale over an affine space.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace ComplementaryLemmas

/-- If `B → C` is faithfully flat and `A → C` is flat, then `A → B` is flat. -/
theorem flat_of_faithfullyFlat_of_flat (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Module.FaithfullyFlat B C]
    [Module.Flat A C] : Module.Flat A B := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := C) f hf
  have h2 : Function.Injective (LinearMap.lTensor C (AlgebraTensorModule.lTensor B B f)) := by
    have : LinearMap.lTensor C (AlgebraTensorModule.lTensor B B f) =
        ((AlgebraTensorModule.cancelBaseChange A B B C P).symm.toLinearMap ∘ₗ
          (AlgebraTensorModule.lTensor B C f)) ∘ₗ
          (AlgebraTensorModule.cancelBaseChange A B B C N).toLinearMap := by
      ext
      simp
    rw [this]
    exact ((AlgebraTensorModule.cancelBaseChange A B B C P).symm.injective.comp h1).comp
      (AlgebraTensorModule.cancelBaseChange A B B C N).injective
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective B C _).1 h2

/-- Flatness may be checked étale-locally on the source. -/
theorem flat_of_forall_exists_etale {X S : Scheme.{u}} (g : X ⟶ S)
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (φ : U ⟶ X), Etale φ ∧ x ∈ Set.range φ ∧ Flat (φ ≫ g)) :
    Flat g := by
  refine Flat.of_stalkMap g fun x ↦ ?_
  obtain ⟨U, φ, hφ, ⟨y, rfl⟩, hfl⟩ := h x
  have h1 : ((φ.stalkMap y).hom.comp (g.stalkMap (φ y)).hom).Flat := by
    have h2 := Flat.stalkMap (φ ≫ g) y
    rw [Scheme.Hom.stalkMap_comp] at h2
    exact h2
  algebraize [(g.stalkMap (φ y)).hom, (φ.stalkMap y).hom,
    (φ.stalkMap y).hom.comp (g.stalkMap (φ y)).hom]
  have : IsLocalHom (algebraMap (X.presheaf.stalk (φ y)) (U.presheaf.stalk y)) :=
    inferInstanceAs <| IsLocalHom (φ.stalkMap y).hom
  have : Module.Flat (X.presheaf.stalk (φ y)) (U.presheaf.stalk y) := Flat.stalkMap φ y
  have : Module.FaithfullyFlat (X.presheaf.stalk (φ y)) (U.presheaf.stalk y) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact flat_of_faithfullyFlat_of_flat _ _ (U.presheaf.stalk y)

/-- Étale charts `φ : U ⟶ X`, `ψ : U ⟶ M` over `S` give étale charts of the base change of `X`
along `t : T ⟶ S` by the base change of `M`. -/
theorem exists_etale_baseChange {X S M T M' U : Scheme.{u}} (g : X ⟶ S) (t : T ⟶ S) (φ : U ⟶ X)
    {m : M ⟶ S} (ψ : U ⟶ M) [Etale φ] [Etale ψ] (h : ψ ≫ m = φ ≫ g) {p : M' ⟶ M} {q : M' ⟶ T}
    (hp : IsPullback p q m t) (y : ↑(pullback g t)) (hy : pullback.fst g t y ∈ Set.range φ) :
    ∃ (V : Scheme.{u}) (φ' : V ⟶ pullback g t) (ψ' : V ⟶ M'), Etale φ' ∧ Etale ψ' ∧
      y ∈ Set.range φ' ∧ ψ' ≫ q = φ' ≫ pullback.snd g t := by
  have hw : (pullback.fst φ (pullback.fst g t) ≫ ψ) ≫ m =
      (pullback.snd φ (pullback.fst g t) ≫ pullback.snd g t) ≫ t := by
    rw [Category.assoc, h, pullback.condition_assoc, pullback.condition, Category.assoc]
  refine ⟨_, pullback.snd φ (pullback.fst g t), hp.lift _ _ hw, inferInstance, ?_, ?_,
    hp.lift_snd _ _ hw⟩
  · have h1 := (IsPullback.of_hasPullback φ (pullback.fst g t)).paste_vert
      (IsPullback.of_hasPullback g t)
    rw [← h, ← hp.lift_snd _ _ hw] at h1
    exact MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_bot h1 (hp.lift_fst _ _ hw).symm hp) inferInstance
  · obtain ⟨u, hu⟩ := hy
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback u y hu
    exact ⟨z, hz⟩

/-- A smooth scheme over `R` is étale-locally étale over an affine space. -/
theorem exists_etale_affineSpace_of_smooth {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) [Smooth g] (x : X) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ X) (n : ℕ) (ψ : U ⟶ Spec (.of (MvPolynomial (Fin n) R))),
      Etale φ ∧ Etale ψ ∧ x ∈ Set.range φ ∧
        ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = φ ≫ g := by
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) trivial
  let ρ : CommRingCat.of R ⟶ Γ(X, V) := Spec.preimage (hV.fromSpec ≫ g)
  have hρ : Spec.map ρ = hV.fromSpec ≫ g := Spec.map_preimage _
  have hsm : Smooth (Spec.map ρ) := by rw [hρ]; infer_instance
  have hsm' : ρ.hom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 hsm
  algebraize [ρ.hom]
  obtain ⟨y, rfl⟩ : x ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  have := y.isPrime
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (S := Γ(X, V)) (p := y.asIdeal)
  have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V)
    (Localization.Away f)))) := inferInstance
  refine ⟨Spec (.of (Localization.Away f)), Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V)
    (Localization.Away f))) ≫ hV.fromSpec, n, Spec.map (CommRingCat.ofHom (algebraMap
    (MvPolynomial (Fin n) R) (Localization.Away f))), inferInstance, ?_, ?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  · have hy : y ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V)
        (Localization.Away f)))) := by
      have := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
      exact this.ge hf
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, by rw [Scheme.Hom.comp_apply]⟩
  · rw [Category.assoc, ← hρ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R) (Localization.Away f) r).symm

end ComplementaryLemmas
