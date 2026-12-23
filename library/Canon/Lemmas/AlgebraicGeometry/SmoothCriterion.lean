import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The infinitesimal criterion for smoothness

A morphism locally of finite presentation is smooth if it lifts the points of affine schemes along
the quotients by ideals with square zero.

## Main results

* `AlgebraicGeometry.Smooth.of_exists_lift`
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A map from an affine scheme has its image in a subset if its restriction along the quotient by a
nilpotent ideal does. -/
theorem range_subset_of_isNilpotent {A : Type u} [CommRing A] {I : Ideal A} (hI : IsNilpotent I)
    (l : Spec (.of A) ⟶ X) (U : Set X)
    (h : Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l) ⊆ U) :
    Set.range l ⊆ U := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    obtain ⟨n, hn⟩ := hI
    exact x.isPrime.le_of_pow_le (hn.trans_le bot_le)
  obtain ⟨y, rfl⟩ := hx
  exact h ⟨y, rfl⟩

/-- **The infinitesimal criterion.** A morphism locally of finite presentation that lifts the points
of affine schemes along the quotients by ideals with square zero is smooth. -/
theorem Smooth.of_exists_lift [LocallyOfFinitePresentation f]
    (hf : ∀ (A : Type u) [CommRing A] (I : Ideal A), I ^ 2 = ⊥ → ∀ (g : Spec (.of (A ⧸ I)) ⟶ X)
      (h : Spec (.of A) ⟶ Y), g ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ h →
      ∃ l : Spec (.of A) ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l = g ∧
        l ≫ f = h) : Smooth f where
  smooth_appLE {U} hU {V} hV e := by
    algebraize [(f.appLE U V e).hom]
    refine ⟨.of_comp_surjective fun B _ _ I hI φ ↦ ?_, f.finitePresentation_appLE hU hV e⟩
    obtain ⟨l, hl, hl'⟩ := hf B I hI (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV.fromSpec)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) B)) ≫ hU.fromSpec) (by
        rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, ← Category.assoc,
          ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        exact congrArg (fun q ↦ Spec.map (CommRingCat.ofHom q) ≫ hU.fromSpec) φ.comp_algebraMap)
    have hr : Set.range l ⊆ Set.range hV.fromSpec :=
      range_subset_of_isNilpotent ⟨2, hI⟩ l _ (by
        rw [hl, Scheme.Hom.comp_base, TopCat.coe_comp]
        exact Set.range_comp_subset_range _ _)
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift hV.fromSpec l hr)
    have hψ' : Spec.map ψ ≫ hV.fromSpec = l := by rw [hψ, IsOpenImmersion.lift_fac]
    refine ⟨⟨ψ.hom, fun x ↦ ?_⟩, ?_⟩
    · have : f.appLE U V e ≫ ψ = CommRingCat.ofHom (algebraMap Γ(Y, U) B) := by
        rw [← Spec.map_inj, Spec.map_comp, ← cancel_mono hU.fromSpec, Category.assoc,
          IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, ← Category.assoc, hψ', hl']
      exact congr($(this) x)
    · have : ψ ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = CommRingCat.ofHom φ.toRingHom := by
        rw [← Spec.map_inj, Spec.map_comp, ← cancel_mono hV.fromSpec, Category.assoc, hψ', hl]
      exact AlgHom.ext fun x ↦ congr($(this) x)

end AlgebraicGeometry
