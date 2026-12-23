import Canon.Lemmas.ClassicalLanglands.Picard.AffineClasses
import Canon.Lemmas.FurtherNotions.StackDifferentials

/-!
# Maps out of inverse images on affine schemes

Maps out of the inverse image of a quasi-coherent module along a map of affine schemes are the maps
of global sections over the map of rings.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullback_specMap_hom_ext`
* `AlgebraicGeometry.Scheme.Modules.exists_pullback_specMap_hom`
* `AlgebraicGeometry.Scheme.Modules.IsInvertible.isIso_of_surjective_top`
-/

universe u

open CategoryTheory

noncomputable section

/-- A right adjoint is fully faithful on maps out of an object whose counit is an isomorphism. -/
theorem CategoryTheory.Adjunction.bijective_map_of_isIso_counit {C D : Type*} [Category* C]
    [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (M P : D) [IsIso (adj.counit.app M)] :
    Function.Bijective (R.map : (M ⟶ P) → _) := by
  have h : (R.map : (M ⟶ P) → _) = fun f => adj.homEquiv _ _ (adj.counit.app M ≫ f) := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [h]
  exact (adj.homEquiv _ _).bijective.comp ⟨fun f g e => (cancel_epi _).1 e,
    fun f => ⟨inv (adj.counit.app M) ≫ f, IsIso.hom_inv_id_assoc _ _⟩⟩

namespace AlgebraicGeometry.Scheme.Modules

variable {R S : CommRingCat.{u}}

section

variable (φ : R ⟶ S) {M : (Spec R).Modules} [M.IsQuasicoherent] {N : (Spec S).Modules}

/-- Maps out of the inverse image of a quasi-coherent module on an affine scheme are determined by
the inverse images of global sections. -/
theorem pullback_specMap_hom_ext {θ θ' : (pullback (Spec.map φ)).obj M ⟶ N}
    (h : ∀ x, θ.app ⊤ (pullbackSec (Spec.map φ) M ⊤ x) =
      θ'.app ⊤ (pullbackSec (Spec.map φ) M ⊤ x)) : θ = θ' := by
  have : IsIso ((tilde.adjunction (R := R)).counit.app M) := isIso_fromTildeΓ_of_isQuasicoherent M
  refine ((pullbackPushforwardAdjunction (Spec.map φ)).homEquiv M N).injective
    (((tilde.adjunction (R := R)).bijective_map_of_isIso_counit M _).1 ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact ModuleCat.hom_ext (LinearMap.ext h)

/-- A map of global sections over the map of rings comes from a map out of the inverse image. -/
theorem exists_pullback_specMap_hom (z : Γ(M, ⊤) →+ Γ(N, ⊤))
    (h : ∀ (r : R) x, z ((ΓSpecIso R).inv r • x) = (ΓSpecIso S).inv (φ r) • z x) :
    ∃ θ : (pullback (Spec.map φ)).obj M ⟶ N,
      ∀ x, θ.app ⊤ (pullbackSec (Spec.map φ) M ⊤ x) = z x := by
  have : IsIso ((tilde.adjunction (R := R)).counit.app M) := isIso_fromTildeΓ_of_isQuasicoherent M
  obtain ⟨θ, hθ⟩ := (((tilde.adjunction (R := R)).bijective_map_of_isIso_counit M
    ((pushforward (Spec.map φ)).obj N)).comp
      ((pullbackPushforwardAdjunction (Spec.map φ)).homEquiv M N).bijective).2
    (FurtherNotions.StackDifferentials.toRestrictScalars φ (M := moduleSpecΓFunctor.obj M)
      (N := moduleSpecΓFunctor.obj N) z (fun r x => (congrArg z (smul_Spec_top M r x)).trans
        ((h r x).trans (smul_Spec_top N (φ r) (z x)).symm)) ≫ (pushforwardΓIso φ N).inv)
  rw [Function.comp_apply, Adjunction.homEquiv_unit] at hθ
  exact ⟨θ, fun x => congr($hθ x)⟩

end

/-- A map of line bundles on an affine scheme is an isomorphism if it is surjective on global
sections. -/
theorem IsInvertible.isIso_of_surjective_top {M N : (Spec R).Modules} (hM : M.IsInvertible)
    (hN : N.IsInvertible) (θ : M ⟶ N) (h : Function.Surjective (θ.app ⊤)) : IsIso θ := by
  have := hM.isQuasicoherent
  have := hN.isQuasicoherent
  have : Module.Invertible R (moduleSpecΓFunctor.obj M) := hM.invertible_sections_Spec
  have : Module.Invertible R (moduleSpecΓFunctor.obj N) := hN.invertible_sections_Spec
  exact FurtherNotions.StackDifferentials.isIso_of_bijective θ
    (Module.Invertible.bijective_of_surjective (f := (moduleSpecΓFunctor.map θ).hom) h)

end AlgebraicGeometry.Scheme.Modules

end
