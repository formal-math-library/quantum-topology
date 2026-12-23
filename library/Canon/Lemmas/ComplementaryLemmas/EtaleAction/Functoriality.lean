import Canon.NumberTheory.GaloisRepresentation.Purity.EtaleAction
import Mathlib.RepresentationTheory.Intertwining

/-!
# Isomorphic schemes have isomorphic representations on their cohomology

## Main definitions

* `ComplementaryLemmas.EtaleAction.baseChangeMap`: the morphism `X_{K̄} → Y_{K̄}` of a morphism `X → Y`.
* `ComplementaryLemmas.EtaleAction.galoisRepCongr`: the isomorphism `Hᵐ(Y_{K̄}, ℚ_ℓ) → Hᵐ(X_{K̄}, ℚ_ℓ)` of
  representations for an isomorphism `X → Y` over `K`.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

variable {X Y : Scheme.{u}} {K : Type u} [Field K] {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of K)}

/-- The morphism `X_{K̄} → Y_{K̄}` of a morphism `X → Y` over `K`. -/
def baseChangeMap (φ : X ⟶ Y) (h : φ ≫ g = f) : geometricBaseChange f ⟶ geometricBaseChange g :=
  pullback.map _ _ _ _ φ (𝟙 _) (𝟙 _) (by rw [h, Category.comp_id]) (by simp)

theorem baseChangeMap_toBase (φ : X ⟶ Y) (h : φ ≫ g = f) :
    baseChangeMap φ h ≫ toBase g = toBase f ≫ φ :=
  pullback.lift_fst _ _ _

theorem baseChangeMap_toSpec (φ : X ⟶ Y) (h : φ ≫ g = f) :
    baseChangeMap φ h ≫ toSpec g = toSpec f :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem baseChangeMap_comm (φ : X ⟶ Y) (h : φ ≫ g = f)
    (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) :
    geometricBaseChangeMap f σ ≫ baseChangeMap φ h =
      baseChangeMap φ h ≫ geometricBaseChangeMap g σ := by
  refine pullback.hom_ext (?_ : _ ≫ toBase _ = _ ≫ toBase _) (?_ : _ ≫ toSpec _ = _ ≫ toSpec _)
  · rw [Category.assoc, Category.assoc, baseChangeMap_toBase, geometricBaseChangeMap_toBase,
      ← Category.assoc, geometricBaseChangeMap_toBase, baseChangeMap_toBase]
  · rw [Category.assoc, Category.assoc, baseChangeMap_toSpec, geometricBaseChangeMap_toSpec,
      geometricBaseChangeMap_toSpec, ← Category.assoc, baseChangeMap_toSpec]

instance (φ : X ⟶ Y) [IsIso φ] (h : φ ≫ g = f) : IsIso (baseChangeMap φ h) :=
  pullback.map_isIso _ _ _ _ φ (𝟙 _) (𝟙 _) (by rw [h, Category.comp_id]) (by simp)

variable (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ)

/-- The pullback along an isomorphism is an isomorphism. -/
def ellAdicEquiv (φ : X ⟶ Y) [IsIso φ] :
    Y.etaleCohomologyEllAdicRat ℓ m ≃ₗ[ℚ_[ℓ]] X.etaleCohomologyEllAdicRat ℓ m :=
  .ofLinearMap (ellAdicMap φ ℓ m) (ellAdicMap (inv φ) ℓ m)
    (by
      rw [← ellAdicMap_comp]
      simp only [IsIso.hom_inv_id, ellAdicMap_id])
    (by
      rw [← ellAdicMap_comp]
      simp only [IsIso.inv_hom_id, ellAdicMap_id])

/-- Isomorphic schemes over `K` have isomorphic representations on their cohomology. -/
def galoisRepCongr (φ : X ⟶ Y) [IsIso φ] (h : φ ≫ g = f) :
    (galoisRep g ℓ m).Equiv (galoisRep f ℓ m) :=
  .mk (ellAdicEquiv ℓ m (baseChangeMap φ h)) fun σ ↦ by
    change ellAdicMap (baseChangeMap φ h) ℓ m ∘ₗ ellAdicMap (geometricBaseChangeMap g σ) ℓ m =
      ellAdicMap (geometricBaseChangeMap f σ) ℓ m ∘ₗ ellAdicMap (baseChangeMap φ h) ℓ m
    rw [← ellAdicMap_comp, ← ellAdicMap_comp]
    simp only [baseChangeMap_comm]

end ComplementaryLemmas.EtaleAction
