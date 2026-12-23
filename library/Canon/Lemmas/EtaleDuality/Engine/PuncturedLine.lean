import Canon.Lemmas.EtaleDuality.CommShift
import Canon.Lemmas.EtaleDuality.Engine.GeometricPoint
import Canon.Lemmas.EtaleDuality.Engine.PuncturedMono
import Canon.Lemmas.EtaleDuality.Engine.PuncturedUnits
import Canon.Lemmas.EtaleDuality.Engine.SelfExtensionSum

/-!
# The punctured line

Let `k` be an algebraically closed field in which `ℓ` is invertible, `κ` a finite field of
characteristic `ℓ`, and `t` the projection from the product of a scheme `X` over `k` with the
punctured line. The extension of the Kummer cover `T ↦ T ^ ℓ` describes `t_* t^* N` as the direct
sum of `N` and `N⟦-1⟧`, for the direct images `N` of nonzero sheaves on the geometric points of `X`.

## Main results

* `EtaleDuality.unitSumLocus_unitSheaf`: the punctured line over a separably closed field.
* `EtaleDuality.exists_unitSumLocus`: the punctured line over a scheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial TensorProduct DerivedCategory
open StatementNotions StatementNotions.EtaleCohomology ComplementaryLemmas.CohomologicalFunctor
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {k : Type u} [Field k]

/-- The punctured line is smooth. -/
instance : Smooth (specMap k k[T;T⁻¹]) := by
  have : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k k[T;T⁻¹] := .comp k (Polynomial k) _
  exact HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 this)

variable [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) {κ : Type u} [Field κ] [Finite κ]
  [Algebra (ZMod ℓ) κ]

section Point

variable (κ) (Ω : Type u) [Field Ω] [Algebra k Ω]

include hℓ in
/-- The higher direct images of the sheaf of the maps to the units on the punctured line vanish
from degree two on. -/
theorem isPushAcyclic_punctured :
    IsPushAcyclic (EtaleSheaf.pull κ (specMap Ω (Ω ⊗[k] k[T;T⁻¹]))) (affineFreeSheaves κ _) 1
      (unitSheaf κ (Spec (.of (Ω ⊗[k] k[T;T⁻¹])))) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  refine isPushAcyclic_unitSheaf κ (by simpa using hℓ.isUnit.map (algebraMap k Ω))
    (J.restrictScalars Ω) fun n B _ _ hB x hx hx' ↦ ?_
  have := hB.isLocalRing
  have := hB.hasEtaleSections
  exact isTorsionBoundary_punctured J hℓ B hx hx'

variable {Ω} [IsSepClosed Ω] [CharP κ ℓ] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ ℓ)
  {s : Spec (.of Ω) ⟶ Spec (.of k)} {y : Spec (.of (Ω ⊗[k] k[T;T⁻¹])) ⟶ Spec (.of k[T;T⁻¹])}
  (h : IsPullback (specMap Ω (Ω ⊗[k] k[T;T⁻¹])) y s (specMap k k[T;T⁻¹]))

include h in
/-- The extension of the Kummer cover describes the direct image from the punctured line over a
separably closed field. -/
theorem unitSumLocus_unitSheaf :
    unitSumLocus (((isCyclicCover_kummerCover hℓ hζ).cover y).extension κ).actionPlus
      (EtaleComplex.pullPushAdj κ (specMap Ω (Ω ⊗[k] k[T;T⁻¹])))
        ((Plus.singleFunctor _ 0).obj (unitSheaf κ (Spec (.of Ω)))) := by
  let t := specMap Ω (Ω ⊗[k] k[T;T⁻¹])
  have := isIso_unitRestriction_laurent h (κ := κ) hζ
  refine unitSumLocus_single (EtaleSheaf.pullPushAdj κ t) _ (unitRestriction κ t)
    (isIso_homEquiv_symm_unitRestriction κ hℓ s t) (push_map_extension_π_eq_zero h hζ hℓ)
      (fun n hn ↦ ?_) fun φ _ ↦ isIso_of_mono_punctured hℓ φ
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  exact (isPushAcyclic_punctured hℓ κ Ω).isZero_derivedFunctor (EtaleSheaf.pullPushAdj κ t)
    isSeparating_affineFreeSheaves (by omega)

end Point

open EtaleComplex

variable {X V : Scheme.{u}} [IsLocallyNoetherian X] {s : X ⟶ Spec (.of k)} {t : V ⟶ X}
  {y : V ⟶ Spec (.of k[T;T⁻¹])} (h : IsPullback t y s (specMap k k[T;T⁻¹]))

include h in
/-- The extension of the Kummer cover describes the direct image from the punctured line for direct
images from geometric points. -/
theorem unitSumLocus_push_unitSheaf [CharP κ ℓ] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ ℓ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    unitSumLocus (((isCyclicCover_kummerCover hℓ hζ).cover y).extension κ).actionPlus
      (pullPushAdj κ t) ((push κ x).obj
        ((Plus.singleFunctor _ 0).obj (unitSheaf κ (Spec (.of Ω))))) := by
  let _ : Algebra k Ω := (Spec.preimage (x ≫ s)).hom.toAlgebra
  have h' := (isPullback_specMap k Ω k[T;T⁻¹]).flip
  rw [show specMap k Ω = x ≫ s from Spec.map_preimage _] at h'
  let x' := h.lift (specMap Ω (Ω ⊗[k] k[T;T⁻¹]) ≫ x) _ ((Category.assoc _ _ _).trans h'.w)
  rw [← show x' ≫ y = _ from h.lift_snd _ _ _] at h'
  have sq : IsPullback (specMap Ω (Ω ⊗[k] k[T;T⁻¹])) x' x t :=
    .of_bot h' (h.lift_fst _ _ _).symm h
  have : Smooth t := MorphismProperty.of_isPullback h.flip inferInstance
  have := isIso_baseChange_point hℓ s sq ((Plus.singleFunctor _ 0).obj (unitSheaf κ _))
  rw [baseChange_eq] at this
  exact unitSumLocus_map _ _ _ _ (pushSquareIso sq.w).hom
    ((isCyclicCover_kummerCover hℓ hζ).map_actionPlus_app y x') (unitSumLocus_unitSheaf hℓ κ hζ h')

include hℓ h in
/-- **The punctured line.** There is an extension of the sheaves on the product of `X` with the
punctured line by themselves that describes `t_* t^* N` as the direct sum of `N` and `N⟦-1⟧`, for
the direct image `N` of one nonzero sheaf on each geometric point of `X`. -/
theorem exists_unitSumLocus : ∃ E : SelfExtension (EtaleSheaf κ V),
    ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
      ∃ M : EtaleSheaf κ (Spec (.of Ω)), ¬ IsZero M ∧ unitSumLocus E.actionPlus (pullPushAdj κ t)
        ((Plus.singleFunctor _ 0).obj ((EtaleSheaf.push κ x).obj M)) := by
  have : CharP κ ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) κ).injective ℓ
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
  have hζ' := hζ.isUnit_unit (Fact.out : ℓ.Prime).ne_zero
  refine ⟨((isCyclicCover_kummerCover hℓ hζ').cover y).extension κ, fun {Ω} _ _ x ↦
    ⟨unitSheaf κ _, not_isZero_unitSheaf κ hℓ (x ≫ s), ?_⟩⟩
  obtain ⟨e⟩ := nonempty_push_single_iso x (unitSheaf κ (Spec (.of Ω))) 0
  exact (unitSumLocus _ _).prop_of_iso e (unitSumLocus_push_unitSheaf hℓ h hζ' x)

end EtaleDuality
