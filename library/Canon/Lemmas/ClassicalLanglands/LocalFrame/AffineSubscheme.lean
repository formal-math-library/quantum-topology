/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties

/-!
# Closed subschemes of affine open subschemes

For an ideal `J` of the functions on an affine open `U` of a scheme `X` over `k`, the affine
scheme of `Γ(U) ⧸ J` maps to `X` by an immersion, affine if `X` is separated, whose image is
closed in `U`.

## Main results

* `DerivedGeometry.quotientScheme`, `DerivedGeometry.quotientImmersion`
* `DerivedGeometry.quotientSectionsEquiv`
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {U : X.left.Opens}
  (hU : IsAffineOpen U) (J : Ideal Γ(X.left, U))

/-- The affine scheme over `k` of the functions on `U` modulo an ideal. -/
def quotientScheme : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X.left, U) ⧸ J))))

theorem fromSpec_comp_hom :
    hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hU
    (le_top.trans_eq X.hom.preimage_top.symm), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

/-- The map of the closed subscheme of `U` to `X`. -/
def quotientImmersion : quotientScheme X J ⟶ X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ hU.fromSpec) (by
    refine (Category.assoc _ _ _).trans ?_
    rw [fromSpec_comp_hom]
    exact (Spec.map_comp _ _).symm)

instance isImmersion_quotientImmersion : IsImmersion (quotientImmersion X hU J).left :=
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk J))
    Ideal.Quotient.mk_surjective
  inferInstanceAs (IsImmersion
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ hU.fromSpec))

instance isAffineHom_quotientImmersion [IsSeparated X.hom] :
    IsAffineHom (quotientImmersion X hU J).left :=
  have : IsAffineHom ((quotientImmersion X hU J).left ≫ X.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsAffineHom (Spec.map _))
  IsAffineHom.of_comp _ X.hom

/-- The image of the closed subscheme of `U`. -/
theorem range_quotientImmersion :
    Set.range (quotientImmersion X hU J).left =
      X.left.zeroLocus (U := U) (J : Set Γ(X.left, U)) ∩ U := by
  rw [← hU.fromSpec_image_zeroLocus]
  change Set.range (hU.fromSpec ∘ PrimeSpectrum.comap (Ideal.Quotient.mk J)) = _
  refine (Set.range_comp _ _).trans (congrArg (hU.fromSpec '' ·) ?_)
  exact (range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).trans
    (by rw [Ideal.mk_ker])

/-- The image of the closed subscheme of `U` is closed in `U`. -/
theorem disjoint_boundary_quotientImmersion :
    Disjoint (U : Set X.left) (closure (Set.range (quotientImmersion X hU J).left) \
      Set.range (quotientImmersion X hU J).left) := by
  rw [Set.disjoint_left, range_quotientImmersion]
  rintro x hxU ⟨hx, hx'⟩
  exact hx' ⟨closure_minimal Set.inter_subset_left (X.left.zeroLocus_isClosed _) hx, hxU⟩

instance connectedSpace_quotientScheme [J.IsPrime] : ConnectedSpace (quotientScheme X J).left :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum (Γ(X.left, U) ⧸ J)))

/-- The closed subscheme of `U` is smooth if its functions are. -/
theorem smooth_quotientScheme (h : Algebra.Smooth k (Γ(X.left, U) ⧸ J)) :
    Smooth (quotientScheme X J).hom :=
  HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 h)

/-- The closed subscheme of `U` is affine. -/
theorem isAffineOpen_top_quotientScheme :
    IsAffineOpen (⊤ : (quotientScheme X J).left.Opens) :=
  isAffineOpen_top (Spec _)

/-- The functions on the closed subscheme of `U`. -/
def quotientSectionsEquiv :
    (Γ(X.left, U) ⧸ J) ≃ₐ[k] Γ((quotientScheme X J).left, ⊤) :=
  AlgEquiv.ofRingEquiv
    (f := (Scheme.ΓSpecIso (CommRingCat.of (Γ(X.left, U) ⧸ J))).symm.commRingCatIsoToRingEquiv)
    fun a => by
      change (CommRingCat.ofHom (algebraMap k (Γ(X.left, U) ⧸ J)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (Γ(X.left, U) ⧸ J))).inv).hom a = _
      rw [Scheme.ΓSpecIso_inv_naturality]
      change _ = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X.left, U) ⧸ J)))).appLE ⊤ ⊤
          le_top).hom a
      simp [Scheme.Hom.appLE]
      rfl

end DerivedGeometry
