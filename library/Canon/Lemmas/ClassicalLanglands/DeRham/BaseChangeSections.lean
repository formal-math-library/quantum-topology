import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Functions under extension of the ground field

Let `Y` be the base change of a scheme `X` over `k` along a map `k ⟶ K`. Over an affine open `U`
of `X` lies an affine open of `Y` whose functions are `K ⊗_k Γ(X, U)`, compatibly with restriction.

## Main results

* `ClassicalLanglands.isPushout_sections`: the functions over an affine open.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {X : Over (Spec (CommRingCat.of k))} {Y : Over (Spec (CommRingCat.of K))} (π : Y.left ⟶ X.left)

attribute [local instance] sectionsAlgebra

/-- The functions on the preimage of an open, over the functions on the open. -/
abbrev preimageAlgebra (U : X.left.Opens) : Algebra Γ(X.left, U) Γ(Y.left, π ⁻¹ᵁ U) :=
  (π.app U).hom.toAlgebra

variable (k Y) in
/-- The functions of the base change over the smaller ground ring. -/
abbrev groundAlgebra (V : Y.left.Opens) : Algebra k Γ(Y.left, V) :=
  ((algebraMap K Γ(Y.left, V)).comp (algebraMap k K)).toAlgebra

omit [Algebra k K] in
/-- Pulling back functions commutes with restriction. -/
theorem app_restrictSections {U U' : X.left.Opens} (h : U' ≤ U) (a : Γ(X.left, U)) :
    π.app U' (restrictSections X h a) =
      restrictSections Y (show π ⁻¹ᵁ U' ≤ π ⁻¹ᵁ U from fun _ hy => h hy) (π.app U a) :=
  ConcreteCategory.congr_hom (π.naturality (homOfLE h).op) a

variable (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include hπ in
/-- The constants of `k` pull back to constants. -/
theorem app_algebraMap (U : X.left.Opens) (c : k) :
    π.app U (algebraMap k Γ(X.left, U) c) =
      algebraMap K Γ(Y.left, π ⁻¹ᵁ U) (algebraMap k K c) := by
  let φ := CommRingCat.ofHom (algebraMap k K)
  have h : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        X.hom.appLE ⊤ U (le_top.trans_eq X.hom.preimage_top.symm) ≫ π.appLE U (π ⁻¹ᵁ U) le_rfl =
      φ ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        Y.hom.appLE ⊤ (π ⁻¹ᵁ U) (le_top.trans_eq Y.hom.preimage_top.symm) := by
    rw [← Category.assoc φ, Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine (Scheme.Hom.appLE_comp_appLE π X.hom ⊤ U (π ⁻¹ᵁ U) _ _).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _)
      (Scheme.Hom.app_eq_appLE (Spec.map φ) (U := ⊤))).symm
    refine Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE Y.hom (Spec.map φ) ⊤ ⊤ (π ⁻¹ᵁ U) _ _).symm
    simp only [hπ.w]
    rfl
  rw [Scheme.Hom.app_eq_appLE]
  exact ConcreteCategory.congr_hom h c

include hπ in
/-- The functions on a preimage form a tower over the smaller ground ring. -/
theorem isScalarTower_preimage (U : X.left.Opens) :
    letI := preimageAlgebra π U
    letI := groundAlgebra k Y (π ⁻¹ᵁ U)
    IsScalarTower k Γ(X.left, U) Γ(Y.left, π ⁻¹ᵁ U) :=
  letI := preimageAlgebra π U
  letI := groundAlgebra k Y (π ⁻¹ᵁ U)
  IsScalarTower.of_algebraMap_eq fun c => (app_algebraMap π hπ U c).symm

/-- The functions of the base change form a tower over the two ground rings. -/
theorem isScalarTower_ground (V : Y.left.Opens) :
    letI := groundAlgebra k Y V
    IsScalarTower k K Γ(Y.left, V) :=
  letI := groundAlgebra k Y V
  IsScalarTower.of_algebraMap_eq fun _ => rfl

include hπ in
/-- The base change is affine over the scheme. -/
theorem isAffineHom_baseChange : IsAffineHom π :=
  MorphismProperty.of_isPullback hπ.flip inferInstance

include hπ in
/-- The preimage of an affine open is affine. -/
theorem isAffineOpen_preimage {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (π ⁻¹ᵁ U) :=
  have := isAffineHom_baseChange π hπ
  hU.preimage π

include hπ in
/-- **The functions on the preimage of an affine open are obtained by extension of scalars.** -/
theorem isPushout_sections {U : X.left.Opens} (hU : IsAffineOpen U) :
    letI := preimageAlgebra π U
    letI := groundAlgebra k Y (π ⁻¹ᵁ U)
    haveI := isScalarTower_ground (k := k) (Y := Y) (π ⁻¹ᵁ U)
    haveI := isScalarTower_preimage π hπ U
    Algebra.IsPushout k K Γ(X.left, U) Γ(Y.left, π ⁻¹ᵁ U) := by
  let := preimageAlgebra π U
  let := groundAlgebra k Y (π ⁻¹ᵁ U)
  have := isScalarTower_ground (k := k) (Y := Y) (π ⁻¹ᵁ U)
  have := isScalarTower_preimage π hπ U
  refine Algebra.IsPushout.symm
    (CommRingCat.isPushout_iff_isPushout (R := k) (S := K) (R' := Γ(X.left, U))
      (S' := Γ(Y.left, π ⁻¹ᵁ U)) |>.1 ?_)
  have h := (isIso_pushoutSection_iff hπ (US := ⊤) (UT := ⊤) (UX := U) le_top le_top
    (UY := π ⁻¹ᵁ U) (by simp)).1 (isIso_pushoutSection_of_isAffineOpen hπ le_top le_top _
      (isAffineOpen_top _) (isAffineOpen_top _) hU)
  refine h.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    refine (Iso.hom_inv_id_assoc (Scheme.ΓSpecIso (CommRingCat.of k)) _).symm.trans ?_
    rfl
  · rw [← Scheme.Hom.appLE_map (Spec.map (CommRingCat.ofHom (algebraMap k K))) le_top
      (homOfLE le_rfl).op]
    simp
    exact Scheme.ΓSpecIso_naturality _
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact Scheme.Hom.appLE_eq_app π
  · simp only [Iso.refl_hom, Category.comp_id]
    refine (Iso.hom_inv_id_assoc (Scheme.ΓSpecIso (CommRingCat.of K)) _).symm.trans ?_
    rfl

end ClassicalLanglands

end
