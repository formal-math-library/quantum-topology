import Canon.AlgebraicGeometry.DeRham.Comparison
import Canon.Lemmas.ComplementaryLemmas.DeRham.Cech
import Canon.Lemmas.ComplementaryLemmas.DeRham.Unique
import Canon.Lemmas.MicrolocalSheaf.Sections

/-!
# The de Rham complex on affine opens

## Main definitions

* `ComplementaryLemmas.Hypercohomology.functionEquiv`: the sections in degree zero are the functions.
* `ComplementaryLemmas.Hypercohomology.formEquiv`: the sections in degree one are the one-forms.

## Main results

* `ComplementaryLemmas.Hypercohomology.formEquiv_diff`: the differential of a function.
* `ComplementaryLemmas.Hypercohomology.diff_eq_zero_iff`: the closed one-forms are those whose exterior
  derivative is zero.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry AbelianScheme
  KaehlerDifferential TopCat.SheafComplex

noncomputable section

namespace ComplementaryLemmas.Hypercohomology

open DeRham

attribute [local instance] sectionsAlgebra

variable {E : Type u} [Field E] {X : Over (Spec (.of E))} (K : Scheme.DeRhamComplex X.hom)

/-- The de Rham complex, as a complex of sheaves on the space `X`. -/
def spaceComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{u} E) X.left.toTopCat) ℤ := K.complex

theorem isZero_spaceComplex : IsZero ((spaceComplex K).X (-1)) := K.isZero_X_of_neg _ (by norm_num)

/-- The sections in degree zero of the de Rham complex on an affine open are the functions. -/
def functionEquiv (U : X.left.affineOpens) : sec (spaceComplex K) 0 U.1 ≃ₗ[E] Γ(X.left, U.1) :=
  { (K.sectionsEquiv U 0).trans (exteriorPower.zeroEquiv Γ(X.left, U.1) _).toAddEquiv with
    map_smul' := fun c x =>
      (congrArg (exteriorPower.zeroEquiv Γ(X.left, U.1) _) (K.sectionsEquiv_smul U 0 c x)).trans
        ((map_smul _ _ _).trans (algebraMap_smul Γ(X.left, U.1) c _)) }

/-- The sections in degree one of the de Rham complex on an affine open are the one-forms. -/
def formEquiv (U : X.left.affineOpens) : sec (spaceComplex K) 1 U.1 ≃ₗ[E] Ω[Γ(X.left, U.1)⁄E] :=
  { (K.sectionsEquiv U 1).trans (exteriorPower.oneEquiv Γ(X.left, U.1) _).toAddEquiv with
    map_smul' := fun c x =>
      (congrArg (exteriorPower.oneEquiv Γ(X.left, U.1) _) (K.sectionsEquiv_smul U 1 c x)).trans
        ((map_smul _ _ _).trans (algebraMap_smul Γ(X.left, U.1) c _)) }

variable {U V : X.left.affineOpens}

theorem functionEquiv_symm (a : Γ(X.left, U.1)) (b : Fin 0 → Γ(X.left, U.1)) :
    (functionEquiv K U).symm a = (K.sectionsEquiv U 0).symm
      (a • exteriorPower.ιMulti _ 0 fun i => D E _ (b i)) := by
  refine (functionEquiv K U).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.symm ((congrArg (exteriorPower.zeroEquiv Γ(X.left, U.1) _)
    ((K.sectionsEquiv U 0).apply_symm_apply _)).trans ?_)
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

theorem formEquiv_sectionsEquiv_symm (a : Γ(X.left, U.1)) (b : Fin 1 → Γ(X.left, U.1)) :
    formEquiv K U ((K.sectionsEquiv U 1).symm
      (a • exteriorPower.ιMulti _ 1 fun i => D E _ (b i))) = a • D E _ (b 0) := by
  refine (congrArg (exteriorPower.oneEquiv Γ(X.left, U.1) _)
    ((K.sectionsEquiv U 1).apply_symm_apply _)).trans ?_
  rw [map_smul, exteriorPower.oneEquiv_ιMulti]

/-- Restriction of functions. -/
theorem functionEquiv_res (h : V.1 ≤ U.1) (f : sec (spaceComplex K) 0 U.1) :
    functionEquiv K V (res (spaceComplex K) h f) = restrictSections X h (functionEquiv K U f) := by
  obtain ⟨a, rfl⟩ := (functionEquiv K U).symm.surjective f
  rw [LinearEquiv.apply_symm_apply, functionEquiv_symm K a Fin.elim0]
  refine (congrArg (exteriorPower.zeroEquiv Γ(X.left, V.1) _)
    (K.sectionsEquiv_restrict U V h 0 a Fin.elim0)).trans ?_
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  rfl

/-- Restriction of one-forms. -/
theorem formEquiv_res (h : V.1 ≤ U.1) (w : sec (spaceComplex K) 1 U.1) :
    formEquiv K V (res (spaceComplex K) h w) = restrictKaehler X h (formEquiv K U w) := by
  refine DFunLike.congr_fun (sections_hom_ext K (p := 1) (U := U)
    (f := (formEquiv K V).toAddEquiv.toAddMonoidHom.comp (res (spaceComplex K) h).toAddMonoidHom)
    (g := (restrictKaehler X h).toAddMonoidHom.comp (formEquiv K U).toAddEquiv.toAddMonoidHom)
    fun a b => ?_) w
  refine (congrArg (exteriorPower.oneEquiv Γ(X.left, V.1) _)
    (K.sectionsEquiv_restrict U V h 1 a b)).trans ?_
  refine Eq.trans ?_ (congrArg (restrictKaehler X h) (formEquiv_sectionsEquiv_symm K a b)).symm
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, restrictKaehler_smul, restrictKaehler_D]
  rfl

/-- The differential of a function. -/
theorem formEquiv_diff (f : sec (spaceComplex K) 0 U.1) :
    formEquiv K U (diff (spaceComplex K) 0 1 U.1 f) = D E _ (functionEquiv K U f) := by
  obtain ⟨a, rfl⟩ := (functionEquiv K U).symm.surjective f
  rw [LinearEquiv.apply_symm_apply, functionEquiv_symm K a Fin.elim0]
  refine (congrArg (exteriorPower.oneEquiv Γ(X.left, U.1) _)
    (K.sectionsEquiv_d U 0 a Fin.elim0)).trans ?_
  rw [exteriorPower.oneEquiv_ιMulti]
  rfl

/-- The differential of a one-form is its exterior derivative. -/
theorem coe_sectionsEquiv_diff (w : sec (spaceComplex K) 1 U.1) :
    (K.sectionsEquiv U 2 (diff (spaceComplex K) 1 2 U.1 w) : ExteriorAlgebra Γ(X.left, U.1) _) =
      exteriorDerivative E _ (formEquiv K U w) := by
  refine DFunLike.congr_fun (sections_hom_ext K (p := 1) (U := U)
    (f := (Submodule.subtype _).toAddMonoidHom.comp ((K.sectionsEquiv U 2).toAddMonoidHom.comp
      (diff (spaceComplex K) 1 2 U.1).toAddMonoidHom))
    (g := (exteriorDerivative E _).toAddMonoidHom.comp (formEquiv K U).toAddEquiv.toAddMonoidHom)
    fun a b => ?_) w
  refine (congrArg Subtype.val (K.sectionsEquiv_d U 1 a b)).trans ?_
  refine Eq.trans ?_ (congrArg (exteriorDerivative E _)
    (formEquiv_sectionsEquiv_symm K a b)).symm
  rw [exteriorDerivative_smul_D, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp

/-- A one-form is closed in the de Rham complex if and only if its exterior derivative is zero. -/
theorem diff_eq_zero_iff (w : sec (spaceComplex K) 1 U.1) :
    diff (spaceComplex K) 1 2 U.1 w = 0 ↔ exteriorDerivative E _ (formEquiv K U w) = 0 := by
  rw [← coe_sectionsEquiv_diff, Submodule.coe_eq_zero]
  exact (map_eq_zero_iff _ (K.sectionsEquiv U 2).injective).symm

end ComplementaryLemmas.Hypercohomology
