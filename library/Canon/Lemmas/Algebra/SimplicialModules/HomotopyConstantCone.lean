import Canon.Lemmas.Algebra.SimplicialModules.ConstantReplacement
import Canon.Lemmas.Algebra.SimplicialModules.HomotopyConstant
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Cones and replacements of homotopy-constant complexes

Of a map of complexes of presheaves and its mapping cone, the homology presheaves of each term
have bijective operators as soon as those of the other two do.  A complex whose homology
presheaves have bijective operators is quasi-isomorphic to the total complex of its cotensors.

## Main results

* `SimplicialDifferential.hasBijectiveOperators_homology_mappingCone`.
* `SimplicialDifferential.hasBijectiveOperators_homology_of_mappingCone`.
* `SimplicialDifferential.quasiIso_toCotensorTotal`.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedCategory CochainComplex

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

section Cone

attribute [local instance] HasDerivedCategory.standard

variable {K L : CochainComplex (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ℤ}
  (φ : K ⟶ L)

/-- The cone of a map between complexes with homotopy-constant homology has it too. -/
theorem hasBijectiveOperators_homology_mappingCone
    (hK : ∀ i, HasBijectiveOperators (K.homology i))
    (hL : ∀ i, HasBijectiveOperators (L.homology i)) (i : ℤ) :
    HasBijectiveOperators ((mappingCone φ).homology i) := by
  have hT := mappingCone_triangle_distinguished φ
  intro p p' θ
  exact hasBijectiveOperators_of_exact
    (homologyMap_exact₂_of_distTriang _ hT i)
    (homologyMap_exact₃_of_distTriang _ hT i (i + 1) rfl)
    (homologyMap_exact₁_of_distTriang _ hT i (i + 1) rfl)
    (hK i) (hL i) (hK (i + 1)) (hL (i + 1)) θ

/-- The source of a map has homotopy-constant homology if the target and the cone have. -/
theorem hasBijectiveOperators_homology_of_mappingCone
    (hL : ∀ i, HasBijectiveOperators (L.homology i))
    (hC : ∀ i, HasBijectiveOperators ((mappingCone φ).homology i)) (i : ℤ) :
    HasBijectiveOperators (K.homology i) := by
  have hT := mappingCone_triangle_distinguished φ
  intro p p' θ
  exact hasBijectiveOperators_of_exact
    (homologyMap_exact₃_of_distTriang _ hT (i - 1) i (by omega))
    (homologyMap_exact₁_of_distTriang _ hT (i - 1) i (by omega))
    (homologyMap_exact₂_of_distTriang _ hT i)
    (hL (i - 1)) (hC (i - 1)) (hL i) (hC i) θ

end Cone

variable {M : ModuleComplex A}

/-- The inclusion of level zero into the totalization commutes with the differentials. -/
theorem totalMap_of_level_zero (K : ModuleComplex A) (x : (sumModule K).obj (op ⦋0⦌)) :
    DirectSum.of (fun l : ℕ => (sumModule K).obj (op ⦋l⦌)) 0
        ((sumDifferential K).app (op ⦋0⦌) x) =
      totalMap _ (sumDifferential K)
        (DirectSum.of (fun l : ℕ => (sumModule K).obj (op ⦋l⦌)) 0 x) :=
  (totalMap_of_zero _ _ x).symm

/-- **A complex with homotopy-constant homology is quasi-isomorphic to the total complex of its
cotensors.** -/
theorem quasiIso_toCotensorTotal (h : ∀ n, HasBijectiveOperators (M.homology n)) :
    QuasiIso ((toCotensorTotal A).app M) := by
  classical
  refine quasiIso_of_forall_isHomologyEquiv _ fun p => ?_
  let C := (cotensorTotal A).obj M
  let f : M ⟶ C := (toCotensorTotal A).app M
  have hM := hasBijectiveOperators_homology_iff.1 h
  have hC : ∀ (p p' : SimplexCategoryᵒᵖ) (θ : p ⟶ p'),
      IsHomologyEquiv ((sumDifferential C).app p).hom.toAddMonoidHom
        ((sumDifferential C).app p').hom.toAddMonoidHom ((sumModule C).presheaf.map θ).hom :=
    fun _ _ θ => isHomologyEquiv_cotensorTotal_map M θ
  have hf : ∀ q x, (sumHom f).app q ((sumDifferential M).app q x) =
      (sumDifferential C).app q ((sumHom f).app q x) := fun q x =>
    congrArg (fun φ : sumModule M ⟶ sumModule C => φ.app q x) (sumDifferential_comp_sumHom f)
  have h₁ := IsHomologyEquiv.comp (totalMap_of_level_zero M) (totalHom_sumHom_totalMap f)
    (isHomologyEquiv_level_zero M hM) (totalQuasiIsos_toCotensorTotal M)
  have e₀ : (totalHom _ (sumHom f)).comp (DirectSum.of _ 0) =
      (DirectSum.of (fun l : ℕ => (sumModule C).obj (op ⦋l⦌)) 0).comp
        ((sumHom f).app (op ⦋0⦌)).hom.toAddMonoidHom :=
    AddMonoidHom.ext fun x =>
      (DirectSum.map_of (fun p => ((sumHom f).app (op ⦋p⦌)).hom.toAddMonoidHom) 0 x :)
  have h₀ : IsHomologyEquiv ((sumDifferential M).app (op ⦋0⦌)).hom.toAddMonoidHom
      ((sumDifferential C).app (op ⦋0⦌)).hom.toAddMonoidHom
      ((sumHom f).app (op ⦋0⦌)).hom.toAddMonoidHom :=
    IsHomologyEquiv.of_comp_right (hf _) (totalMap_of_level_zero C)
      (isHomologyEquiv_level_zero C hC) (e₀ ▸ h₁)
  let v : ⦋0⦌ ⟶ p.unop := SimplexCategory.const ⦋0⦌ p.unop 0
  have hn : ∀ (K : ModuleComplex A) x, ((sumModule K).presheaf.map v.op).hom
      ((sumDifferential K).app p x) =
        (sumDifferential K).app (op ⦋0⦌) (((sumModule K).presheaf.map v.op).hom x) :=
    fun K x => (PresheafOfModules.naturality_apply (sumDifferential K) v.op x).symm
  have h' := IsHomologyEquiv.comp (hn M) (hf _) (hM p _ v.op) h₀
  refine IsHomologyEquiv.of_comp_right (hf p) (hn C) (hC p _ v.op) ?_
  exact (congrArg (IsHomologyEquiv _ _) (AddMonoidHom.ext fun x =>
    PresheafOfModules.naturality_apply (sumHom f) v.op x)).mp h'

end SimplicialDifferential
