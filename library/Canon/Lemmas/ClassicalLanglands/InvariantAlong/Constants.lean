import Canon.ClassicalLanglands.DModule.InvariantAlong
import Canon.Lemmas.ClassicalLanglands.DModule.HorizontalSection

/-!
# Invariance of functions where all functions are constants

Where every function on the target is a constant, pulling functions back exhibits `O` as the
inverse image of `O` along any map from a smooth scheme, so `O` is invariant along any map and
itself.

## Main results

* `ClassicalLanglands.isInvariantAlong_self_of_surjective_algebraMap`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- Maps over the ground field carry constants to constants. -/
theorem app_constant (f : Y ⟶ X) (U : X.left.Opens) (c : k) :
    (f.left.app U).hom (algebraMap k Γ(X.left, U) c) = algebraMap k _ c := by
  have h : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ U le_top) ≫ f.left.app U =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appLE ⊤ (f.left ⁻¹ᵁ U) le_top := by
    rw [Scheme.Hom.app_eq_appLE]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Scheme.Hom.appLE_comp_appLE f.left X.hom ⊤ U (f.left ⁻¹ᵁ U) le_top le_rfl).trans ?_))
    congr 1
    exact Over.w f
  exact congrArg (fun φ => φ.hom c) h

/-- A vector field kills the constants. -/
theorem vectorField_constant {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (V : {V : X.left.Opens // V ≤ U}) (c : k) :
    v.1 V (algebraMap k Γ(X.left, V.1) c) = 0 := by
  have h := hv V 1 1
  simp only [mul_one, one_mul] at h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.1 h, smul_zero]

variable [CharZero k] [Smooth Y.hom]

/-- Where all functions are constants, `O` is invariant along any map from a smooth scheme and
itself. -/
theorem isInvariantAlong_self_of_surjective_algebraMap (f : Y ⟶ X)
    (hX : ∀ U : X.left.Opens, Function.Surjective (algebraMap k Γ(X.left, U))) :
    IsInvariantAlong f f (structureModule X) := by
  let pull : DModuleMap f (structureModule X) (structureModule Y) :=
    { app := fun U => (f.left.app U).hom.toAddMonoidHom
      app_restrict := fun {U U'} h (a : Γ(X.left, U)) => by
        obtain ⟨c, rfl⟩ := hX U a
        change (f.left.app U').hom (restrictSections X h (algebraMap k _ c)) =
          restrictSections Y _ ((f.left.app U).hom (algebraMap k _ c))
        rw [AlgHom.commutes, app_constant, app_constant, AlgHom.commutes]
      app_smul := fun U a (m : Γ(X.left, U)) => by
        change (f.left.app U).hom (restrictSections X le_rfl a * m) =
          restrictSections Y le_rfl ((f.left.app U).hom a) * (f.left.app U).hom m
        rw [restrictSections_self, restrictSections_self, map_mul]
      app_derivative := fun U (m : Γ(X.left, U)) r a n _ => fun U' h v hv => by
        obtain ⟨c, rfl⟩ := hX U m
        change v.1 ⟨U', le_rfl⟩ (restrictSections Y h ((f.left.app U).hom (algebraMap k _ c))) = _
        rw [app_constant, AlgHom.commutes, vectorField_constant hv]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        obtain ⟨d, hd⟩ := hX U (a i)
        change functionSMul (structureModule Y)
          (v.1 ⟨U', le_rfl⟩ (restrictSections Y h ((f.left.app U).hom (a i)))) _ = 0
        rw [← hd, app_constant, AlgHom.commutes, vectorField_constant hv]
        change restrictSections Y le_rfl (0 : Γ(Y.left, U')) * _ = 0
        exact (congrArg (fun t : Γ(Y.left, U') => t * _) (map_zero _)).trans (zero_mul _) }
  suffices h : pull.IsUniversal from ⟨_, pull, pull, h, h⟩
  intro N φ
  have hn : IsHorizontalSection N (φ.app ⊤ (1 : Γ(X.left, ⊤))) := by
    have h1 : RepresentsDerivative (structureModule X) ⊤ (1 : Γ(X.left, ⊤))
        (Fin.elim0 : Fin 0 → Γ(X.left, ⊤)) Fin.elim0 := by
      intro W hW w hw
      rw [Fin.sum_univ_zero]
      show w.1 ⟨W, le_rfl⟩ (restrictSections X hW (1 : Γ(X.left, ⊤))) = (0 : Γ(X.left, W))
      rw [map_one, ← map_one (algebraMap k Γ(X.left, W))]
      exact vectorField_constant hw _ 1
    intro U θ
    exact ((φ.app_derivative ⊤ _ _ _ h1) U le_top θ.1 θ.2).trans (Fin.sum_univ_zero _)
  have hval : ∀ (U : X.left.Opens) (a : Γ(X.left, U)),
      φ.app U a = mulOn Y (f.left ⁻¹ᵁ U) ((f.left.app U).hom a) •
        restrictModule Y N (le_top : f.left ⁻¹ᵁ U ≤ ⊤) (φ.app ⊤ (1 : Γ(X.left, ⊤))) := by
    intro U a
    have h1 : functionSMul (structureModule X) a
        (restrictDSection (structureModule X) (le_top : U ≤ ⊤) (1 : Γ(X.left, ⊤))) = a := by
      show restrictSections X le_rfl a * restrictSections X le_top (1 : Γ(X.left, ⊤)) = a
      rw [map_one, mul_one, restrictSections_self]
    refine (congrArg (φ.app U) h1).symm.trans ((φ.app_smul U a _).trans ?_)
    exact congrArg (functionSMul N _) (φ.app_restrict le_top (1 : Γ(X.left, ⊤)))
  refine ⟨horizontalHom hn, fun U a => (hval U a).symm, fun g hg => ?_⟩
  have h1 : (g.val.app (op ⊤)).hom (1 : Γ(Y.left, ⊤)) = φ.app ⊤ (1 : Γ(X.left, ⊤)) := by
    have h := hg ⊤ (1 : Γ(X.left, ⊤))
    rw [show pull.app ⊤ (1 : Γ(X.left, ⊤)) = (1 : Γ(Y.left, f.left ⁻¹ᵁ ⊤)) from
      map_one (f.left.app ⊤).hom] at h
    exact h
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun (b : Γ(Y.left, U.unop)) => ?_)
  have hb : b = mulOn Y U.unop b • restrictModule Y (structureModule Y) (le_top : U.unop ≤ ⊤)
      (1 : Γ(Y.left, ⊤)) := by
    show b = restrictSections Y le_rfl b * restrictSections Y le_top (1 : Γ(Y.left, ⊤))
    rw [map_one, mul_one, restrictSections_self]
  refine (congrArg (g.val.app U).hom hb).trans (((g.val.app U).hom.map_smul _ _).trans ?_)
  refine congrArg (fun t : sectionsModule Y N U.unop => mulOn Y U.unop b • t) ?_
  refine (PresheafOfModules.naturality_apply g.val (homOfLE (le_top : U.unop ≤ ⊤)).op
    (1 : Γ(Y.left, ⊤))).trans ?_
  exact congrArg (restrictModule Y N le_top) h1

end ClassicalLanglands
