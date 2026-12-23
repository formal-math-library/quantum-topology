import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization

/-!
# Multiplication by a global function

A global function acts on every module by multiplication, naturally in the module.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.scale`: multiplication by a global function.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}}

/-- Multiplication by a global function. -/
def scale (M : Y.Modules) (c : Γ(Y, ⊤)) : M ⟶ M :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := M.val.obj U) (Y := M.val.obj U)
      (show Γ(M, U.unop) →ₗ[Γ(Y, U.unop)] Γ(M, U.unop) from
        LinearMap.lsmul _ _ ((Y.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom c))
     naturality := fun {U V} i => ModuleCat.hom_ext <| LinearMap.ext fun (m : Γ(M, U.unop)) => by
      show (Y.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op).hom c • M.res i.unop.le m =
        M.res i.unop.le ((Y.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom c • m)
      rw [res_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl }⟩

theorem scale_app (M : Y.Modules) (c : Γ(Y, ⊤)) {U : Y.Opens} (m : Γ(M, U)) :
    (scale M c).app U m = (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom c • m :=
  rfl

theorem scale_comp_scale (M : Y.Modules) (a b : Γ(Y, ⊤)) :
    scale M a ≫ scale M b = scale M (a * b) := by
  refine hom_ext _ _ fun U => ?_
  ext m
  show (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom b •
      (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a • m =
    (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom (a * b) • m
  rw [← mul_smul, ← map_mul, mul_comm]

theorem scale_one (M : Y.Modules) : scale M 1 = 𝟙 M := by
  refine hom_ext _ _ fun U => ?_
  ext m
  show (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom (1 : Γ(Y, ⊤)) • m = m
  rw [map_one, one_smul]

theorem scale_naturality {M N : Y.Modules} (φ : M ⟶ N) (c : Γ(Y, ⊤)) :
    scale M c ≫ φ = φ ≫ scale N c := by
  refine hom_ext _ _ fun U => ?_
  ext m
  exact Hom.app_smul φ _ m

end AlgebraicGeometry.Scheme.Modules
