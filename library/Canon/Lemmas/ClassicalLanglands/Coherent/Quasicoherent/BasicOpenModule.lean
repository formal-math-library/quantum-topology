import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization

/-!
# Restriction to a basic open as a map of modules

The sections of a module over a basic open `D(f)` of an open `U` are a module over the functions
on `U`, and restriction to `D(f)` is linear.  If `U` is affine and the module quasi-coherent,
restriction inverts `f`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.resBasicOpen`: restriction.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isLocalizedModule_resBasicOpen`
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (f : Γ(X, U))

/-- Sections on a basic open as a module over the functions on the open. -/
@[implicit_reducible]
def basicOpenModule : Module Γ(X, U) Γ(M, X.basicOpen f) :=
  Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom

attribute [local instance] basicOpenModule

/-- Restriction to a basic open, linear over the functions on the open. -/
def resBasicOpen : Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen f) where
  toFun := M.res (X.basicOpen_le f)
  map_add' _ _ := map_add _ _ _
  map_smul' r x := M.res_smul (X.basicOpen_le f) r x

/-- On an affine open, restriction of a quasi-coherent module to a basic open inverts the
function. -/
theorem isLocalizedModule_resBasicOpen [M.IsQuasicoherent] (hU : IsAffineOpen U) :
    IsLocalizedModule (Submonoid.powers f) (M.resBasicOpen f) := by
  have h := isLocalizingOn_of_isAffineOpen (M := M) hU
  let φ := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ (fun y => ?_) fun x hx =>
    h.exists_torsion f x hx
  · let : Algebra Γ(X, U) Γ(X, X.basicOpen f) := φ.toAlgebra
    have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f) :=
      .of_algebraMap_smul fun _ _ => rfl
    have := hU.isLocalization_basicOpen f
    exact (IsLocalization.Away.algebraMap_isUnit f).map
      (Algebra.lsmul Γ(X, U) Γ(X, U) Γ(M, X.basicOpen f) : Γ(X, X.basicOpen f) →ₐ[Γ(X, U)] _)
  · obtain ⟨n, x, hx⟩ := h.exists_lift f y
    exact ⟨n, x, (congrArg (· • y) (map_pow φ f n)).trans hx.symm⟩

end AlgebraicGeometry.Scheme.Modules

end
