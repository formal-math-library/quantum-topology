/-
The rank of the zeroth cohomology of a module on a scheme over an affine scheme.
-/
import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections

/-!
# The zeroth cohomology is the module of global sections

The global sections of a module on a scheme over `Spec A` are a module over the functions on
`Spec A`, which are the elements of `A`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.finrank_sections`: the rank of the global sections is that of
  `H⁰(X, F)`.
-/

universe w w' u

open CategoryTheory Module

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] (F : X.Modules)

/-- The rank of the global sections over the functions on `Spec A` is that of `H⁰(X, F)`. -/
theorem finrank_sections :
    letI := Module.compHom Γ(F, ⊤) f.appTop.hom
    finrank Γ(Spec A, ⊤) Γ(F, ⊤) = finrank A (cohomologyModule f F 0) := by
  let := Module.compHom Γ(F, ⊤) f.appTop.hom
  rw [← (cohomologyZeroEquiv f F).finrank_eq]
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (Scheme.ΓSpecIso A).inv
    (sectionsFunctorEquiv f F) (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv)
    fun _ _ => rfl).symm

end AlgebraicGeometry.Scheme.Modules
