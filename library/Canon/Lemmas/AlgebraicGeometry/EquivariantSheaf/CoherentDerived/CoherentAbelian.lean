import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Coherent
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The abelian category of coherent modules

Over Noetherian charts with flat restrictions the coherent modules on a diagram of graded rings
contain zero and are closed under kernels, cokernels and extensions, so that they form an abelian
category with exact inclusion.

## Main definitions

* `FurtherTheory.Coh`: the category of coherent modules.
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram ZeroObject

noncomputable section

namespace FurtherTheory

section General

variable {C : Type*} [Category* C] [Abelian C] (R : ObjectProperty C)

/-- A property of the zero object that is closed under binary sums and isomorphisms is closed under
finite products. -/
theorem isClosedUnderFiniteProducts_of_biprod [R.ContainsZero] [R.IsClosedUnderIsomorphisms]
    (h : ∀ L L', R L → R L' → R (L ⊞ L')) : R.IsClosedUnderFiniteProducts := by
  have : R.IsClosedUnderBinaryProducts := ⟨fun Z ⟨p⟩ => by
    have e := HasLimit.isoOfNatIso (diagramIsoPair p.diag)
    exact R.prop_of_iso ((biprod.isoProd _ _ ≪≫ e.symm) ≪≫
      (limit.isLimit p.diag).conePointUniqueUpToIso p.isLimit)
      (h _ _ (p.prop_diag_obj _) (p.prop_diag_obj _))⟩
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

end General

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The coherent modules. -/
abbrev isCoherent : ObjectProperty X.Modules := fun M => IsCoherent M

instance : (isCoherent X).IsClosedUnderIsomorphisms := ⟨fun e h => IsCoherent.of_iso e h⟩

instance : (isCoherent X).ContainsZero := ⟨0, isZero_zero _, IsCoherent.of_isZero (isZero_zero _)⟩

instance : (isCoherent X).IsClosedUnderExtensions := ⟨fun hS h₁ h₃ => IsCoherent.extension hS h₁ h₃⟩

instance : (isCoherent X).IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_biprod _ fun _ _ h h' => ObjectProperty.prop_biprod _ h h'

instance : (isCoherent X).IsClosedUnderCokernels := ⟨fun _ ⟨f, k, hk, hf⟩ => by
  have : Epi k.π := Cofork.IsColimit.epi hk
  exact IsCoherent.cokernel (S := ShortComplex.mk f k.π k.condition)
    (ShortComplex.exact_of_g_is_cokernel _ (IsColimit.ofIsoColimit hk (Cofork.ext (Iso.refl _))))
    hf.1 hf.2⟩

instance [IsNoetherianFlat X] : (isCoherent X).IsClosedUnderKernels := ⟨fun _ ⟨f, k, hk, hf⟩ => by
  have : Mono k.ι := Fork.IsLimit.mono hk
  exact IsCoherent.kernel (S := ShortComplex.mk k.ι f k.condition)
    (ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit hk (Fork.ext (Iso.refl _))))
    hf.1 hf.2⟩

/-- The category of coherent modules. -/
abbrev Coh : Type 1 := (isCoherent X).FullSubcategory

variable [IsNoetherianFlat X]

instance : PreservesFiniteLimits (isCoherent X).ι :=
  have := fun {M N} (f : M ⟶ N) => (isCoherent X).preservesKernels_ι f
  (isCoherent X).ι.preservesFiniteLimits_of_preservesKernels

instance : PreservesFiniteColimits (isCoherent X).ι :=
  have := fun {M N} (f : M ⟶ N) => (isCoherent X).preservesCokernels_ι f
  (isCoherent X).ι.preservesFiniteColimits_of_preservesCokernels

end FurtherTheory

end
