import Canon.AlgebraicGeometry.Stack.ClassifyingStack
import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Representations of an affine group are comodules

The category `AffineGroupScheme.Rep k A` of representations of an affine group and the category
`FDComod k A` of finite-dimensional comodules are two forms of the same linear tensor category. The
functor to finite-dimensional vector spaces that forgets the action is linear, faithful and exact,
and it respects tensor products and the exchange of their factors.

## Main results

* `ComplementaryLemmas.RepComodule.toComod`: the functor from representations to comodules.
* `ComplementaryLemmas.RepComodule.isEquivalence_toComod`: it is an equivalence.
* `ComplementaryLemmas.RepComodule.braided_toComod`: it respects tensor products and their exchange.
* `ComplementaryLemmas.RepComodule.forgetRep`: the functor to finite-dimensional vector spaces.
-/

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry
open scoped TensorProduct

universe u v

noncomputable section

namespace ComplementaryLemmas.RepComodule

section Equivalence

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A representation as a comodule. -/
def toComod : AffineGroupScheme.Rep k A ⥤ FDComod k A where
  obj V :=
    { carrier := V.carrier
      coact := V.comodule.coact
      coassoc := V.comodule.coassoc
      counit := LinearMap.ext fun v => (TensorProduct.rid k V.carrier).injective
        ((LinearMap.congr_fun V.comodule.coact_counit v).trans
          ((TensorProduct.rid_tmul _ _).trans (one_smul k v)).symm) }
  map f := FDComod.ofHom f.hom f.comm

instance additive_toComod : (toComod (k := k) (A := A)).Additive where

instance linear_toComod : (toComod (k := k) (A := A)).Linear k where

instance faithful_toComod : (toComod (k := k) (A := A)).Faithful where
  map_injective h := AffineGroupScheme.Rep.Hom.ext (congrArg FDComod.Hom.toLinearMap h)

instance full_toComod : (toComod (k := k) (A := A)).Full where
  map_surjective f := ⟨⟨FDComod.Hom.toLinearMap f, f.2⟩, rfl⟩

instance essSurj_toComod : (toComod (k := k) (A := A)).EssSurj where
  mem_essImage M := ⟨⟨M, M.coact, M.coassoc, LinearMap.ext fun v =>
    (congrArg (TensorProduct.rid k M) (M.counit_apply v)).trans
      ((TensorProduct.rid_tmul _ _).trans (one_smul k v))⟩, ⟨Iso.refl _⟩⟩

/-- Representations are the same as comodules. -/
instance isEquivalence_toComod : (toComod (k := k) (A := A)).IsEquivalence where

/-- The equivalence respects tensor products. -/
instance monoidal_toComod : (toComod (k := k) (A := A)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left _ _ := rfl
      μIso_hom_natural_right _ _ := rfl
      associativity := fun _ _ _ =>
        FDComod.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- The equivalence respects the exchange of factors. -/
instance braided_toComod : (toComod (k := k) (A := A)).Braided where
  braided _ _ := FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Equivalence

section Forget

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- The vector space of a comodule, as a finite-dimensional space. -/
def forgetComod : FDComod k A ⥤ FGModuleCat.{u} k where
  obj M := FGModuleCat.of k M
  map f := FGModuleCat.ofHom (FDComod.Hom.toLinearMap f)

instance additive_forgetComod : (forgetComod (k := k) (A := A)).Additive where

instance linear_forgetComod : (forgetComod (k := k) (A := A)).Linear k where

instance faithful_forgetComod : (forgetComod (k := k) (A := A)).Faithful where
  map_injective h := FDComod.hom_ext (congrArg (fun f => f.hom.hom) h)

/-- The functor from comodules to vector spaces is exact. -/
theorem exact_forgetModule :
    PreservesFiniteLimits (FDComod.forgetModule (k := k) (A := A)) ∧
      PreservesFiniteColimits (FDComod.forgetModule (k := k) (A := A)) := by
  refine (FDComod.forgetModule.exact_tfae.out 0 3).1 fun S hS => ?_
  have := hS.mono_f
  have := hS.epi_g
  have h : LinearMap.range (FDComod.Hom.toLinearMap S.f) =
      LinearMap.ker (FDComod.Hom.toLinearMap S.g) := by
    refine le_antisymm (FDComod.range_le_ker_of_comp S.f S.g S.zero) ?_
    rw [← FDComod.range_kernel_ι, ← FDComod.ker_cokernel_π S.f]
    exact FDComod.range_le_ker_of_comp _ _ (S.exact_iff_kernel_ι_comp_cokernel_π_zero.1 hS.exact)
  exact .mk' ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 h)
    ((ModuleCat.mono_iff_injective _).2 (FDComod.injective_of_mono S.f))
    ((ModuleCat.epi_iff_surjective _).2 (FDComod.surjective_of_epi S.g))

/-- The functor from comodules to finite-dimensional vector spaces is left exact. -/
instance preservesFiniteLimits_forgetComod :
    PreservesFiniteLimits (forgetComod (k := k) (A := A)) :=
  have : PreservesFiniteLimits
      (forgetComod (k := k) (A := A) ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) :=
    exact_forgetModule.1
  preservesFiniteLimits_of_reflects_of_preserves _ (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

/-- The functor from comodules to finite-dimensional vector spaces is right exact. -/
instance preservesFiniteColimits_forgetComod :
    PreservesFiniteColimits (forgetComod (k := k) (A := A)) :=
  have : PreservesFiniteColimits
      (forgetComod (k := k) (A := A) ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) :=
    exact_forgetModule.2
  preservesFiniteColimits_of_reflects_of_preserves _
    (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

end Forget

section Tensor

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Bialgebra k A]

/-- The functor to finite-dimensional vector spaces respects tensor products. -/
instance monoidal_forgetComod : (forgetComod (k := k) (A := A)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left _ _ := rfl
      μIso_hom_natural_right _ _ := rfl
      associativity := fun _ _ _ =>
        FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- The functor to finite-dimensional vector spaces respects the exchange of factors. -/
instance braided_forgetComod : (forgetComod (k := k) (A := A)).Braided where
  braided _ _ := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Tensor

section Representations

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- The vector space of a representation of an affine group. -/
abbrev forgetRep : AffineGroupScheme.Rep k A ⥤ FGModuleCat.{u} k := toComod ⋙ forgetComod

end Representations

end ComplementaryLemmas.RepComodule
