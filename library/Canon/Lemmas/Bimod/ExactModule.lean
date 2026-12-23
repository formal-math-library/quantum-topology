import Canon.Lemmas.Bicategory.EilenbergWatts
import Canon.Lemmas.Bimod.RegularModule
import Canon.Lemmas.Bimod.MonoidalLinear
import Canon.Lemmas.Bimod.Biproducts
import Canon.Lemmas.Bimod.Idempotents
import Canon.Lemmas.Bimod.UnitEnd
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.Bimod.Regular
import Canon.Lemmas.Bimod.Trivial
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# Bimodules over a separable algebra as a dual category

For a separable algebra `A` of a fusion category `C` over a field `k`, the category of
`A`-bimodules of `C` is tensor equivalent to the dual category, with the reversed tensor
product, of `C` with respect to the category of right `A`-modules, and the latter is an exact
module category over `C` which is semisimple and finite.

Right `A`-modules are taken as the bimodules over the trivial algebra and `A`; the bimodules
over the trivial algebra, which form a category tensor equivalent to `C`, act on them by the
tensor product over the trivial algebra, and the action of `C` is the restriction of this one
along the equivalence.

## Main results

* `TensorCat.Bimod.isSemisimple_of_isSeparableAlgebra`,
  `TensorCat.Bimod.isFiniteAbelian_of_isSeparableAlgebra`: the bimodules over two separable
  algebras of a multifusion category form a semisimple finite abelian category.
* `TensorCat.BimodCatB.isTensorEquivalent_mop_moduleEnd_rightModule`: the bimodules over a
  separable algebra `A` are the module endofunctors of the right `A`-modules, with the
  reversed tensor product.
* `TensorCat.BimodCatB.exists_isExactModuleCategory`: the same over `C` itself, with the
  exactness, semisimplicity and finiteness of the module category.
-/

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v u v₁ u₁ v₂ u₂

/-! ## Bimodules over separable algebras of a multifusion category -/

section BimodSemisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A B : Mon C}

/-- Bimodules over two separable algebras of a multifusion category form a finite abelian
category. -/
theorem Bimod.isFiniteAbelian_of_isSeparableAlgebra (hA : IsSeparableAlgebra A.X)
    (hB : IsSeparableAlgebra B.X) : IsFiniteAbelian k (Bimod A B) := by
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have : HasFiniteBiproducts (Bimod A B) := Bimod.hasFiniteBiproducts
  have : IsIdempotentComplete (Bimod A B) := Bimod.isIdempotentComplete
  have hfin : ∀ M N : Bimod A B, Module.Finite k (M ⟶ N) := fun M N =>
    haveI : Module.Finite k (M.X ⟶ N.X) := IsLocallyFinite.finite_hom _ _
    Bimod.finite_hom k M N
  obtain ⟨n, G, hG⟩ := Bimod.exists_generators k A B
  exact SemisimpleAbelian.isFiniteAbelian_of_regular k
    (fun f => Bimod.exists_comp_comp_eq hA hB
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f) hfin G hG

include k in
/-- Bimodules over two separable algebras of a multifusion category form a semisimple
category. -/
theorem Bimod.isSemisimple_of_isSeparableAlgebra (hA : IsSeparableAlgebra A.X)
    (hB : IsSeparableAlgebra B.X) : IsSemisimple (Bimod A B) := by
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have : IsIdempotentComplete (Bimod A B) := Bimod.isIdempotentComplete
  have hfin : ∀ M : Bimod A B, Module.Finite k (M ⟶ M) := fun M =>
    haveI : Module.Finite k (M.X ⟶ M.X) := IsLocallyFinite.finite_hom _ _
    Bimod.finite_hom k M M
  exact SemisimpleAbelian.isSemisimple_of_regular k
    (fun f => Bimod.exists_comp_comp_eq hA hB
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f) hfin

end BimodSemisimple

section BimodAction

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

/-- The morphism categories of the bicategory of algebras and bimodules are preadditive. -/
@[instance_reducible]
def monHomPreadditive (R S : Mon C) : Preadditive (R ⟶ S) :=
  inferInstanceAs (Preadditive (Bimod R S))

attribute [local instance] monHomPreadditive

/-- The morphism categories of the bicategory of algebras and bimodules are linear. -/
@[instance_reducible]
def monHomLinear (R S : Mon C) : Linear k (R ⟶ S) := inferInstanceAs (Linear k (Bimod R S))

attribute [local instance] monHomLinear homLeftAction

open Bicategory in
/-- Tensoring bimodules on the right with a bimodule is additive. -/
theorem monHom_postcomp_additive (R : Mon C) {S T : Mon C} (P : S ⟶ T) :
    (postcomp R P).Additive :=
  ⟨fun {_ _ f g} => Bimod.add_whiskerRight f g P⟩

open Bicategory in
/-- Tensoring bimodules on the right with a bimodule is linear. -/
theorem monHom_postcomp_linear (R : Mon C) {S T : Mon C} (P : S ⟶ T) :
    (postcomp R P).Linear k :=
  ⟨fun {_ _} f r => Bimod.smul_whiskerRight k r f P⟩

open Bicategory in
/-- Tensoring bimodules on the left with a bimodule is additive. -/
theorem monHom_precomp_additive {R S : Mon C} (T : Mon C) (M : R ⟶ S) :
    (precomp T M).Additive :=
  ⟨fun {_ _ f g} => Bimod.whiskerLeft_add M f g⟩

open Bicategory in
/-- Tensoring bimodules on the left with a bimodule is linear. -/
theorem monHom_precomp_linear {R S : Mon C} (T : Mon C) (M : R ⟶ S) :
    (precomp T M).Linear k :=
  ⟨fun {_ _} f r => Bimod.whiskerLeft_smul k M r f⟩

/-- The action of the bimodules over an algebra `R` on the bimodules over `R` and `S`, by the
tensor product over `R`, is bilinear. -/
theorem monHom_actionLinear (R S : Mon C) : ActionLinear k (R ⟶ R) (R ⟶ S) where
  add_actionHomLeft f g m := Bimod.add_whiskerRight f g m
  actionHomRight_add c _ _ f g := Bimod.whiskerLeft_add c f g
  smul_actionHomLeft r _ _ f m := Bimod.smul_whiskerRight k r f m
  actionHomRight_smul r c _ _ f := Bimod.whiskerLeft_smul k c r f

/-- Bimodules over the trivial algebra act on the right modules of an algebra `A`, the
bimodules over the trivial algebra and `A`, by the tensor product over the trivial algebra. -/
@[instance_reducible]
noncomputable def Bimod.rightModuleAction (A : Mon C) :
    MonoidalLeftAction (BimodCatB (Mon.trivial C)) (Bimod (Mon.trivial C) A) :=
  homLeftAction (B := Mon C) (Mon.trivial C) A

attribute [local instance] Bimod.rightModuleAction

/-- The action of bimodules over the trivial algebra on right modules is bilinear. -/
theorem Bimod.rightModuleAction_actionLinear (A : Mon C) :
    ActionLinear k (BimodCatB (Mon.trivial C)) (Bimod (Mon.trivial C) A) :=
  monHom_actionLinear k _ _

attribute [local instance] Bimod.rightModuleAction_actionLinear

/-- The bimodules over a separable algebra `A` of a fusion category are the dual category,
with the reversed tensor product, of the category of right `A`-modules, on which the bimodules
over the trivial algebra act. -/
theorem BimodCatB.isTensorEquivalent_mop_moduleEnd_rightModule [IsFusion k C] (A : Mon C)
    (hsep : IsSeparableAlgebra A.X) :
    IsTensorEquivalent k (BimodCatB A)
      (ModuleEnd k (BimodCatB (Mon.trivial C)) (Bimod (Mon.trivial C) A))ᴹᵒᵖ := by
  have hss : IsSemisimple (Bimod (Mon.trivial C) A) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k isSeparableAlgebra_trivial hsep
  have hfa : IsFiniteAbelian k (Bimod (Mon.trivial C) A) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k isSeparableAlgebra_trivial hsep
  obtain ⟨σ, hσ, hl, hr⟩ := hsep
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have h1 : ∀ P : A ⟶ A, (Bicategory.postcomp (Mon.trivial C) P).Additive :=
    fun P => monHom_postcomp_additive _ P
  have h2 : ∀ P : A ⟶ A, (Bicategory.postcomp (Mon.trivial C) P).Linear k :=
    fun P => monHom_postcomp_linear k _ P
  have h3 : ∀ P : A ⟶ A, PreservesFiniteColimits (Bicategory.postcomp (Mon.trivial C) P) :=
    fun P => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite
      (C := Bimod (Mon.trivial C) A) (D := Bimod (Mon.trivial C) A) k _
  have h4 : ∀ M : Mon.trivial C ⟶ A, (Bicategory.precomp A M).Additive :=
    fun M => monHom_precomp_additive _ M
  have h5 : ∀ M : Mon.trivial C ⟶ A, (Bicategory.precomp A M).Linear k :=
    fun M => monHom_precomp_linear k _ M
  have h6 : IsIdempotentComplete (A ⟶ A) := Bimod.isIdempotentComplete
  have h7 : ActionLinear k (Mon.trivial C ⟶ Mon.trivial C) (Mon.trivial C ⟶ A) :=
    monHom_actionLinear k _ _
  exact isTensorEquivalent_mop_moduleEnd_hom k (Mon.trivial C) A
    (f := Bimod.rightRegular A) (g := Bimod.leftRegular A)
    (Bimod.regularSection_regularProj σ hl hr hσ)

/-- The right modules of a separable algebra of a fusion category form an exact module
category over the bimodules over the trivial algebra. -/
theorem Bimod.rightModule_isExactModuleCategory [IsFusion k C] (A : Mon C)
    (hsep : IsSeparableAlgebra A.X) :
    IsExactModuleCategory k (BimodCatB (Mon.trivial C)) (Bimod (Mon.trivial C) A) := by
  have hss : IsSemisimple (Bimod (Mon.trivial C) A) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k isSeparableAlgebra_trivial hsep
  have hfa : IsFiniteAbelian k (Bimod (Mon.trivial C) A) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k isSeparableAlgebra_trivial hsep
  have hss' : IsSemisimple (BimodCatB (Mon.trivial C)) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k isSeparableAlgebra_trivial
      isSeparableAlgebra_trivial
  have hfa' : IsFiniteAbelian k (BimodCatB (Mon.trivial C)) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k isSeparableAlgebra_trivial
      isSeparableAlgebra_trivial
  exact isExactModuleCategory_of_isSemisimple k _ _

end BimodAction

section Main

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.rightModuleAction Bimod.rightModuleAction_actionLinear
  RestrictAlong.action RestrictAlong.actionLinear

/-- The bimodules over a separable algebra `A` of a fusion category `C` are the dual category
of `C` with respect to an exact module category (the right `A`-modules), which is semisimple
and finite. -/
theorem BimodCatB.exists_isExactModuleCategory (A : Mon C) (hsep : IsSeparableAlgebra A.X) :
    ∃ (M : Type (max u v)) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : IsExactModuleCategory k C M),
      IsTensorEquivalent k (BimodCatB A) (ModuleEnd k C M)ᴹᵒᵖ ∧ IsSemisimple M ∧
        IsFiniteAbelian k M := by
  have hss : IsSemisimple (Bimod (Mon.trivial C) A) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k isSeparableAlgebra_trivial hsep
  have hfa : IsFiniteAbelian k (Bimod (Mon.trivial C) A) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k isSeparableAlgebra_trivial hsep
  have hex := Bimod.rightModule_isExactModuleCategory k A hsep
  have hD := BimodCatB.isTensorEquivalent_mop_moduleEnd_rightModule k A hsep
  obtain ⟨e, hM, hA, hL⟩ := (isTensorEquivalent_iff k C (BimodCatB (Mon.trivial C))).1
    (BimodCatB.isTensorEquivalent_trivial k).symm
  exact ⟨RestrictAlong e.functor (Bimod (Mon.trivial C) A), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    hD.trans (isTensorEquivalent_mop_moduleEnd_restrictAlong e), hss, hfa⟩

end Main

end TensorCat
