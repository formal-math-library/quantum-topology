/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bimod.TensorFunctorExists
import Canon.Lemmas.Bimod.TensorFunctorMap

/-!
# The functors that are exhibited as `N ⊗_R -`

The universal property of the tensor products with a bimodule `N` determines the functor: the
functors with such data are those isomorphic, as functors that commute with the right actions, to
the functor `N ⊗_R -` whose values are the coequalizers.

## Main results

* `Bimod.TensorFunctorData.nonempty_iff`: the functors exhibited as `N ⊗_R -`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonObj

namespace Bimod.TensorFunctorData

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S : Mon A} {N : Bimod S R}
  {G G' : Mod A R.X ⥤ Mod A S.X} [G.RightLinear A] [G'.RightLinear A]

/-- The underlying isomorphism of objects of an isomorphism of functors to modules. -/
def objIso (e : G ≅ G') (X : Mod A R.X) : (G.obj X).X ≅ (G'.obj X).X where
  hom := (e.hom.app X).hom
  inv := (e.inv.app X).hom
  hom_inv_id := congrArg Mod.Hom.hom (e.hom_inv_id_app X)
  inv_hom_id := congrArg Mod.Hom.hom (e.inv_hom_id_app X)

/-- The projections onto the values of an isomorphic functor. -/
def ofIso (T : TensorFunctorData N G) (e : G ≅ G') (he : NatTrans.IsRightLinear A e.hom) :
    TensorFunctorData N G' where
  π X := T.π X ≫ (e.hom.app X).hom
  balanced X := by
    rw [← Category.assoc, T.balanced]
    simp only [Category.assoc]
  isColimit X := IsColimit.ofIsoColimit (T.isColimit X) (Cofork.ext (objIso e X) rfl)
  π_smul X := by
    rw [whiskerLeft_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) (e.hom.app X).isModHom.smul_hom.symm).trans ((reassoc_of% T.π_smul X) _)
  naturality f := by
    rw [← Category.assoc, T.naturality, Category.assoc, Category.assoc]
    exact congrArg (T.π _ ≫ ·) (congrArg Mod.Hom.hom (e.hom.naturality f))
  π_μᵣ X a := by
    have h := congrArg Mod.Hom.hom (he X a)
    rw [comp_whiskerRight, Category.assoc]
    refine (congrArg (fun t => _ ≫ _ ≫ t) h).trans ?_
    exact (reassoc_of% T.π_μᵣ X a) _

variable [HasCoequalizers A] [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] leftModTensorRightLinear

/-- **The functors exhibited as tensor products with `N`** are those isomorphic to the functor
`N ⊗_R -`, whose values are the coequalizers, by isomorphisms that respect the right actions. -/
theorem nonempty_iff : Nonempty (TensorFunctorData N G) ↔
    ∃ e : leftModTensor N ≅ G, NatTrans.IsRightLinear A e.hom :=
  ⟨fun ⟨T⟩ => ⟨mapIso (leftModTensorData N) T (Iso.refl N),
    isRightLinear_map (leftModTensorData N) T (𝟙 N)⟩,
    fun ⟨e, he⟩ => ⟨(leftModTensorData N).ofIso e he⟩⟩

end Bimod.TensorFunctorData
