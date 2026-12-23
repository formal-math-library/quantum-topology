import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]

/-- In the monoidal opposite `(LeftModuleEndofunctor C M)ᴹᵒᵖ` the tensor product acts as
composition in the order `F ∘ G` (first `G`, then `F`): `mop F ⊗ mop G` is `mop (G ⊗ F)`, and
`G ⊗ F` is `G ⋙ F`. -/
theorem LeftModuleEndofunctor.mop_tensorObj_obj [MonoidalLeftAction C M]
    (F G : LeftModuleEndofunctor C M) (m : M) :
    (MonoidalOpposite.mop F ⊗ MonoidalOpposite.mop G).unmop.toFunctor.obj m =
      F.toFunctor.obj (G.toFunctor.obj m) := rfl

/-- The tensor product of `Fun(M, M)_C` is composition in Mathlib's order, as functors and not
only on objects: the underlying functor of `F ⊗ G` is `F ⋙ G` (first `F`, then `G`). -/
theorem RightModuleEndofunctor.tensorObj_toFunctor [MonoidalRightAction C M]
    (F G : RightModuleEndofunctor C M) :
    (F ⊗ G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

end CategoryTheory
