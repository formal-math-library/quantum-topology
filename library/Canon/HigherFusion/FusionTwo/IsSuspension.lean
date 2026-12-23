import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Deloop
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.TensorCat.Suspension

/-!
# The suspension `ΣB` of a braided fusion category

For a braided fusion category `B` the suspension `ΣB` is the 2-category of finite semisimple
`B`-module categories with the relative Deligne product over `B`, or equally the idempotent
completion of the delooping of `B` with the product of separable algebras given by the braiding.
A linear monoidal 2-category is a suspension of `B` when it is monoidally equivalent to this one.

## Main definitions

* `HigherFusion.IsSuspension k B MD`: the monoidal 2-category given by `MD` is `ΣB`.
-/

universe w v u w' v' u'

open CategoryTheory MonoidalCategory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear

variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [TensorCat.IsFusion k B]
  {D : Type u'} [Bicategory.{w', v'} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)]

/-- A `k`-linear monoidal 2-category, given by `MD` on `D`, **is the suspension `ΣB`** of the
braided fusion category `B` over an algebraically closed field `k` of characteristic zero when it is
monoidally equivalent to the 2-category `Mod(B)` of finite semisimple left `B`-module categories,
module functors and module transformations, with the monoidal structure `M` induced from the
delooping of `B`, which has the structure given by the braiding.  Equivalence to any one such `M`
is enough (`HigherFusion.isSuspension_iff`).  Every braided fusion category has a suspension, and it
is a fusion 2-category (`HigherFusion.exists_isSuspension`).  A fusion 2-category is the suspension
of `B` exactly when it is connected, every nonzero object receiving a nonzero 1-morphism from the
unit, and the endomorphisms of its unit are `B` as a braided category
(`HigherFusion.isSuspension_iff_connected`).  `M` is the only structure that extends that of the
delooping, and `Mod(B)` is the idempotent completion of the delooping by an equivalence that carries
the inclusion into the completion to the extension.  The product of `M` is the tensor product of
separable algebras formed with the braiding, and is the relative Deligne product over `B`.

Convention: `ΣB` up to monoidal equivalence; left `B`-module categories are right ones over `Bᴹᵒᵖ`, as the delooping composes `X` then `Y` to `X ⊗ Y`; algebras `P`, `Q` are multiplied with the braiding at `(Q, P)`. 

See more: douglas-reutter-fusion-2-categories-4-manifolds p.43 -/
@[nolint unusedArguments]
def IsSuspension [IsAlgClosed k] [CharZero k] (MD : MonoidalBicategory D) : Prop :=
  haveI := TensorCat.IsLocallyFinite.isIdempotentComplete k B
  haveI : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
    inferInstanceAs (IsIdempotentComplete B)
  ∃ (M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ))
    (completion : SeparableMonad (MonoidalSingleObj B) ⥤ᵖ SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)
    (d : DeloopingExtension M),
    Nonempty (TensorCat.RelativeDeligneTensor M) ∧ AreMonoidallyEquivalent k MD M ∧
      completion.IsEquivalence ∧
      Nonempty (Bicategory.Equivalence d.extension.toPseudofunctor
        ((Suspension.completionInclusion B).comp completion)) ∧
      ∀ P Q : SeparableMonad (MonoidalSingleObj B),
        ∃ (R : SeparableMonad (MonoidalSingleObj B)) (e : (R.p : B) ≅ (P.p : B) ⊗ (Q.p : B)),
          (monadUnit R.p : 𝟙_ B ⟶ (R.p : B)) ≫ e.hom =
              (λ_ (𝟙_ B)).inv ≫ ((monadUnit P.p : 𝟙_ B ⟶ (P.p : B)) ⊗ₘ
                (monadUnit Q.p : 𝟙_ B ⟶ (Q.p : B))) ∧
            (monadMul R.p : (R.p : B) ⊗ (R.p : B) ⟶ (R.p : B)) ≫ e.hom =
              (e.hom ⊗ₘ e.hom) ≫ tensorμ (P.p : B) (Q.p : B) (P.p : B) (Q.p : B) ≫
                ((monadMul P.p : (P.p : B) ⊗ (P.p : B) ⟶ (P.p : B)) ⊗ₘ
                  (monadMul Q.p : (Q.p : B) ⊗ (Q.p : B) ⟶ (Q.p : B))) ∧
            Nonempty (Bicategory.Equivalence
              (M.tensorObj (completion.obj P) (completion.obj Q)) (completion.obj R))

end HigherFusion
