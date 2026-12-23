import Canon.AlgebraicGeometry.Stack.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

universe u u'

open CategoryTheory Bicategory Opposite AlgebraicGeometry

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {Y : Scheme.{u}} {N M : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}} (f : StrongTrans N M)

/-- A scheme `p : W → U` with `n₀ ∈ N(W)` and `α₀ : f_W(n₀) ≅ p^* u` represents the 2-fibre
product `U ×_M N` of `f : N → M` with the morphism `U → M` classified by `u ∈ M(U)`. For every
`g : T → U` and every object `(n, α)` of the fibre over `T` (`n ∈ N(T)`, `α : f_T(n) ≅ g^* u`)
there is exactly one pair `(h, β)`, with `h : T → W` over `U` and `β : n ≅ h^* n₀`, such that
`α` is `f_T(β)` followed by the naturality isomorphism `f_T(h^* n₀) ≅ h^* f_W(n₀)`, then `h^* α₀`,
then `h^* p^* u ≅ g^* u`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.27,
part 1.
Catalogue: ht-def-representable-morphism-of-stacks. -/
def IsFiberProductRepresentation {U : Over Y} (u : M.obj (.mk (op U))) (W : Over U)
    (n₀ : N.obj (.mk (op W.left)))
    (α₀ : (f.app _).toFunctor.obj n₀ ≅ (M.map W.hom.op.toLoc).toFunctor.obj u) : Prop :=
  ∀ (T : Over U) (n : N.obj (.mk (op T.left)))
    (α : (f.app _).toFunctor.obj n ≅ (M.map T.hom.op.toLoc).toFunctor.obj u),
    Nonempty (Unique (Σ h : T ⟶ W, {β : n ≅ (N.map h.left.op.toLoc).toFunctor.obj n₀ //
      α.hom = (f.app _).toFunctor.map β.hom ≫
        (f.naturality h.left.op.toLoc).hom.toNatTrans.app n₀ ≫
        (M.map h.left.op.toLoc).toFunctor.map α₀.hom ≫
        (M.mapComp' W.hom.op.toLoc h.left.op.toLoc T.hom.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Over.w])).inv.toNatTrans.app u}))

/-- A morphism of stacks `f : N → M` is representable if it is so over every morphism `U → M`
with affine source, i.e. for every `u ∈ M(U)` with `U` affine over `Y`, the 2-fibre product
`U ×_M N` is a scheme: some `W → U` with a universal object represents it.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.27,
part 1.
Catalogue: ht-def-representable-morphism-of-stacks. -/
def IsRepresentable : Prop :=
  ∀ (U : Over Y), IsAffine U.left → ∀ u : M.obj (.mk (op U)),
    ∃ (W : Over U) (n₀ : N.obj (.mk (op W.left)))
      (α₀ : (f.app _).toFunctor.obj n₀ ≅ (M.map W.hom.op.toLoc).toFunctor.obj u),
      f.IsFiberProductRepresentation u W n₀ α₀

/-- A representable morphism of stacks `f : N → M` has the property `P` of morphisms of schemes
if for every morphism `U → M` with affine source, the projection `U ×_M N → U` has `P`.
Here `U ×_M N` is a scheme `W → U` representing the 2-fibre product, and `P` is tested on
`W → U`. Goerss assumes `P` closed under base change; that is not imposed here.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.27,
part 2.
Catalogue: ht-def-representable-morphism-having-a-property-p-of-schemes. -/
def IsRepresentableWith (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ (U : Over Y), IsAffine U.left → ∀ u : M.obj (.mk (op U)),
    ∃ (W : Over U) (n₀ : N.obj (.mk (op W.left)))
      (α₀ : (f.app _).toFunctor.obj n₀ ≅ (M.map W.hom.op.toLoc).toFunctor.obj u),
      f.IsFiberProductRepresentation u W n₀ α₀ ∧ P W.hom.left

end CategoryTheory.Pseudofunctor.StrongTrans
