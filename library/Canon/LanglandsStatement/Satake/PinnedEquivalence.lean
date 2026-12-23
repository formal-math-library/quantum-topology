import Canon.ClassicalLanglands.Representation.Weight
import Canon.Comodule.Forgetful
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Equivalences with representations that respect a torus and a nilpotent

Geometric Satake identifies the Satake category, with cohomology, its weights and the action of
the Chern class of the determinant line, with the representations of the dual group, with the
forgetful functor, the weights of a maximal torus and the action of an element of the Lie algebra.

## Main definitions

* `LanglandsStatement.IsPinnedEquivalence`: such an identification.
-/

noncomputable section

universe u v w z x

open CategoryTheory MonoidalCategory

namespace LanglandsStatement

/-- Let `ω` be a monoidal functor from a braided `k`-linear category `C` to vector spaces, `W` a
family of subspaces of its values indexed by the characters of a torus in `Spec A` and `c` an
endomorphism of `ω`.  A symmetric monoidal functor `S` from the representations of `Spec A` with
an isomorphism `β` from `ω ∘ S` to the forgetful functor is a **pinned equivalence** for the torus
and an element `e` of the Lie algebra when `S` is a linear equivalence and `β` is monoidal, takes
each `W l` onto the `l`-weight space and takes `c` to the action of `e`.

See more: zhu-intro-affine-grassmannians p.71
Convention: stated for any C, ω, W, c and e; in geometric Satake they are the Satake category, cohomology, its weight parts, the first Chern class and the sum of the simple root vectors of the pinning of the dual group. -/
structure IsPinnedEquivalence {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]
    {Λ : Type x} [AddCommMonoid Λ] {C : Type w} [Category.{z} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C] (ω : C ⥤ ModuleCat.{u} k) [ω.Monoidal]
    (W : ∀ Y : C, Λ → Submodule k (ω.obj Y)) (c : ω ⟶ ω) (φ : A →ₐc[k] AddMonoidAlgebra k Λ)
    (e : HopfAlgebra.PointDerivation k A) (S : FDComod k A ⥤ C) [S.Braided]
    (β : S ⋙ ω ≅ FDComod.forgetModule) : Prop where
  /-- `S` is an equivalence of categories. -/
  isEquivalence : S.IsEquivalence
  /-- `S` is additive. -/
  additive : S.Additive
  /-- `S` is linear. -/
  linear : S.Linear k
  /-- `β` is monoidal. -/
  isMonoidal : β.hom.IsMonoidal
  /-- `β` takes the parts `W l` onto the weight spaces. -/
  map_weight : ∀ (V : FDComod k A) (l : Λ),
    (W (S.obj V) l).map (β.hom.app V).hom = FDComod.weightSpace φ V l
  /-- `β` takes `c` to the action of `e`. -/
  map_endomorphism : ∀ V : FDComod k A, c.app (S.obj V) ≫ β.hom.app V =
    β.hom.app V ≫ ModuleCat.ofHom (HopfAlgebra.PointDerivation.differential V e)

end LanglandsStatement

end
