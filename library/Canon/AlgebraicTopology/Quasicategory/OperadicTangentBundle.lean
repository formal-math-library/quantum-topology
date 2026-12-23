import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Spectrum.Excisive
import Canon.Published2.InfinityCat.FullSuboperad

/-!
# The operadic tangent bundle

The tangent bundle of a presentable ∞-category consists of its functors out of pointed finite spaces
that carry pushout squares to pullback squares. For the fibres of a coCartesian fibration of
∞-operads these functors span a full suboperad of the pointwise structure.

## Main definitions

* `ComplementaryLemmas.IsExcisiveVertex`: an object of the pointwise structure that carries pushout squares
  to pullback squares.
* `SSet.OperadicTangentBundle`: the operadic tangent bundle.
-/

universe u

open CategoryTheory Limits CartesianMonoidalCategory MonoidalClosed Simplicial InfinityCat SSet

/-- A vertex of `Fun(K, C^⊗) ×_{Fun(K, O^⊗)} O^⊗` over `X` is a functor from `K` to the fibre `C_X`
of `p`. It is *excisive* if this functor carries pushout squares to pullback squares. -/
def ComplementaryLemmas.IsExcisiveVertex {C O : SSet.{u}} (p : C ⟶ O) (K : SSet.{u})
    (v : (pointwiseFunctorOperad p K).left _⦋0⦌) : Prop :=
  ∃ F : K ⟶ (fibre p ((pointwiseFunctorOperad p K).hom.app _ v) : SSet.{u}),
    F ≫ (fibre p _).ι =
      homOfVertex ((pullback.fst ((ihom K).map p) (curry (snd K O))).app _ v) ∧ IsNExcisive 1 F

/-- The *operadic tangent bundle* `T_C^⊗` of `p : C^⊗ ⟶ O^⊗`, where `q : O^⊗ ⟶ N(Fin_*)`: the full
suboperad of `Fun(S^fin_*, C^⊗) ×_{Fun(S^fin_*, O^⊗)} O^⊗` spanned by the functors from the pointed
finite spaces to a fibre `C_X` over a colour `X` that carry pushout squares to pullback squares. The
projection to `O^⊗` restricts to its map `T_C^⊗ ⟶ O^⊗`.

In the source `p` is a coCartesian fibration of ∞-operads, its fibres over colours are presentable
and its operations preserve sequential colimits; then `T_C^⊗ ⟶ O^⊗` is such a fibration too. The
definition is made for every `p` and `q`.
See more: Lurie, Higher Algebra, Example 7.3.1.15.
Catalogue: ht-con-operadic-tangent-bundle-of-a-presentable-operad. -/
noncomputable def SSet.OperadicTangentBundle {C O : SSet.{u + 1}} (p : C ⟶ O)
    (q : O ⟶ NFin.{u + 1}) :
    (pointwiseFunctorOperad p (pointedFiniteSpaces.{u} : SSet.{u + 1})).left.Subcomplex :=
  Published2.fullSuboperad
    ((pointwiseFunctorOperad p (pointedFiniteSpaces.{u} : SSet.{u + 1})).hom ≫ q)
    {v | ComplementaryLemmas.IsExcisiveVertex p (pointedFiniteSpaces.{u} : SSet.{u + 1}) v.1}
