import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule
import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
/-!
# Pairs of an algebra structure, formed with the cut functor

The quasi-category of the algebras `Alg²(C)` of a family of monoidal ∞-categories, formed with the
functor `Cut` from the opposite simplex category.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace SSet

variable {C E S : SSet.{u}}

/-- The map `Assoc² → LM⊗` through which the inert morphisms of `Assoc²` are read: the projection
`Assoc² = N(Δ)ᵒᵖ ×_{Assoc⊗} E₁⊗ → N(Δ)ᵒᵖ`, then `Cut : N(Δ)ᵒᵖ → Assoc⊗`, then the inclusion
`Assoc⊗ ⊆ LM⊗` of the objects `(⟨n⟩, ∅)`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def assocSqToLM (e : E ⟶ assNerve.{u}) : assocSq cutNerve.{u} e ⟶ lmNerve.{u} :=
  pullback.fst cutNerve e ≫ cutNerve ≫ assToLM

/-- `Alg²(C)` for a coCartesian `S`-family `q : C⊗ → E₁⊗ × S` of `E₁`-monoidal ∞-categories: the
full simplicial subset of `Fun_{E₁⊗}(Assoc², C⊗) ×_{Fun(Assoc², S)} S` on the vertices `(s, F)`
with `F : Assoc² → C⊗_s` carrying every inert morphism of `Assoc²` (image in `LM⊗` inert) to an
inert morphism of `C⊗_s` (for the ∞-operad `C⊗_s → E₁⊗ → Assoc⊗ → N(Fin∗)`). `Assoc²` is formed
with the print's `Cut`; `e : E₁⊗ → Assoc⊗` stays a parameter. The hypotheses on `q` (a coCartesian
`S`-family) are not carried, as in `SSet.algSq`.
See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev algSqTied (e : E ⟶ assNerve.{u}) (q : C ⟶ E ⊗ S) :
    (familyFunctorSpace (pullback.snd cutNerve.{u} e) q).Subcomplex :=
  algSq cutNerve e (assocSqToLM e) lmProj q (e ≫ assProj)

/-- The comparison `N(Δ)ᵒᵖ × Δ¹ → N(Δᵒᵖ × [1])` from the product of simplicial sets on which
`SSet.lmSq` takes its map to `RM⊗` to the nerve of the product category on which the library's
`γ : N(Δ)ᵒᵖ × Δ¹ → LM⊗` of Remark 4.2.2.8 (`SSet.lcutGammaNerve`) is defined: a pair of an
`n`-simplex of `N(Δ)ᵒᵖ` and a map `[n] → [1]` goes to the paired chain of `Δᵒᵖ × [1]`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def deltaOpProdToArrow : deltaOpNerve.{u} ⊗ Δ[1] ⟶ deltaOpArrowNerve.{u} where
  app _ := ↾fun x =>
    x.1.down.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv x.2)).toFunctor ⋙ AsSmall.up
  naturality _ _ _ := rfl

end SSet
