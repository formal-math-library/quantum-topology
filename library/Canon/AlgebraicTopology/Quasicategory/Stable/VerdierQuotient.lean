import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
/-!
# Verdier quotients and inserters

The edges that have a cofibre in a given class of objects, kernels of functors, partially exact
functors, and the inserter of two functors of ∞-categories.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- `y` is a *cofiber* of `g'' : x'' ⟶ x`: a pushout square on `x'' ⟶ x` and
`x'' ⟶ y''` with `y''` a zero object and opposite corner `y`.
See more: Nikolaus–Scholze, On topological cyclic homology, Theorem I.3.3(i), p. 19.
Catalogue: ht-con-verdier-quotient. -/
def IsCofiberOf {X : SSet.{u}} {x'' x : X _⦋0⦌} (g'' : Edge x'' x) (y : X _⦋0⦌) : Prop :=
  ∃ (y'' : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (f : Edge x y) (h : Edge x'' y)
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    IsZeroVertex X y'' ∧ IsPushoutSquare τ₁ τ₂

/-- The class `W` of edges of `X` having a cofiber in `D`.
See more: Nikolaus–Scholze, On topological cyclic homology, Theorem I.3.3(i), p. 19.
Catalogue: ht-con-verdier-quotient. -/
def verdierWeakEquivalences {X : SSet.{u}} (D : X _⦋0⦌ → Prop) (e : X _⦋1⦌) : Prop :=
  ∃ y, IsCofiberOf (Edge.mk' e) y ∧ D y

/-- The *kernel* of a functor `F : X ⟶ Y` (between stable ∞-categories): the full
subcategory of `X` on the objects `F` sends to a zero object of `Y`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 22, footnote 13.
Catalogue: ht-def-kernel-of-an-exact-functor. -/
def kernelSubcomplex {X Y : SSet.{u}} (F : X ⟶ Y) : X.Subcomplex :=
  fullSubcomplex X fun x => IsZeroVertex Y (F.app _ x)

/-- `F : P ⟶ E` is *partially exact* over `q : P ⟶ A` and the vertices `T` of `A` (NS: the
`C_p`-torsors `S` of `N(Free_{C_p})`): for each `a ∈ T` the restriction of `F` to the fibre
`{a} ×_A P` is exact.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 81, prose.
Catalogue: ht-def-partially-exact-functor. -/
def IsPartiallyExact {P A E : SSet.{u}} (q : P ⟶ A) (T : A _⦋0⦌ → Prop) (F : P ⟶ E) : Prop :=
  ∀ a, T a → IsExactFunctor (pullback.fst q (const (X := Δ[0]) a) ≫ F)

/-- The *inserter* (lax equalizer) `LEq(F, G)` of `F, G : C ⟶ D`: the pullback of
`(F, G) : C ⟶ D × D` and `(ev₀, ev₁) : Fun(Δ¹, D) ⟶ D × D`; its objects are pairs of `c ∈ C`
and an edge `F c ⟶ G c`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.4.
Catalogue: ht-def-inserter. -/
def inserter {C D : SSet.{u}} (F G : C ⟶ D) : SSet.{u} :=
  pullback (lift F G) (lift (evalArrow D 0) (evalArrow D 1))

/-- The projection `LEq(F, G) ⟶ C`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.4.
Catalogue: ht-def-inserter. -/
def inserter.fst {C D : SSet.{u}} (F G : C ⟶ D) : inserter F G ⟶ C := pullback.fst _ _

/-- The projection `LEq(F, G) ⟶ Fun(Δ¹, D)`, `(c, f) ↦ f`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.4.
Catalogue: ht-def-inserter. -/
def inserter.arrow {C D : SSet.{u}} (F G : C ⟶ D) : inserter F G ⟶ (ihom Δ[1]).obj D :=
  pullback.snd _ _

end SSet
