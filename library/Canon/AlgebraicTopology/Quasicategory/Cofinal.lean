import Canon.AlgebraicTopology.Quasicategory.Slice
import Canon.AlgebraicTopology.HomotopyColimit.Cofinality

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject)

namespace SSet

set_option quotPrecheck false in
/-- `X` trivially augmented, as a presheaf on `Δ₊`. -/
local notation "⟪" X "⟫" => equivAugmentedSimplicialObject.inverse.obj
  ((SimplicialObject.trivAugmentation _).obj X)

/-- The projection `D_{d/} ⟶ D` from the slice under a vertex `d`: an `n`-simplex of `D_{d/}`,
a map `Δ⁰ ⋆ Δⁿ ⟶ D` sending the cone point to `d`, goes to its restriction to the base
`Δⁿ ⊆ Δ⁰ ⋆ Δⁿ`.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 7, unnumbered bullet 7.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §2.2.1, unnumbered.
See more: Groth, A short course on ∞-categories, Perspective 2.30(i), unnumbered.
Catalogue: ht-def-cofinal-morphism. -/
noncomputable def underProj {D : SSet.{u}} (d : D _⦋0⦌) :
    coslice (yonedaEquiv.symm d : Δ[0] ⟶ D) ⟶ D where
  app n := ↾fun g ↦ yonedaEquiv ((joinInr (stdSimplex.obj n.unop)).app Δ[0] ≫ g.1)
  naturality n m θ := by
    have key : ∀ {X Y Y' : SSet.{u}} (g : Y ⟶ Y'),
        g ≫ (joinInr Y').app X = (joinInr Y).app X ≫ (Prod.sectR X SSet.{u} ⋙ join).map g := by
      intro X Y Y' g
      ext k y
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((Functor.lanUnit (tensor _)).naturality ((externalProductBifunctor _ _ _).map
          ((equivAugmentedSimplicialObject.inverse.map
            ((SimplicialObject.trivAugmentation _).map (𝟙 X)),
              equivAugmentedSimplicialObject.inverse.map
                ((SimplicialObject.trivAugmentation _).map g)) :
                  (⟪X⟫, ⟪Y⟫) ⟶ (⟪X⟫, ⟪Y'⟫))))
        (op WithInitial.star, op (WithInitial.of k.unop))) _)
      exact congrArg (fun z ↦ Augmented.presheafJoinι ⟪X⟫ ⟪Y'⟫ _ _ z)
        (Prod.ext (Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)) rfl)
    ext g
    change yonedaEquiv ((joinInr (stdSimplex.obj m.unop)).app Δ[0] ≫
      (Prod.sectR (Δ[0] : SSet.{u}) SSet.{u} ⋙ join).map (SSet.stdSimplex.map θ.unop) ≫ g.1) =
        D.map θ (yonedaEquiv ((joinInr (stdSimplex.obj n.unop)).app Δ[0] ≫ g.1))
    exact (congrArg yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.1) (key (X := Δ[0]) (SSet.stdSimplex.map θ.unop)).symm).trans
        (Category.assoc _ _ _)))).trans (uliftYonedaEquiv_naturality _ θ).symm

/-- The comma ∞-category `C ×_D D_{d/}` of a map `f : C ⟶ D` under a vertex `d` of `D`: the
pullback of `f` along the projection `D_{d/} ⟶ D`. Its vertices are the pairs of a vertex `c`
of `C` and an edge `d ⟶ f(c)` of `D`.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 7, unnumbered bullet 7.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §2.2.1, unnumbered.
See more: Groth, A short course on ∞-categories, Perspective 2.30(i), unnumbered.
Catalogue: ht-def-cofinal-morphism. -/
noncomputable def underComma {C D : SSet.{u}} (f : C ⟶ D) (d : D _⦋0⦌) : SSet.{u} :=
  pullback f (underProj d)

/-- A functor `f : C ⟶ D` of ∞-categories (quasi-categories) is *left cofinal* if for every
object `d` of `D` the ∞-category `C ×_D D_{d/}` is weakly contractible (non-empty, with
`C ×_D D_{d/} ⟶ Δ⁰` a weak homotopy equivalence). HTT calls this property *cofinal*.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 7, unnumbered bullet 7.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §2.2.1, unnumbered.
See more: Groth, A short course on ∞-categories, Perspective 2.30(i), unnumbered.
Catalogue: ht-def-cofinal-morphism. -/
def IsLeftCofinalFunctor {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (f : C ⟶ D) :
    Prop :=
  ∀ d : D _⦋0⦌, (underComma f d).IsContractible

end SSet
