import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence
import Canon.AlgebraicTopology.Quasicategory.FunctorCategory
import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityFoundations.ColimitCofinal
import Canon.InfinityFoundations.KanExtension
import Canon.InfinityFoundations.SmallColimits

/-!
# Left Kan extensions and the cofinality criterion
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace InfinityFoundations

/-- For `f : C ⟶ D` with `D` an ∞-category: if `C` is one too and both are small, restriction
along `f` into an ∞-category `E` with all small colimits has a left adjoint, whose value at `F` is
computed by the colimits of `F` over the `C ×_D D_{/d}` through the unit, which is an equivalence
for fully faithful `f`; and for any simplicial set `C`, `f` is cofinal for colimits exactly when
every `C ×_D D_{d/}` is weakly contractible.

Catalogue: qt-thm-w-gl-kan-extensions-and-cofinality
First proved or stated (we believe): Lurie (2009), Higher Topos Theory [cofinality criterion credited to Joyal].
See more: lurie-htt p.254 ; lurie-htt p.302 ; lurie-htt p.306
Convention: small means having w-small sets of simplices; C, D and E lie in any universe above w. -/
theorem kanExtensions_and_cofinality {C D : SSet.{max u (w + 1)}} [D.Quasicategory]
    (f : C ⟶ D) :
    (∀ [C.Quasicategory], (∀ n, Small.{w} (C.obj n)) → (∀ n, Small.{w} (D.obj n)) →
      ∀ (E : SSet.{max u (w + 1)}) [E.Quasicategory],
      InfinityCat.HasSmallColimits.{w} E →
      letI R : (⟨SSet.Fun D E, inferInstance⟩ : SSet.QCat) ⟶ ⟨SSet.Fun C E, inferInstance⟩ :=
        ObjectProperty.homMk ((MonoidalClosed.pre f).app E)
      (∃ L, Nonempty (InfinityCat.Adjunction L R)) ∧
        ∀ L (adj : InfinityCat.Adjunction L R) (F : C ⟶ E) (G : D ⟶ E),
          (SSet.Fun D E).unitHomEquiv (MonoidalClosed.curry' G) =
            L.hom.app _ ((SSet.Fun C E).unitHomEquiv (MonoidalClosed.curry' F)) →
          IsPointwiseLeftKanExtension f F G (MonoidalClosed.uncurry
              (lift (SSet.const ((SSet.Fun C E).unitHomEquiv (MonoidalClosed.curry' F)))
                (𝟙 Δ[1]) ≫ adj.unit)) ∧
            (InfinityCat.IsFullyFaithful f →
              (SSet.Edge.mk' (SSet.yonedaEquiv
                (lift (SSet.const ((SSet.Fun C E).unitHomEquiv (MonoidalClosed.curry' F)))
                  (𝟙 Δ[1]) ≫ adj.unit))).IsEquivalence)) ∧
      (IsCofinalForColimits f ↔
        ∀ d : D _⦋0⦌, SSet.IsContractible (pullback f (sliceUnderVertexForget d))) :=
  sorry

end InfinityFoundations
