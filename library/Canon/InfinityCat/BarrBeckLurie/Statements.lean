/-
The Barr–Beck–Lurie monadicity theorem and its dual.
-/
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.Comonad
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.PreservedRealization
import Canon.InfinityCat.SplitSimplicialObject

/-!
# The Barr–Beck–Lurie theorem

A functor with a left adjoint is monadic exactly when it is conservative and preserves the
colimits, which are to exist, of the simplicial objects that it splits; dually for a functor
with a right adjoint and comonads.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- **Barr–Beck–Lurie monadicity.**  Let `G : D ⟶ C` be a functor of quasicategories with left
adjoint `F`.  Then `G` is conservative and every `G`-split simplicial object of `D` has a colimit
that `G` preserves exactly when there are a monad `T` on `C` and an equivalence from `D` to the
modules over `T` that carries `G` to the forgetful functor, up to natural equivalence; equally,
exactly when there are a monoidal infinity-category `E`, an infinity-category left tensored over
it whose underlying infinity-category is equivalent to `C`, and an algebra `a` of `E`, with such
an equivalence from `D` to the modules over `a`.  Every such monad has underlying endofunctor
`G ∘ F`.  Dually, as `F` has the right adjoint `G`, there are a
comonad on `D` and an equivalence from `C` to its comodules under which `F` is the forgetful
functor exactly when `F` is conservative and every `F`-split cosimplicial object of `C` has a
limit that `F` preserves; every such comonad has underlying endofunctor `F ∘ G`.

Catalogue: qt-thm-w-gl-barr-beck-lurie
First proved or stated (we believe): Beck (c. 1966), unpublished manuscript (classical case); Lurie (2007), Derived Algebraic Geometry II: Noncommutative Algebra (∞-categorical case). -/
theorem barrBeckLurie {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Adjunction F G) :
    (((IsConservative G.hom ∧
          ∀ V : SimplicialObjectIn D.obj, IsGSplit G.hom V → HasPreservedRealization G.hom V) ↔
        ∃ (T : (monads C.obj) _⦋0⦌) (e : D.obj ⟶ monadModules C.obj T),
          IsEquivalence e ∧ AreEquivalentFunctors (e ≫ monadModulesForget C.obj T) G.hom) ∧
      ((IsConservative G.hom ∧
          ∀ V : SimplicialObjectIn D.obj, IsGSplit G.hom V → HasPreservedRealization G.hom V) ↔
        ∃ (E X : SSet.{u}) (p : E ⟶ nerve (DeltaCat.{u} 1)ᵒᵖ) (r : X ⟶ E)
          (U : (tensoredUnderlying p r : SSet.{u}) ⟶ C.obj) (a : (algebraObjects p) _⦋0⦌)
          (e : D.obj ⟶ leftModulesOver p r a),
          IsLeftTensored p r ∧ IsEquivalence U ∧ IsEquivalence e ∧
            AreEquivalentFunctors (e ≫ leftModulesForget p r a ≫ U) G.hom) ∧
      ∀ (T : (monads C.obj) _⦋0⦌) (e : D.obj ⟶ monadModules C.obj T),
        IsEquivalence e → AreEquivalentFunctors (e ≫ monadModulesForget C.obj T) G.hom →
          AreEquivalentFunctors (monadEndofunctor C.obj T) (F.hom ≫ G.hom)) ∧
    (((∃ (T : (comonads D.obj) _⦋0⦌) (e : C.obj ⟶ comonadComodules D.obj T),
          IsEquivalence e ∧ AreEquivalentFunctors (e ≫ comonadComodulesForget D.obj T) F.hom) ↔
        IsConservative F.hom ∧
          ∀ V : CosimplicialObjectIn C.obj, IsFSplit F.hom V → HasPreservedTotalization F.hom V) ∧
      ∀ (T : (comonads D.obj) _⦋0⦌) (e : C.obj ⟶ comonadComodules D.obj T),
        IsEquivalence e → AreEquivalentFunctors (e ≫ comonadComodulesForget D.obj T) F.hom →
          AreEquivalentFunctors (comonadEndofunctor D.obj T) (G.hom ≫ F.hom)) :=
  sorry

end InfinityCat
