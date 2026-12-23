/-
The categories over the maps to `⟨1⟩` read as given categories.
-/
import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexHom

/-!
# Readings of displayed categories

The displayed category of a family of finitely cocomplete linear categories is known by these up to
equivalence. The identifications with given categories are called readings here; over `⟨2⟩` they
turn the functor that moves objects along the map that joins both points into the given product.

## Main definitions

* `FurtherProofs.CatC.Displayed.cat V`: the category of a displayed category over `⟨1⟩`.
* `FurtherProofs.CatC.Displayed.IsReading ε`: identifications with a given category.
* `FurtherProofs.CatC.Displayed.IsProductReading ε₁ ε₂ ε₃`: identifications with a given product.
-/

open CategoryTheory CategoryTheory.Limits HigherCat HigherFusion
open TensorCat (foldMorphism)

namespace FurtherProofs.CatC.Displayed

/-- The category of a displayed category over `⟨1⟩`: the objects over the identity. -/
abbrev cat (V : Displayed (1 : ℕ) (Fin 1)) : Type :=
  V.Fib 0 (𝟙 _)

/-- The functors of the right exact displayed functors over `⟨1⟩`. -/
abbrev RexHom.functor {V V' : Displayed (1 : ℕ) (Fin 1)} : RexHom V V' ⥤ V.cat ⥤ V'.cat :=
  RexHom.fib 0 (𝟙 _)

/-- A linear equivalence of the category of objects over a map to `⟨1⟩` with a given category. -/
structure IsReading {m : SegalGamma} {V : Displayed m (Fin 1)} {r : m ⟶ (1 : ℕ)} {A : CatCObj}
    (ε : V.Fib 0 r ⥤ A) : Prop where
  /-- It is an equivalence. -/
  isEquivalence : ε.IsEquivalence
  /-- It is linear. -/
  map_scal : ∀ (x : V.Fib 0 r) (z : ℂ), ε.map (V.scal x z) = z • 𝟙 (ε.obj x)

/-- Linear equivalences of the categories of objects over the three maps `⟨2⟩ ⟶ ⟨1⟩` with the
factors and the total category of a product. -/
structure IsProductReading {V : Displayed (2 : ℕ) (Fin 1)} {τ : CatCProducts}
    (ε₁ : V.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ τ.1)
    (ε₂ : V.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ τ.2.1)
    (ε₃ : V.Fib 0 foldMorphism ⥤ τ.2.2.1) : Prop where
  first : IsReading ε₁
  second : IsReading ε₂
  total : IsReading ε₃
  /-- Moving an object to `⟨1⟩` is the product of its two parts. -/
  exists_iso : ∃ (π₁ : V.PushFunctor (le_refl 0) (𝟙 _) (SegalGamma.segalMorphism 2 0))
    (π₂ : V.PushFunctor (le_refl 0) (𝟙 _) (SegalGamma.segalMorphism 2 1))
    (π₃ : V.PushFunctor (le_refl 0) (𝟙 _) foldMorphism),
    Nonempty ((π₁.functor ⋙ ε₁).prod' (π₂.functor ⋙ ε₂) ⋙ Functor.uncurry.obj τ.2.2.2.1 ≅
      π₃.functor ⋙ ε₃)

end FurtherProofs.CatC.Displayed
