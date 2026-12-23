import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial MonoidalClosed
  SimplicialCategory Opposite

namespace SSet

/-- The *evaluation homotopy* of the arrow quasi-category: the map `X^{Δ¹} × Δ[1] ⟶ X`,
`(φ, t) ↦ φ(t)`, adjoint to the identity of `X^{Δ¹}`. Its restriction along `ι₀` is the source
projection `d¹ : X^{Δ¹} ⟶ X` and along `ι₁` the target projection `d⁰`; it represents the
universal 2-cell `ι : d¹ ⇒ d⁰`.
Original citation: Riehl, Categorical Homotopy Theory, §18.3.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1, (2.4.2).
Catalogue: ht-con-universal-2-cell-of-the-arrow-quasi-category. -/
noncomputable def arrowEvalHomotopy (X : SSet.{u}) : (ihom Δ[1]).obj X ⊗ Δ[1] ⟶ X :=
  (β_ _ _).hom ≫ (ihom.ev Δ[1]).app X

/-- The *universal 2-cell* `ι : d¹ ⇒ d⁰` of the arrow quasi-category `X^{Δ¹}`: the morphism of
`qCat₂(X^{Δ¹}, X) = h(X^{X^{Δ¹}})` from the source projection `d¹ = ι₀ ≫ arrowEvalHomotopy X` to
the target projection `d⁰ = ι₁ ≫ arrowEvalHomotopy X` represented by the evaluation homotopy,
i.e. the image of the identity 1-cell under the comparison `h((X^{Δ¹})^A) ⟶ h(X^A)^𝟚` at
`A = X^{Δ¹}`. For a quasi-category `X`, every 2-cell into `X` is a whiskering of `ι`
(non-uniquely).
Original citation: Riehl, Categorical Homotopy Theory, §18.3.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1, (2.4.2).
Catalogue: ht-con-universal-2-cell-of-the-arrow-quasi-category. -/
noncomputable def arrowTwoCell (X : SSet.{u}) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom ((ihom Δ[1]).obj X) X))
        (homEquiv' _ X (ι₀ ≫ arrowEvalHomotopy X)) ⟶
      Truncated.HomotopyCategory.mk (homEquiv' _ X (ι₁ ≫ arrowEvalHomotopy X)) :=
  Truncated.HomotopyCategory.homMk
    (Edge.mk (yonedaEquiv (curry (arrowEvalHomotopy X)))
      (by
        refine Functor.HomObj.ext ?_
        funext c b
        ext x
        change (arrowEvalHomotopy X).app c (x, _) = (arrowEvalHomotopy X).app c
          (x, (const (stdSimplex.obj₀Equiv.symm 0) : (ihom Δ[1]).obj X ⟶ Δ[1]).app c x)
        congr 1
        refine Prod.ext rfl ?_
        apply stdSimplex.objEquiv.injective
        ext i : 3
        change (SimplexCategory.δ (n := 0) 1).toOrderHom (b.unop.toOrderHom i) = 0
        rw [Fin.fin_one_eq_zero (b.unop.toOrderHom i)]
        rfl)
      (by
        refine Functor.HomObj.ext ?_
        funext c b
        ext x
        change (arrowEvalHomotopy X).app c (x, _) = (arrowEvalHomotopy X).app c
          (x, (const (stdSimplex.obj₀Equiv.symm 1) : (ihom Δ[1]).obj X ⟶ Δ[1]).app c x)
        congr 1
        refine Prod.ext rfl ?_
        apply stdSimplex.objEquiv.injective
        ext i : 3
        change (SimplexCategory.δ (n := 0) 0).toOrderHom (b.unop.toOrderHom i) = 1
        rw [Fin.fin_one_eq_zero (b.unop.toOrderHom i)]
        rfl)).toTruncated

/-- The *whiskered universal 2-cell* `ι a : d¹ a ⇒ d⁰ a` in `qCat₂(A, X) = h(X^A)` for a 1-cell
`a : A ⟶ X^{Δ¹}`: the 2-cell represented by the homotopy `(a × Δ[1]) ≫ ev : A × Δ[1] ⟶ X`. This
is the value on objects of the comparison functor `qCat₂(A, X^{Δ¹}) ⟶ qCat₂(A, X)^𝟚`, which
sends `a` to the whiskered composite of `ι` with `a`.
Original citation: Riehl, Categorical Homotopy Theory, §18.3.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1, (2.4.2).
Catalogue: ht-con-universal-2-cell-of-the-arrow-quasi-category. -/
noncomputable def arrowTwoCellOf {A X : SSet.{u}} (a : A ⟶ (ihom Δ[1]).obj X) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom A X))
        (homEquiv' A X (a ≫ ι₀ ≫ arrowEvalHomotopy X)) ⟶
      Truncated.HomotopyCategory.mk (homEquiv' A X (a ≫ ι₁ ≫ arrowEvalHomotopy X)) :=
  Truncated.HomotopyCategory.homMk
    (Edge.mk (yonedaEquiv (curry (a ▷ Δ[1] ≫ arrowEvalHomotopy X)))
      (by
        refine Functor.HomObj.ext ?_
        funext c b
        ext x
        change (a ▷ Δ[1] ≫ arrowEvalHomotopy X).app c (x, _) =
          (a ▷ Δ[1] ≫ arrowEvalHomotopy X).app c
            (x, (const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]).app c x)
        congr 1
        refine Prod.ext rfl ?_
        apply stdSimplex.objEquiv.injective
        ext i : 3
        change (SimplexCategory.δ (n := 0) 1).toOrderHom (b.unop.toOrderHom i) = 0
        rw [Fin.fin_one_eq_zero (b.unop.toOrderHom i)]
        rfl)
      (by
        refine Functor.HomObj.ext ?_
        funext c b
        ext x
        change (a ▷ Δ[1] ≫ arrowEvalHomotopy X).app c (x, _) =
          (a ▷ Δ[1] ≫ arrowEvalHomotopy X).app c
            (x, (const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]).app c x)
        congr 1
        refine Prod.ext rfl ?_
        apply stdSimplex.objEquiv.injective
        ext i : 3
        change (SimplexCategory.δ (n := 0) 0).toOrderHom (b.unop.toOrderHom i) = 1
        rw [Fin.fin_one_eq_zero (b.unop.toOrderHom i)]
        rfl)).toTruncated

/-- The *comparison (whiskering) functor* of a 2-cell `κ : p ⇒ q` of `qCat₂(Z, X) = h(X^Z)`:
the functor `qCat₂(A, Z) ⥤ Arrow qCat₂(A, X)` sending a 1-cell `a : A ⟶ Z` to the whiskered
2-cell `κ a : p a ⇒ q a`, and a 2-cell `a ⇒ a'` to the naturality square of the whiskering. It
is the composition functor `h(Z^A) × h(X^Z) ⥤ h(X^A)` (the lax monoidal structure of
`hoFunctor` followed by `hoFunctor.map` of the simplicial composition), curried, flipped and
applied to `κ`.
Original citation: Riehl, Categorical Homotopy Theory, §18.3.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1 and Proposition 2.4.3.
Catalogue: ht-con-universal-2-cell-of-the-arrow-quasi-category. -/
noncomputable def whiskerTwoCell (A : SSet.{u}) {Z X : SSet.{u}}
    {p q : hoFunctor.obj (sHom Z X)} (κ : p ⟶ q) :
    hoFunctor.obj (sHom A Z) ⥤ Arrow (hoFunctor.obj (sHom A X)) where
  obj a := Arrow.mk ((Functor.curry.obj (Functor.LaxMonoidal.μ hoFunctor (sHom A Z) (sHom Z X) ≫
    hoFunctor.map (eComp SSet A Z X)).toFunctor).flip.map κ |>.app a)
  map f := Arrow.homMk
    (((Functor.curry.obj (Functor.LaxMonoidal.μ hoFunctor (sHom A Z) (sHom Z X) ≫
      hoFunctor.map (eComp SSet A Z X)).toFunctor).flip.obj p).map f)
    (((Functor.curry.obj (Functor.LaxMonoidal.μ hoFunctor (sHom A Z) (sHom Z X) ≫
      hoFunctor.map (eComp SSet A Z X)).toFunctor).flip.obj q).map f)
    (((Functor.curry.obj (Functor.LaxMonoidal.μ hoFunctor (sHom A Z) (sHom Z X) ≫
      hoFunctor.map (eComp SSet A Z X)).toFunctor).flip.map κ).naturality f)
  map_id a := by
    ext <;> simp only [Cat.Hom.comp_toFunctor, Functor.flip_obj_obj, Functor.flip_map_app,
      Arrow.mk_left, Arrow.mk_right, Functor.flip_obj_map, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Arrow.homMk_left, Arrow.homMk_right, Arrow.id_left, Arrow.id_right]
  map_comp f g := by
    ext <;> simp only [Cat.Hom.comp_toFunctor, Functor.flip_obj_obj, Functor.flip_map_app,
      Arrow.mk_left, Arrow.mk_right, Functor.flip_obj_map, Functor.map_comp, NatTrans.comp_app,
      Arrow.homMk_left, Arrow.homMk_right, Arrow.comp_left, Arrow.comp_right]

/-- The *comparison functor* `qCat₂(A, X^{Δ¹}) ⥤ Arrow qCat₂(A, X)` of the arrow
quasi-category: whiskering of the universal 2-cell `ι = arrowTwoCell X` by 1-cells
`a : A ⟶ X^{Δ¹}`. On objects it is `a ↦ arrowTwoCellOf a`; for a quasi-category `X` it is
surjective on objects, full and conservative (Lemma 18.2.3).
Original citation: Riehl, Categorical Homotopy Theory, §18.3.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1 and Proposition 2.4.3.
Catalogue: ht-con-universal-2-cell-of-the-arrow-quasi-category. -/
noncomputable def arrowComparison (A X : SSet.{u}) :
    hoFunctor.obj (sHom A ((ihom Δ[1]).obj X)) ⥤ Arrow (hoFunctor.obj (sHom A X)) :=
  whiskerTwoCell A (arrowTwoCell X)

end SSet
