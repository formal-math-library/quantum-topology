import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.FirstRow
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.ValuePoints
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# The families of values of a functor of two variables

Let `Φ` be a normal pseudofunctor of two variables, an object of a bicategory `B` and an object of a
category `C`.  The family of the values of a simplex of a row of `B` has at a vertex of the simplex
the diagram of the values at the object there.  If the 1-cells of the values lie over a functor on
`C`, then so does the family.

## Main results

* `ComparisonTheorems.TCPresentation.curry_valueFamily_evalVertex`: the values at vertices.
* `ComparisonTheorems.TCPresentation.curry_valueFamily_comp`: the projection to the base.
-/

universe u v w v' w₁ v₁ u₁

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet InfinityCat
open HigherCat (toZero)
open CartesianMonoidalCategory (fst snd lift)
open Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type v} [Bicategory.{w, v'} D]

section

variable {C : Type u} [Category.{0} C] (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D)
  {b l : SimplexCategory} {T : SSet.{u}}

/-- The values of a simplex of a row at a vertex. -/
theorem comap_valueFamily (X : Diagram (SSet.stdSimplex.{u}.obj b) (Chains B l)) (Q : T ⟶ nerve C)
    (v : (SSet.stdSimplex.{u}.obj b) _⦋0⦌) :
    (valueFamily Φ X Q).comap (lift (SSet.const v) (𝟙 T)) =
      Chains.constDiagram l (valuesAt Φ Q (X.obj v).as).as := by
  refine Eq.trans ?_ (valueDiagram_const Φ (X.obj v).as Q)
  exact congrArg (valueDiagram Φ · Q) (comap_const X v)

end

variable {C : Type (max v w v')} [Category.{0} C]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) {b : SimplexCategory}
  {l : Fin 1 → SimplexCategory} {T : SSet.{max v w v'}}
  (X : Diagram (SSet.stdSimplex.{max v w v'}.obj b) (Chains B (l 0))) (Q : T ⟶ nerve C)

/-- The value at a vertex of the family of values of a simplex of a row. -/
theorem curry_valueFamily_evalVertex (v : (SSet.stdSimplex.{max v w v'}.obj b) _⦋0⦌) :
    MonoidalClosed.curry (valueFamily Φ X Q).toHom ≫ evalVertex _ v =
      ((valuesAt Φ Q (X.obj v).as).as.toHom ≫ firstRow D) ≫ (rows D).map (toZero l).op := by
  rw [StrongArrows.comp_evalVertex, MonoidalClosed.uncurry_curry]
  exact (toHom_comap _ _).symm.trans (congrArg Diagram.toHom (comap_valueFamily Φ X Q v))

variable {E : Type (max v w v')} [Category.{0} E] (P : Pseudofunctor D (LocallyDiscrete E))

/-- A diagram of chains lies over a map to the nerve of a category if its 1-cells do. -/
theorem toHom_comp_rowsProj {K : SSet.{max v w v'}} (Y : Diagram K (Chains D (l 0)))
    {G : K ⟶ nerve E} (h : ∀ {s t : K _⦋0⦌} (e : Edge s t),
      ComposableArrows.mk₁ (baseMap P ((Y.map e).obj 0)) = G.app _ e.edge) :
    Y.toHom ≫ (rowsProj P).app (op l) = G := by
  have key (e : K _⦋1⦌) : (Y.toHom ≫ (rowsProj P).app (op l)).app _ e = G.app _ e :=
    (congrArg (((rowsProj P).app (op l)).app _) (toHom_app_edge Y (.mk' e))).trans
      ((rowsProj_app_cellEdge _ _ _).trans (h (.mk' e)))
  refine nerve.hom_ext_of_edges (fun v => ?_) key
  rw [← SSet.δ_comp_σ_self_apply (0 : Fin 1) v]
  exact (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ (key _)).trans
    (SSet.δ_naturality_apply _ _ _).symm)

variable {Φ P}

/-- The family of values of a simplex of a row lies over a functor if the values do. -/
theorem curry_valueFamily_comp {G : C ⥤ E} (h : ∀ {x y : B} (f : x ⟶ y) {p q : C} (u : p ⟶ q),
      ComposableArrows.mk₁ (baseMap P ((valueMap Φ x y u).obj f)) = .mk₁ (G.map u)) :
    MonoidalClosed.curry (valueFamily Φ X Q).toHom ≫ (ihom _).map ((rowsProj P).app (op l)) =
      (Q ≫ nerveMap G) ≫ MonoidalClosed.curry (snd _ _) := by
  refine (MonoidalClosed.curry_natural_right _ _).symm.trans
    (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
  refine Eq.trans (toHom_comp_rowsProj P _ fun e => (h _ _).trans ?_)
    (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm
  have key {s t : (nerve C) _⦋0⦌} (e : Edge s t) :
      ComposableArrows.mk₁ (G.map (nerve.homEquiv e)) = (nerveMap G).app _ e.edge := by
    obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    rw [nerve.homEquiv_edgeMk]
    exact (nerveMap_app_mk₁ G f).symm
  exact key (e.map (snd _ _ ≫ Q))

end ComparisonTheorems.TCPresentation
