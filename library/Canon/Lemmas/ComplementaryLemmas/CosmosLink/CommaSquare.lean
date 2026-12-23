import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension
import Canon.Lemmas.ComplementaryLemmas.CosmosLink.Arrows
import Canon.Lemmas.ComplementaryLemmas.CosmosLink.Cells

/-!
# Comma ∞-categories in the homotopy 2-category

In a quasi-categorically enriched category with an object of arrows of `A`, the comma ∞-category of
two morphisms to `A` is their comma object in the homotopy 2-category, in the weak sense: 2-cells
into it exist but are not unique.

## Main results

* `ComplementaryLemmas.CosmosLink.genericCell`: the 2-cell of an object of arrows.
* `ComplementaryLemmas.CosmosLink.isWeakCommaSquare_of_isComma`: comma ∞-categories are weak comma objects.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory SSet
  Opposite Bicategory InfinityCosmos
open InfinityCat (arrowEnd ihomEdge exists_ihomEdge_eq)

noncomputable section

namespace ComplementaryLemmas.CosmosLink

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- An object of the simplicial category, as an object of the homotopy 2-category. -/
abbrev two (X : C) : Two C := X

/-- A morphism of the simplicial category, as a 1-cell. -/
abbrev one {X Y : C} (f : X ⟶ Y) : two X ⟶ two Y := f

variable {A : C} (P : ArrowObject A)

/-- The generic edge of an object of arrows. -/
def genericEdge : Edge (homEquiv' P.obj A P.dom) (homEquiv' P.obj A P.cod) :=
  Edge.mk (yonedaEquiv P.counit)
    (by
      rw [ArrowObject.dom, ArrowObject.ev, Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg (P.counit.app _) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    (by
      rw [ArrowObject.cod, ArrowObject.ev, Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg (P.counit.app _) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- The generic 2-cell between the domain and the codomain functor of an object of arrows. -/
def genericCell : one P.dom ⟶ one P.cod := cell (genericEdge P)

/-- The ends of the edges of a functor space are given by the ends of arrows. -/
theorem comparison_arrowEnd (X : C) (i : Fin 2) :
    cotensorComparison SSet P.counit X ≫ arrowEnd _ i = eHomWhiskerLeft SSet X (P.ev i) := by
  have h : eHomEquiv SSet (P.ev i) = SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ P.counit :=
    (sHom P.obj A).unitHomEquiv.injective ((homEquiv' P.obj A).apply_symm_apply _)
  rw [cotensorComparison, InfinityCat.curry_arrowEnd, eHomWhiskerLeft, h]
  rfl

/-- The edge of the functor space that a morphism to the object of arrows represents. -/
theorem ihomEdge_comparison {X : C} (x : X ⟶ P.obj) :
    ihomEdge ((cotensorComparison SSet P.counit X).app _ (homEquiv' X P.obj x)) =
      (eHomWhiskerRight SSet x A).app _ (genericEdge P).edge := by
  rw [InfinityCat.ihomEdge_app, cotensorComparison, MonoidalClosed.uncurry_curry]
  have h : SSet.const (homEquiv' X P.obj x) = eHomEquiv SSet x :=
    (sHom X P.obj).unitHomEquiv.injective
      (InfinityCat.const_app_zero (X := 𝟙_ SSet.{v}) _ PUnit.unit)
  exact congrArg (fun t => (eComp SSet X P.obj A).app _ (t, (genericEdge P).edge))
    (congrArg (fun t => t.app (op ⦋1⦌) PUnit.unit) h)

/-- The functor spaces of a comma ∞-category are pullbacks of those of edges along their ends. -/
theorem isPullback_commaEnds {B D E : C} {f : B ⟶ A} {g : D ⟶ A} {φ : E ⟶ P.obj} {q₁ : E ⟶ D}
    {q₀ : E ⟶ B} (h : IsComma P f g φ q₁ q₀) (X : C) :
    IsPullback (eHomWhiskerLeft SSet X φ ≫ cotensorComparison SSet P.counit X)
      (CartesianMonoidalCategory.lift (eHomWhiskerLeft SSet X q₁) (eHomWhiskerLeft SSet X q₀))
      (CartesianMonoidalCategory.lift (arrowEnd _ 1) (arrowEnd _ 0))
      (eHomWhiskerLeft SSet X g ⊗ₘ eHomWhiskerLeft SSet X f) := by
  have := P.isIso_comparison X
  have sq : IsPullback (cotensorComparison SSet P.counit X)
      (CartesianMonoidalCategory.lift (eHomWhiskerLeft SSet X P.cod) (eHomWhiskerLeft SSet X P.dom))
      (CartesianMonoidalCategory.lift (arrowEnd _ 1) (arrowEnd _ 0)) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [comp_lift, comparison_arrowEnd, comparison_arrowEnd, Category.comp_id]⟩
  simpa using (h X).paste_horiz sq

/-- The edge of the functor space that a 1-cell to the object of arrows is. -/
def representedEdge {X : Two C} (x : X ⟶ two P.obj) :
    Edge (vertex (x ≫ one P.dom)) (vertex (x ≫ one P.cod)) :=
  preEdge x (genericEdge P)

/-- The image of a 1-cell in the simplicial set of edges of the functor space is its edge. -/
theorem ihomEdge_comparison_comp {X : Two C} {E : C} (φ : E ⟶ P.obj) (u : X ⟶ two E) :
    ihomEdge ((eHomWhiskerLeft SSet (base X) φ ≫ cotensorComparison SSet P.counit (base X)).app _
      (vertex u)) = (representedEdge P (u ≫ one φ)).edge :=
  (congrArg (fun t => ihomEdge ((cotensorComparison SSet P.counit (base X)).app _ t))
    (postcomp_vertex u (one φ))).trans (ihomEdge_comparison P _)

section Whisker

variable {X : Two C} {E B D : C} {f : B ⟶ A} {g : D ⟶ A} {φ : E ⟶ P.obj} {q₁ : E ⟶ D} {q₀ : E ⟶ B}
  (h₀ : one q₀ ≫ one f = one φ ≫ one P.dom) (h₁ : one φ ≫ one P.cod = one q₁ ≫ one g)

/-- The 2-cell of a square over the generic one, restricted to a 1-cell, is named by the edge that
this 1-cell is. -/
theorem whiskerLeft_commaCell (u : X ⟶ two E)
    (e : Edge (vertex ((u ≫ one q₀) ≫ one f)) (vertex ((u ≫ one q₁) ≫ one g)))
    (he : e.edge = (representedEdge P (u ≫ one φ)).edge) :
    (α_ u (one q₀) (one f)).hom ≫ u ◁ (eqToHom h₀ ≫ one φ ◁ genericCell P ≫ eqToHom h₁) ≫
      (α_ u (one q₁) (one g)).inv = cell e := by
  have hφ : (u ≫ one φ) ◁ genericCell P = cell (representedEdge P (u ≫ one φ)) :=
    whiskerLeft_cell _ _
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, comp_whiskerLeft_symm, hφ]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact eqToHom_cell_eqToHom _ _ he.symm _ _

end Whisker

variable [IsQuasicategoricallyEnriched C]

/-- **Comma ∞-categories have the weak universal property of comma objects** in the homotopy
2-category. -/
theorem isWeakCommaSquare_of_isComma {B D E : C} {f : B ⟶ A} {g : D ⟶ A} {φ : E ⟶ P.obj}
    {q₁ : E ⟶ D} {q₀ : E ⟶ B} (h : IsComma P f g φ q₁ q₀)
    (h₀ : one q₀ ≫ one f = one φ ≫ one P.dom) (h₁ : one φ ≫ one P.cod = one q₁ ≫ one g) :
    IsWeakCommaSquare (eqToHom h₀ ≫ one φ ◁ genericCell P ≫ eqToHom h₁) where
  lift X s s' ψ := by
    obtain ⟨e, rfl⟩ := exists_cell_eq ψ
    obtain ⟨v, hv⟩ := exists_ihomEdge_eq e.edge
    have sq := isPullback_commaEnds P h (base X)
    obtain ⟨a, ha, hb⟩ := InfinityCat.exists_app_of_isPullback sq v (vertex s', vertex s)
      (Prod.ext
        ((InfinityCat.ihomEdge_δ_zero_eq v).symm.trans (((congrArg _ hv).trans e.tgt_eq).trans
          (postcomp_vertex s' (one g)).symm))
        ((InfinityCat.ihomEdge_δ_one_eq v).symm.trans (((congrArg _ hv).trans e.src_eq).trans
          (postcomp_vertex s (one f)).symm)))
    obtain ⟨u, rfl⟩ := (homEquiv' (base X) E).surjective a
    have hs : (show X ⟶ two E from u) ≫ one q₀ = s := (homEquiv' (base X) B).injective
      ((postcomp_vertex (show X ⟶ two E from u) (one q₀)).symm.trans (congrArg Prod.snd hb))
    have hs' : (show X ⟶ two E from u) ≫ one q₁ = s' := (homEquiv' (base X) D).injective
      ((postcomp_vertex (show X ⟶ two E from u) (one q₁)).symm.trans (congrArg Prod.fst hb))
    subst hs hs'
    refine ⟨u, Iso.refl _, Iso.refl _, ?_⟩
    have := whiskerLeft_commaCell P h₀ h₁ u e
      (hv.symm.trans ((congrArg ihomEdge ha).symm.trans (ihomEdge_comparison_comp P φ u)))
    simpa using this
  lift₂ X u u' τ τ' w := by
    obtain ⟨t, rfl⟩ := exists_cell_eq τ
    obtain ⟨t', rfl⟩ := exists_cell_eq τ'
    have sq := isPullback_commaEnds P h (base X)
    have side (x : X ⟶ two E) : ∃ e : Edge (vertex ((x ≫ one q₀) ≫ one f))
        (vertex ((x ≫ one q₁) ≫ one g)), e.edge = (representedEdge P (x ≫ one φ)).edge :=
      ⟨Edge.mk (representedEdge P (x ≫ one φ)).edge
        ((representedEdge P (x ≫ one φ)).src_eq.trans (congrArg vertex (by
          rw [Strict.assoc, ← h₀, Strict.assoc])))
        ((representedEdge P (x ≫ one φ)).tgt_eq.trans (congrArg vertex (by
          rw [Strict.assoc, h₁, Strict.assoc]))), rfl⟩
    obtain ⟨top, ht⟩ := side u
    obtain ⟨bot, hb⟩ := side u'
    have hw : cell top ≫ cell (postEdge t' (one g)) = cell (postEdge t (one f)) ≫ cell bot := by
      rw [← whiskerLeft_commaCell P h₀ h₁ u top ht, ← whiskerLeft_commaCell P h₀ h₁ u' bot hb,
        ← cell_whiskerRight, ← cell_whiskerRight, reassoc_of% w]
      simp
    obtain ⟨e, he₀, he₁⟩ := exists_edge_arrowEnd top bot (postEdge t (one f)) (postEdge t' (one g))
      ((ihomEdge_comparison_comp P φ u).trans ht.symm)
      ((ihomEdge_comparison_comp P φ u').trans hb.symm) (congrArg CatEnrichedOrdinary.Hom.base hw)
    obtain ⟨a, ha, hb⟩ := InfinityCat.exists_app_of_isPullback sq e.edge (t'.edge, t.edge)
      (Prod.ext he₁ he₀)
    have hsrc : (sHom (base X) E).δ 1 a = vertex u := by
      refine InfinityCat.app_ext_of_isPullback sq ?_ ?_
      · rw [δ_naturality_apply, ha]
        exact e.src_eq
      · rw [δ_naturality_apply, hb]
        exact Prod.ext (t'.src_eq.trans (postcomp_vertex u (one q₁)).symm)
          (t.src_eq.trans (postcomp_vertex u (one q₀)).symm)
    have htgt : (sHom (base X) E).δ 0 a = vertex u' := by
      refine InfinityCat.app_ext_of_isPullback sq ?_ ?_
      · rw [δ_naturality_apply, ha]
        exact e.tgt_eq
      · rw [δ_naturality_apply, hb]
        exact Prod.ext (t'.tgt_eq.trans (postcomp_vertex u' (one q₁)).symm)
          (t.tgt_eq.trans (postcomp_vertex u' (one q₀)).symm)
    exact ⟨cell (Edge.mk a hsrc htgt),
      (cell_whiskerRight _ _).trans (congrArg cell (Edge.ext (congrArg Prod.snd hb))),
      (cell_whiskerRight _ _).trans (congrArg cell (Edge.ext (congrArg Prod.fst hb)))⟩
  conservative X u u' θ i₀ i₁ := by
    obtain ⟨e, rfl⟩ := exists_cell_eq θ
    rw [cell_whiskerRight, isIso_cell_iff] at i₀ i₁
    have := InfinityCat.quasicategory_tensorObj (sHom (base X) D) (sHom (base X) B)
    exact (isIso_cell_iff e).2 (isInvertibleEdge_of_isPullback_ends
      (isPullback_commaEnds P h (base X)) e (isInvertibleEdge_prod i₁ i₀))

end ComplementaryLemmas.CosmosLink

end
