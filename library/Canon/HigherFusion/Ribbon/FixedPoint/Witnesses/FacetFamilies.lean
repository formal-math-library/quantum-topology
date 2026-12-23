import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FrameFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.PartialDiagram

/-!
# Families over a union of facets

Compatible diagrams on the framings over the simplices of a union of facets of a simplex, for
instance a horn or the boundary, are one diagram on the framings over this union.  If they are
families of calculi, it is injectively fibrant.

## Main definition

* `Supplements.facetFramings J`: the framings over the union of the facets opposite to `J`.

## Main results

* `Supplements.exists_facetDiagram`
* `Supplements.isInjectivelyFibrant_facetDiagram`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- An operator to a simplex is in the union of the facets opposite to some vertices when it misses
one of these vertices. -/
def IsInFacets (J : Set (Fin (n + 1))) {m : ℕ} (b : Fin (m + 1) →o Fin (n + 1)) : Prop :=
  ∃ j ∈ J, j ∉ Set.range b

variable {J : Set (Fin (n + 1))}

/-- Operators in a union of facets restrict. -/
theorem IsInFacets.comp {m m' : ℕ} {b : Fin (m + 1) →o Fin (n + 1)} (hb : IsInFacets J b)
    (θ : Fin (m' + 1) →o Fin (m + 1)) : IsInFacets J (b.comp θ) :=
  hb.imp fun _ h => ⟨h.1, fun ⟨k, hk⟩ => h.2 ⟨θ k, hk⟩⟩

/-- The solid framings over a union of facets. -/
def facetFramings (J : Set (Fin (n + 1))) : Subfunctor (solidFramings ⦋n⦌) where
  obj _ := {x | IsInFacets J x.2}
  map f _ hx := hx.comp (Picture.tube f.unop).param

/-- The solid framings over a simplex of a union of facets. -/
def facetFramings.over {p : SimplexCategory} (b : p ⟶ ⦋n⦌) (hb : IsInFacets J b.toOrderHom) :
    solidFramings p ⟶ (facetFramings J).toFunctor where
  app _ := ↾fun x => ⟨(x.1, b.toOrderHom.comp x.2), hb.comp x.2⟩

/-- The framings over the simplices of a union of facets cover it. -/
theorem facetFramings.exists_over_eq (K : PictureCellᵒᵖ) (x : (facetFramings J).toFunctor.obj K) :
    ∃ (p : SimplexCategory) (b : p ⟶ ⦋n⦌) (hb : IsInFacets J b.toOrderHom) (y : _),
      (over b hb).app K y = x :=
  ⟨⦋K.unop.cell.dim⦌, SimplexCategory.Hom.mk x.1.2, x.2, (x.1.1, OrderHom.id), rfl⟩

/-- **Compatible diagrams over the simplices of a union of facets glue.** -/
theorem exists_facetDiagram {T : Type*} [Category* T]
    (a : ∀ {p : SimplexCategory} (b : p ⟶ ⦋n⦌), IsInFacets J b.toOrderHom →
      (solidFramings p).Elements ⥤ T)
    (ha : ∀ {p q : SimplexCategory} (θ : p ⟶ q) (b : q ⟶ ⦋n⦌) (hb : IsInFacets J b.toOrderHom),
      a (θ ≫ b) (hb.comp θ.toOrderHom) = CategoryOfElements.map (solidFramings.map θ) ⋙ a b hb) :
    ∃ G : (facetFramings J).toFunctor.Elements ⥤ T, ∀ {p : SimplexCategory} (b : p ⟶ ⦋n⦌)
      (hb : IsInFacets J b.toOrderHom),
        CategoryOfElements.map (facetFramings.over b hb) ⋙ G = a b hb := by
  let I : Type := Σ p : SimplexCategory, {b : p ⟶ ⦋n⦌ // IsInFacets J b.toOrderHom}
  obtain ⟨G, hG⟩ := exists_glued (Q := (facetFramings J).toFunctor) (I := I)
    (S := fun k => solidFramings k.1) (ξ := fun k => facetFramings.over k.2.1 k.2.2)
    (a := fun k => a k.2.1 k.2.2)
    (e := fun K x => ⟨⦋K.unop.cell.dim⦌, ⟨SimplexCategory.Hom.mk x.1.2, x.2⟩⟩)
    (u := fun K x => (x.1.1, OrderHom.id)) (fun K x => rfl)
    (fun k K s x hx => by
      obtain ⟨p, b, hb⟩ := k
      obtain ⟨h, σ⟩ := s
      subst hx
      let θ : ⦋K.unop.cell.dim⦌ ⟶ p := SimplexCategory.Hom.mk σ
      exact ⟨solidFramings.map θ, rfl, ha θ b hb⟩)
  exact ⟨G, fun {p} b hb => hG ⟨p, b, hb⟩⟩

/-- Diagrams over a union of facets are equal when they are over its simplices. -/
theorem ext_facetDiagram {T : Type*} [Category* T]
    {G G' : (facetFramings J).toFunctor.Elements ⥤ T}
    (h : ∀ {p : SimplexCategory} (b : p ⟶ ⦋n⦌) (hb : IsInFacets J b.toOrderHom),
      CategoryOfElements.map (facetFramings.over b hb) ⋙ G =
        CategoryOfElements.map (facetFramings.over b hb) ⋙ G') : G = G' :=
  ext_glued (I := Σ p : SimplexCategory, {b : p ⟶ ⦋n⦌ // IsInFacets J b.toOrderHom})
    (S := fun k => solidFramings k.1) (ξ := fun k => facetFramings.over k.2.1 k.2.2)
    (fun K x => let ⟨p, b, hb, y, hy⟩ := facetFramings.exists_over_eq K x; ⟨⟨p, b, hb⟩, y, hy⟩)
    fun k => h k.2.1 k.2.2

/-- A facet inclusion has a left inverse. -/
theorem exists_δ_comp_eq_id (j : Fin (n + 2)) :
    ∃ s : ⦋n + 1⦌ ⟶ ⦋n⦌, SimplexCategory.δ j ≫ s = 𝟙 _ := by
  obtain ⟨k, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
  · exact ⟨SimplexCategory.σ k, SimplexCategory.δ_comp_σ_self⟩
  · exact ⟨SimplexCategory.σ (Fin.last n), SimplexCategory.δ_comp_σ_succ⟩

section Diagram

variable {G : (facetFramings J).toFunctor.Elements ⥤ SSet.{0}}

/-- A diagram over a union of facets that consists of families of calculi is locally constant. -/
theorem isLocallyConstant_facetDiagram
    (hG : ∀ (p : SimplexCategory) (b : p ⟶ ⦋n⦌) (hb : IsInFacets J b.toOrderHom),
      IsCalculusFamily (CategoryOfElements.map (facetFramings.over b hb) ⋙ G)) :
    IsLocallyConstant G :=
  isLocallyConstant_of_cover fun K x => ⟨⦋K.unop.cell.dim⦌,
    facetFramings.over (SimplexCategory.Hom.mk x.1.2) x.2, (x.1.1, OrderHom.id), rfl, hG _ _ _⟩

/-- A diagram over a union of facets that consists of families of calculi is injectively
fibrant. -/
theorem isInjectivelyFibrant_facetDiagram
    (hG : ∀ (p : SimplexCategory) (b : p ⟶ ⦋n⦌) (hb : IsInFacets J b.toOrderHom),
      IsCalculusFamily (CategoryOfElements.map (facetFramings.over b hb) ⋙ G)) :
    IsInjectivelyFibrant G := by
  let V (j : J) : Subfunctor (facetFramings J).toFunctor :=
    { obj K := {x | j.1 ∉ Set.range x.1.2}
      map f x hx := fun ⟨k, hk⟩ => hx ⟨_, hk⟩ }
  have := Fintype.ofFinite J
  refine isInjectivelyFibrant_of_cover V (fun K x => ?_) fun j => ?_
  · obtain ⟨j, hj, h⟩ := x.2
    exact ⟨⟨j, hj⟩, h⟩
  · obtain _ | n := n
    · have hV (x : (V j).toFunctor.Elements) : False :=
        x.2.2 ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
      exact fun A B i _ _ f => ⟨⟨fun x => (hV x).elim, fun x => (hV x).elim⟩,
        NatTrans.ext <| funext fun x => (hV x).elim⟩
    obtain ⟨s, hs⟩ := exists_δ_comp_eq_id j.1
    have hδ : IsInFacets J (SimplexCategory.δ j.1).toOrderHom :=
      ⟨j.1, j.2, fun ⟨k, hk⟩ => Fin.succAbove_ne j.1 k hk⟩
    let β : (V j).toFunctor ⟶ solidFramings ⦋n⦌ :=
      { app K := ↾fun x => (x.1.1.1, s.toOrderHom.comp x.1.1.2) }
    have key (K : PictureCellᵒᵖ) (x : (V j).toFunctor.obj K) :
        (SimplexCategory.δ j.1).toOrderHom.comp (s.toOrderHom.comp x.1.1.2) = x.1.1.2 := by
      let α : ⦋K.unop.cell.dim⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.Hom.mk x.1.1.2
      obtain ⟨θ, hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' α j.1
        fun k hk => x.2 ⟨k, hk⟩
      have h : α ≫ s ≫ SimplexCategory.δ j.1 = α := by
        rw [hθ, Category.assoc, reassoc_of% hs]
      exact congrArg SimplexCategory.Hom.toOrderHom h
    have hβ : β ≫ facetFramings.over (SimplexCategory.δ j.1) hδ = (V j).ι :=
      NatTrans.ext <| funext fun K => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (congrArg (Prod.mk x.1.1.1) (key K x))
    rw [← hβ]
    exact isInjectivelyFibrant_elements (α := β) (hG _ _ hδ).1

end Diagram

end Supplements

end
