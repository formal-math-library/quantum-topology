/-
Transformations whose components are companions, and the equivalences of inverse ones.
-/
import Canon.Lemmas.Bicategory.Companions.Squares
import Canon.Lemmas.Bicategory.Companions.Coherence
import Canon.CategoryTheory.Bicategory.Transformation

/-!
# Natural families of squares

A natural family of squares between two pseudofunctors into a bicategory with companions has a
tight morphism at every object and a square at every 1-morphism.  It is a strong transformation
whose components are companions.  Two inverse natural families are an adjoint equivalence: the
unit and the counit are canonical, so their modification laws follow from those of squares and
the triangle identity from the uniqueness of canonical 2-morphisms.

## Main definitions

* `CategoryTheory.Bicategory.Companions.Natural`: natural families, with `Natural.toStrongTrans`.
* `CategoryTheory.Bicategory.Companions.NaturalEquiv`: inverse families, with
  `NaturalEquiv.toEquivalence`.
-/

universe t s w v u w' v' u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.Companions

variable {B : Type u} [Bicategory.{w, v} B] (K : Companions.{t, s} B) {C : Type u'}
  [Bicategory.{w', v'} C]

/-- A natural family of squares from `F` to `G`. -/
structure Natural (F G : C ⥤ᵖ B) where
  /-- The tight morphism at an object. -/
  app (X : C) : K.Tight (F.obj X) (G.obj X)
  /-- The core of the square at a 1-morphism. -/
  core {X Y : C} (f : X ⟶ Y) : K.Core (F.map f) (G.map f)
  isOver {X Y : C} (f : X ⟶ Y) : K.IsOver (app X) (app Y) (core f)
  naturality₂ {X Y : C} {f g : X ⟶ Y} (η : f ⟶ g) :
    F.map₂ η ▷ K.companion (app Y) ≫ (K.cell _ _ (core g) (isOver g)).hom =
      (K.cell _ _ (core f) (isOver f)).hom ≫ K.companion (app X) ◁ G.map₂ η
  naturality_id (X : C) :
    (K.cell _ _ (core (𝟙 X)) (isOver (𝟙 X))).hom ≫ K.companion (app X) ◁ (G.mapId X).hom =
      (F.mapId X).hom ▷ K.companion (app X) ≫ (λ_ (K.companion (app X))).hom ≫
        (ρ_ (K.companion (app X))).inv
  naturality_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (K.cell _ _ (core (f ≫ g)) (isOver (f ≫ g))).hom ≫
        K.companion (app X) ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ K.companion (app Z) ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (K.cell _ _ (core g) (isOver g)).hom ≫ (α_ _ _ _).inv ≫
        (K.cell _ _ (core f) (isOver f)).hom ▷ G.map g ≫ (α_ _ _ _).hom

variable {K} {F G : C ⥤ᵖ B}

/-- The identity law of a family of squares, from an equation of cores. -/
theorem cell_comm_id {X : C} {φ : K.Tight (F.obj X) (G.obj X)}
    {p : K.Core (F.map (𝟙 X)) (G.map (𝟙 X))} {c : K.Core (F.map (𝟙 X)) (𝟙 (F.obj X))}
    {c' : K.Core (G.map (𝟙 X)) (𝟙 (G.obj X))} (hp : K.IsOver φ φ p)
    (hc : K.IsTwoCell (F.mapId X) c) (hc' : K.IsTwoCell (G.mapId X) c')
    (h : K.transCore p c' = K.transCore c (K.unitCore _ _ φ)) :
    (K.cell φ φ p hp).hom ≫ K.companion φ ◁ (G.mapId X).hom =
      (F.mapId X).hom ▷ K.companion φ ≫ (λ_ (K.companion φ)).hom ≫
        (ρ_ (K.companion φ)).inv := by
  rw [IsTwoCell.comm hc hc' hp (K.isOver_unitCore φ) h, K.cell_unitCore]

/-- The composition law of a family of squares, from an equation of cores. -/
theorem cell_comm_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) {φ : K.Tight (F.obj X) (G.obj X)}
    {ψ : K.Tight (F.obj Y) (G.obj Y)} {χ : K.Tight (F.obj Z) (G.obj Z)}
    {p : K.Core (F.map (f ≫ g)) (G.map (f ≫ g))} {q : K.Core (F.map f) (G.map f)}
    {r : K.Core (F.map g) (G.map g)} {c : K.Core (F.map (f ≫ g)) (F.map f ≫ F.map g)}
    {c' : K.Core (G.map (f ≫ g)) (G.map f ≫ G.map g)} (hp : K.IsOver φ χ p)
    (hq : K.IsOver φ ψ q) (hr : K.IsOver ψ χ r) (hc : K.IsTwoCell (F.mapComp f g) c)
    (hc' : K.IsTwoCell (G.mapComp f g) c')
    (h : K.transCore p c' = K.transCore c (K.glueCore q r)) :
    (K.cell φ χ p hp).hom ≫ K.companion φ ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ K.companion χ ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (K.cell ψ χ r hr).hom ≫ (α_ _ _ _).inv ≫
        (K.cell φ ψ q hq).hom ▷ G.map g ≫ (α_ _ _ _).hom := by
  rw [IsTwoCell.comm hc hc' hp (K.isOver_glueCore hq hr) h, K.cell_glueCore]

namespace Natural

variable (α : K.Natural F G)

/-- The strong transformation of a natural family of squares. -/
def toStrongTrans : F ⟶ G where
  app X := K.companion (α.app X)
  naturality f := K.cell _ _ (α.core f) (α.isOver f)
  naturality_naturality η := α.naturality₂ η
  naturality_id X := α.naturality_id X
  naturality_comp f g := α.naturality_comp f g

/-- The square at a 1-morphism is canonical if the square at an isomorphic 1-morphism is. -/
theorem isCanonical_of_iso {X Y : C} {f f' : X ⟶ Y} (e : f ≅ f') [mf : K.Marked (F.map f)]
    [mf' : K.Marked (F.map f')] [mg : K.Marked (G.map f)] [mg' : K.Marked (G.map f')]
    [hF : K.IsCanonical (F.map₂ e.hom)] [hG : K.IsCanonical (G.map₂ e.inv)]
    [hcell : K.IsCanonical (K.cell _ _ (α.core f') (α.isOver f')).hom] :
    K.IsCanonical (K.cell _ _ (α.core f) (α.isOver f)).hom := by
  have h : (K.cell _ _ (α.core f) (α.isOver f)).hom =
      (F.map₂ e.hom ▷ K.companion (α.app Y) ≫ (K.cell _ _ (α.core f') (α.isOver f')).hom) ≫
        K.companion (α.app X) ◁ G.map₂ e.inv := by
    rw [α.naturality₂, Category.assoc, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp,
      e.hom_inv_id, PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id]
  rw [h]
  infer_instance

end Natural

variable (K) in
/-- Two inverse natural families of squares. -/
structure NaturalEquiv (F G : C ⥤ᵖ B) where
  /-- The family in one direction. -/
  hom : K.Natural F G
  /-- The family in the other direction. -/
  inv : K.Natural G F
  hom_inv_app (X : C) : K.trans (hom.app X) (inv.app X) = K.refl (F.obj X)
  inv_hom_app (X : C) : K.trans (inv.app X) (hom.app X) = K.refl (G.obj X)
  hom_inv_core {X Y : C} (f : X ⟶ Y) :
    K.transCore (hom.core f) (inv.core f) = K.idCore (F.map f)
  inv_hom_core {X Y : C} (f : X ⟶ Y) :
    K.transCore (inv.core f) (hom.core f) = K.idCore (G.map f)

variable (K) in
/-- The comparison of the companions of two inverse tight morphisms with the identity. -/
def cancelIso {a b : B} {φ : K.Tight a b} {ψ : K.Tight b a} (h : K.trans φ ψ = K.refl a) :
    K.companion φ ≫ K.companion ψ ≅ 𝟙 a :=
  K.compIso φ ψ ≪≫ eqToIso (congrArg K.companion h) ≪≫ (K.unitIso a).symm

/-- The comparison of inverse companions with the identity is canonical. -/
instance isCanonical_cancelIso {a b : B} {φ : K.Tight a b} {ψ : K.Tight b a}
    (h : K.trans φ ψ = K.refl a) : K.IsCanonical (K.cancelIso h).hom := by
  refine ⟨⟨h, ?_⟩⟩
  simp [cancelIso, iso_comp, iso_companion, iso_id]
  rfl

namespace NaturalEquiv

variable (e : K.NaturalEquiv F G)

/-- The adjoint equivalence of two inverse natural families of squares. -/
def toEquivalence : Bicategory.Equivalence F G where
  hom := e.hom.toStrongTrans
  inv := e.inv.toStrongTrans
  unit := Pseudofunctor.StrongTrans.isoMk (fun X => (K.cancelIso (e.hom_inv_app X)).symm)
    fun {X Y} f => by
      have h₂ := (K.isSquare_cell (e.hom.isOver f)).paste (K.isSquare_cell (e.inv.isOver f))
      replace h₂ := h₂.congr (e.hom_inv_core f)
      have h := (K.isSquare_idNat (F.map f)).modification h₂
        (K.cancelIso (e.hom_inv_app X)).inv (K.cancelIso (e.hom_inv_app Y)).inv
      simp [pasteNat, idNat] at h
      exact h.trans (Category.assoc _ _ _).symm
  counit := Pseudofunctor.StrongTrans.isoMk (fun X => K.cancelIso (e.inv_hom_app X))
    fun {X Y} f => by
      have h₂ := (K.isSquare_cell (e.inv.isOver f)).paste (K.isSquare_cell (e.hom.isOver f))
      replace h₂ := h₂.congr (e.inv_hom_core f)
      have h := h₂.modification (K.isSquare_idNat (G.map f))
        (K.cancelIso (e.inv_hom_app X)).hom (K.cancelIso (e.inv_hom_app Y)).hom
      simp [pasteNat, idNat] at h
      refine h.trans ?_
      repeat erw [Category.assoc]
      rfl
  left_triangle := by
    ext X
    have h := IsCanonical.eq (K := K)
      (leftZigzagIso (K.cancelIso (e.hom_inv_app X)).symm (K.cancelIso (e.inv_hom_app X))).hom
      (λ_ (K.companion (e.hom.app X)) ≪≫ (ρ_ (K.companion (e.hom.app X))).symm).hom
    simp [bicategoricalIsoComp] at h ⊢
    exact h

end NaturalEquiv

end CategoryTheory.Bicategory.Companions
