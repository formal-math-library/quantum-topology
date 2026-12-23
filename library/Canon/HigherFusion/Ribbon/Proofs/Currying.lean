import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy

/-!
# Products with discrete diagrams whose elements form a smaller index category

Let `j : D₀ ⥤ D` be a functor, `R` and `Q` discrete diagrams on the two categories and
`κ : Q ⟶ j ⋙ R`, such that `j` and `κ` identify the elements of `Q` with those of `R` up to
isomorphism.  Then the maps out of a product with `R` are those out of the product of the
restriction with `Q`.  For pictures `R` is the diagram of the rotations and simplices, whose
elements are the framed pictures up to the rotation isomorphisms: this turns maps on all pictures
into maps on framed pictures.

## Main definitions

* `HigherFusion.IsElementsEquivalence j κ`: the elements of `Q` are those of `R`.
* `HigherFusion.curryRestrict`: the restriction of maps out of products.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_discrete_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

variable {D₀ D : Type} [SmallCategory D₀] [SmallCategory D] (j : D₀ ⥤ D) {R : D ⥤ Type}
  {Q : D₀ ⥤ Type} (κ : Q ⟶ j ⋙ R)

/-- The elements of `Q` are, through `j` and `κ`, those of `R` up to isomorphism. -/
structure IsElementsEquivalence : Prop where
  exists_iso : ∀ (d : D) (r : R.obj d), ∃ (d₀ : D₀) (q : Q.obj d₀) (φ : j.obj d₀ ≅ d),
    R.map φ.hom (κ.app d₀ q) = r
  exists_map : ∀ (d₀ d₁ : D₀) (q : Q.obj d₀) (q' : Q.obj d₁) (g : j.obj d₀ ⟶ j.obj d₁),
    R.map g (κ.app d₀ q) = κ.app d₁ q' → ∃ g₀ : d₀ ⟶ d₁, j.map g₀ = g ∧ Q.map g₀ q = q'

/-- A discrete diagram. -/
abbrev discreteDiagram {C : Type} [SmallCategory C] (R : C ⥤ Type) : C ⥤ SSet.{0} :=
  R ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The restriction, then composition with `κ`, of a family out of a product. -/
def curryMap {X Z : D ⥤ SSet.{0}} {K : SSet.{0}}
    (φ : (X ⊗ discreteDiagram R) ⋙ tensorRight K ⟶ Z) :
    ((j ⋙ X) ⊗ discreteDiagram Q) ⋙ tensorRight K ⟶ j ⋙ Z :=
  Functor.whiskerRight ((j ⋙ X) ◁ Functor.whiskerRight κ _) (tensorRight K) ≫
    Functor.whiskerLeft j φ

/-- The value of the restricted family. -/
theorem curryMap_apply {X Z : D ⥤ SSet.{0}} {K : SSet.{0}}
    (φ : (X ⊗ discreteDiagram R) ⋙ tensorRight K ⟶ Z) (d₀ : D₀) (l : SimplexCategoryᵒᵖ)
    (x : (X.obj (j.obj d₀)).obj l) (q : Q.obj d₀) (k : K.obj l) :
    ((curryMap j κ φ).app d₀).app l ((x, q), k) =
      (φ.app (j.obj d₀)).app l ((x, κ.app d₀ q), k) :=
  rfl

/-- An element of a product with a discrete diagram and a simplicial set. -/
abbrev prodPoint {C : Type} [SmallCategory C] (X : C ⥤ SSet.{0}) (R : C ⥤ Type) (K : SSet.{0})
    {d : C} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l) (r : R.obj d) (k : K.obj l) :
    (((X ⊗ discreteDiagram R) ⋙ tensorRight K).obj d).obj l :=
  ((x, r), k)

variable {j κ}

/-- Restriction of families out of products is bijective. -/
theorem IsElementsEquivalence.bijective_curryMap (h : IsElementsEquivalence j κ)
    {X Z : D ⥤ SSet.{0}} (K : SSet.{0}) :
    Function.Bijective (curryMap j κ : ((X ⊗ discreteDiagram R) ⋙ tensorRight K ⟶ Z) → _) := by
  constructor
  · intro φ φ' e
    refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨x, r⟩, k⟩
    obtain ⟨d₀, q, f, rfl⟩ := h.exists_iso d r
    obtain ⟨x, rfl⟩ : ∃ x', (X.map f.hom).app l x' = x := ⟨(X.map f.inv).app l x, by
      rw [← NatTrans.comp_app_apply, ← X.map_comp, Iso.inv_hom_id, X.map_id]
      rfl⟩
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e d₀) l)
      (prodPoint (j ⋙ X) Q K x q k)
    have n := fun ψ : (X ⊗ discreteDiagram R) ⋙ tensorRight K ⟶ Z ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality f.hom) l)
        (prodPoint X R K x (κ.app d₀ q) k)
    exact (n φ).trans ((congrArg ((Z.map f.hom).app l) e').trans (n φ').symm)
  · intro ψ
    choose d₀ q f hf using h.exists_iso
    let v : ∀ d l, ((X.obj d).obj l × R.obj d) × K.obj l → (Z.obj d).obj l := fun d l p ↦
      (Z.map (f d p.1.2).hom).app l ((ψ.app (d₀ d p.1.2)).app l
        (((X.map (f d p.1.2).inv).app l p.1.1, q d p.1.2), p.2))
    have indep : ∀ (d : D) (l : SimplexCategoryᵒᵖ) (e₀ : D₀) (x : (X.obj (j.obj e₀)).obj l)
        (k : K.obj l) (q₀ : Q.obj e₀) (g : j.obj e₀ ⟶ d),
        (Z.map g).app l ((ψ.app e₀).app l (prodPoint (j ⋙ X) Q K x q₀ k)) =
          v d l (((X.map g).app l x, R.map g (κ.app e₀ q₀)), k) := by
      intro d l e₀ x k q₀ g
      generalize hr : R.map g (κ.app e₀ q₀) = r
      obtain ⟨g₀, hg₀, hq⟩ := h.exists_map e₀ (d₀ d r) q₀ (q d r) (g ≫ (f d r).inv) (by
        rw [Functor.map_comp_apply]
        refine (congrArg (R.map (f d r).inv) (hr.trans (hf d r).symm)).trans ?_
        rw [← Functor.map_comp_apply, Iso.hom_inv_id, Functor.map_id_apply])
      have hg : g = j.map g₀ ≫ (f d r).hom := by rw [hg₀, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality g₀) l)
        (prodPoint (j ⋙ X) Q K x q₀ k)
      change _ = (Z.map (f d r).hom).app l ((ψ.app _).app l
        (((X.map (f d r).inv).app l ((X.map g).app l x), q d r), k))
      have eX : (X.map (f d r).inv).app l ((X.map g).app l x) = (X.map (j.map g₀)).app l x := by
        rw [hg₀, X.map_comp]
        rfl
      have eZ : ∀ z, (Z.map g).app l z =
          (Z.map (f d r).hom).app l ((Z.map (j.map g₀)).app l z) := fun z ↦ by
        conv_lhs => rw [hg, Z.map_comp]
        rfl
      rw [eX, ← hq, eZ]
      exact congrArg ((Z.map (f d r).hom).app l) hn.symm
    let φ : (X ⊗ discreteDiagram R) ⋙ tensorRight K ⟶ Z :=
      { app := fun d ↦
          { app := fun l ↦ ↾fun p ↦ v d l p
            naturality := fun l l' a ↦ by
              ext ⟨⟨x, r⟩, k⟩
              change v d l' (((X.obj d).map a x, r), K.map a k) = (Z.obj d).map a
                (v d l ((x, r), k))
              refine (congrArg (fun y ↦ (Z.map (f d r).hom).app l' ((ψ.app (d₀ d r)).app l'
                (prodPoint (j ⋙ X) Q K y (q d r) (K.map a k))))
                  (NatTrans.naturality_apply (X.map (f d r).inv) a x)).trans ?_
              refine (congrArg ((Z.map (f d r).hom).app l')
                (NatTrans.naturality_apply (ψ.app (d₀ d r)) a
                  (prodPoint (j ⋙ X) Q K ((X.map (f d r).inv).app l x) (q d r) k))).trans ?_
              exact NatTrans.naturality_apply (Z.map (f d r).hom) a _ }
        naturality := fun d d' g ↦ by
          refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ ?_
          rintro ⟨⟨x, r⟩, k⟩
          change v d' l (((X.map g).app l x, R.map g r), k) = (Z.map g).app l (v d l ((x, r), k))
          change _ = (Z.map g).app l ((Z.map (f d r).hom).app l _)
          have eX : ∀ y, (X.map ((f d r).hom ≫ g)).app l ((X.map (f d r).inv).app l y) =
              (X.map g).app l y := fun y ↦ by
            rw [← NatTrans.comp_app_apply, ← X.map_comp, Iso.inv_hom_id_assoc]
          have e := indep d' l (d₀ d r) ((X.map (f d r).inv).app l x) k (q d r) ((f d r).hom ≫ g)
          rw [eX, Functor.map_comp_apply, hf, Z.map_comp] at e
          exact e.symm }
    refine ⟨φ, NatTrans.ext (funext fun e₀ ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ ?_)⟩
    rintro ⟨⟨x, q₀⟩, k⟩
    change v (j.obj e₀) l ((x, κ.app e₀ q₀), k) = (ψ.app e₀).app l (prodPoint (j ⋙ X) Q K x q₀ k)
    have := indep (j.obj e₀) l e₀ x k q₀ (𝟙 _)
    rw [Z.map_id, X.map_id, Functor.map_id_apply] at this
    exact this.symm

variable (j κ)

/-- Maps out of a product with `R` restrict to maps out of the product with `Q`. -/
def curryRestrict (X Z : D ⥤ SSet.{0}) :
    mapSpace (X ⊗ discreteDiagram R) Z ⟶ mapSpace ((j ⋙ X) ⊗ discreteDiagram Q) (j ⋙ Z) where
  app _ := ↾fun φ ↦ curryMap j κ φ
  naturality _ _ _ := rfl

variable {j κ}

/-- **Restriction along a product with a diagram inverts a map exactly when the restriction of
the map, times `Q`, is inverted.** -/
theorem isWeakEquivalence_precomp_discrete_iff (h : IsElementsEquivalence j κ)
    {X Y : D ⥤ SSet.{0}} (m : X ⟶ Y) (Z : D ⥤ SSet.{0}) :
    Canon.IsWeakEquivalence (mapSpace.precomp (m ▷ discreteDiagram R) Z) ↔
      Canon.IsWeakEquivalence
        (mapSpace.precomp (Functor.whiskerLeft j m ▷ discreteDiagram Q) (j ⋙ Z)) := by
  have hi : ∀ W : D ⥤ SSet.{0}, IsIso (curryRestrict j κ W Z) := fun W ↦ by
    have : ∀ l, IsIso ((curryRestrict j κ W Z).app l) := fun l ↦
      (isIso_iff_bijective _).2 (h.bijective_curryMap _)
    exact NatIso.isIso_of_isIso_app _
  have := hi X
  have := hi Y
  have e : mapSpace.precomp (m ▷ discreteDiagram R) Z ≫ curryRestrict j κ X Z =
      curryRestrict j κ Y Z ≫
        mapSpace.precomp (Functor.whiskerLeft j m ▷ discreteDiagram Q) (j ⋙ Z) :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [← Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso (curryRestrict j κ X Z)), e,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)]

end HigherFusion

end
