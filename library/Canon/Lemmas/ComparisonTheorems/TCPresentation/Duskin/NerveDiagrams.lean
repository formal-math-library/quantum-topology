/-
Diagrams of the shape of the nerve of a category in a bicategory.
-/
import Canon.Lemmas.Links3.HigherCategory.DuskinNerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Diagrams of the shape of the nerve of a category

The diagrams of the shape of the nerve of a category `C` in a bicategory are the strictly unitary
pseudofunctors from `C`.

* `ComparisonTheorems.TCPresentation.nerveDiagram`: the diagram of a pseudofunctor.
* `ComparisonTheorems.TCPresentation.nerveDiagram_surjective`: every diagram is that of a pseudofunctor.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {C : Type u} [Category.{u} C] {B : Type v} [Bicategory.{w, w'} B]

section

variable (F : StrictlyUnitaryPseudofunctor (LocallyDiscrete C) B)

/-- The 2-cell of a strictly unitary pseudofunctor for an identity and an arrow is a left unitor. -/
private theorem mapComp'_inv_of_eq_id_left {x y : LocallyDiscrete C} {f : x ⟶ x} (g : x ⟶ y)
    (hf : f = 𝟙 x) (e : f ≫ g = g) (h : F.map f ≫ F.map g = 𝟙 _ ≫ F.map g) :
    (F.mapComp' f g g e).inv = eqToHom h ≫ (λ_ (F.map g)).hom := by
  subst hf
  rw [F.mapComp'_id_comp_inv, F.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight]

/-- The 2-cell of a strictly unitary pseudofunctor for an arrow and an identity is a right
unitor. -/
private theorem mapComp'_inv_of_eq_id_right {x y : LocallyDiscrete C} {f : y ⟶ y} (g : x ⟶ y)
    (hf : f = 𝟙 y) (e : g ≫ f = g) (h : F.map g ≫ F.map f = F.map g ≫ 𝟙 _) :
    (F.mapComp' g f g e).inv = eqToHom h ≫ (ρ_ (F.map g)).hom := by
  subst hf
  rw [F.mapComp'_comp_id_inv, F.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom]

/-- The diagram of the shape of the nerve of a category that a strictly unitary pseudofunctor
gives, with its own 2-cells on the triangles. -/
def nerveDiagram : Diagram (nerve C) B where
  obj x := F.obj ⟨nerveEquiv x⟩
  map e := F.map (nerve.homEquiv e).toLoc
  comp {_ _ _ e f g} t := (F.mapComp' (nerve.homEquiv e).toLoc (nerve.homEquiv f).toLoc
    (nerve.homEquiv g).toLoc (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t))).symm
  map_id x := (congrArg (fun f => F.map f.toLoc) (nerve.homEquiv_id x)).trans (F.map_id _)
  comp_idComp e := mapComp'_inv_of_eq_id_left F _ (congrArg Quiver.Hom.toLoc (nerve.homEquiv_id _))
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp (.idComp e))) _
  comp_compId e := mapComp'_inv_of_eq_id_right F _ (congrArg Quiver.Hom.toLoc (nerve.homEquiv_id _))
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp (.compId e))) _
  comp_assoc t₀ t₁ _ t₃ _ _ _ _ _ := F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv _ _ _ _ _ _
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t₃))
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t₀))
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t₁))

end

/-- The triangle of the nerve on two arrows. -/
private def triangle {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk (f ≫ g)) :=
  .mk (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g)

section

variable {K : SSet.{u}} (X : Diagram K B)

/-- The 2-cell on a triangle that is degenerate at its first edge is a left unitor. -/
private theorem comp_inv_of_eq_idComp {x y : K _⦋0⦌} {i : Edge x x} {e e' : Edge x y}
    (t : Edge.CompStruct i e e') (hi : i = .id x) (he : e' = e) (ht : t.simplex = K.σ 0 e.edge)
    (h : X.map i ≫ X.map e = 𝟙 _ ≫ X.map e) :
    (X.comp t).inv ≫ eqToHom h ≫ (λ_ (X.map e)).hom = eqToHom (congrArg X.map he) := by
  subst he
  rw [← X.comp_of_eq_idComp t hi ht h, Iso.inv_hom_id, eqToHom_refl]

/-- The 2-cell on a triangle that is degenerate at its second edge is a right unitor. -/
private theorem comp_inv_of_eq_compId {x y : K _⦋0⦌} {i : Edge y y} {e e' : Edge x y}
    (t : Edge.CompStruct e i e') (hi : i = .id y) (he : e' = e) (ht : t.simplex = K.σ 1 e.edge)
    (h : X.map e ≫ X.map i = X.map e ≫ 𝟙 _) :
    (X.comp t).inv ≫ eqToHom h ≫ (ρ_ (X.map e)).hom = eqToHom (congrArg X.map he) := by
  subst he
  rw [← X.comp_of_eq_compId t hi ht h, Iso.inv_hom_id, eqToHom_refl]

/-- The 2-cells on the faces of a tetrahedron compose to the identity. -/
private theorem comp_inv_assoc {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d}
    {ac : Edge a c} {bd : Edge b d} {ad ad' : Edge a d} (t₀ : Edge.CompStruct bc cd bd)
    (t₁ : Edge.CompStruct ac cd ad) (t₂ : Edge.CompStruct ab bd ad') (t₃ : Edge.CompStruct ab bc ac)
    (h : ad = ad') (s : K _⦋3⦌) (h₀ : K.δ 0 s = t₀.simplex) (h₁ : K.δ 1 s = t₁.simplex)
    (h₂ : K.δ 2 s = t₂.simplex) (h₃ : K.δ 3 s = t₃.simplex) :
    (X.comp t₁).inv ≫ (X.comp t₃).inv ▷ X.map cd ≫ (α_ _ _ _).hom ≫ X.map ab ◁ (X.comp t₀).hom ≫
      (X.comp t₂).hom = eqToHom (congrArg X.map h) := by
  subst h
  rw [← X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    eqToHom_refl]

end

/-- **Every diagram of the shape of the nerve of a category is that of a pseudofunctor.** -/
theorem nerveDiagram_surjective :
    Function.Surjective (nerveDiagram (C := C) (B := B)) := by
  refine fun X => ⟨.mk'
    { obj x := X.obj (nerveEquiv.symm x.as)
      map f := X.map (nerve.edgeMk f.as)
      map_id x := (congrArg X.map (nerve.edgeMk_id x.as)).trans (X.map_id _)
      map₂ η := eqToHom (congrArg (fun f => X.map (nerve.edgeMk f)) (Discrete.eq_of_hom η))
      map₂_id _ := rfl
      map₂_comp _ _ := (eqToHom_trans _ _).symm
      mapComp f g := (X.comp (triangle f.as g.as)).symm
      map₂_whisker_left _ g h η := by
        obtain rfl : g = h := Discrete.ext (Discrete.eq_of_hom η)
        simp
      map₂_whisker_right {_ _ _ f g} η h := by
        obtain rfl : f = g := Discrete.ext (Discrete.eq_of_hom η)
        simp
      map₂_left_unitor f := (comp_inv_of_eq_idComp X _ (nerve.edgeMk_id _)
        (congrArg nerve.edgeMk (Category.id_comp f.as))
        (ComposableArrows.ext₂_of_arrow rfl rfl) _).symm
      map₂_right_unitor f := (comp_inv_of_eq_compId X _ (nerve.edgeMk_id _)
        (congrArg nerve.edgeMk (Category.comp_id f.as))
        (ComposableArrows.ext₂_of_arrow rfl rfl) _).symm
      map₂_associator f g h := (comp_inv_assoc X _ _ _ _
        (congrArg nerve.edgeMk (Category.assoc f.as g.as h.as))
        (ComposableArrows.mk₃ f.as g.as h.as)
        (ComposableArrows.ext₂_of_arrow rfl rfl) (ComposableArrows.ext₂_of_arrow rfl rfl)
        (ComposableArrows.ext₂_of_arrow rfl rfl) (ComposableArrows.ext₂_of_arrow rfl rfl)).symm },
    Diagram.ext_heq (fun x => congrArg X.obj (nerveEquiv.symm_apply_apply x))
      (fun e => X.map_heq (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply e)))
      fun {_ _ _ e f g} t => ?_⟩
  have h {x y : (nerve C) _⦋0⦌} (e : Edge x y) : (nerve.edgeMk (nerve.homEquiv e)).edge = e.edge :=
    congrArg Edge.edge (nerve.homEquiv.symm_apply_apply e)
  have key {F : StrictlyUnitaryPseudofunctor (LocallyDiscrete C) B} {x y z : LocallyDiscrete C}
      {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (e : f ≫ g = h) :
      (F.mapComp' f g h e).symm ≍ (F.mapComp f g).symm := by
    subst e
    rw [F.mapComp'_eq_mapComp]
  exact (key _).trans (X.comp_heq (ComposableArrows.ext₂_of_arrow
    (ComposableArrows.arrowEquiv.symm.injective
      ((h e).trans (t.d₂.symm.trans (nerve.δ₂_two t.simplex))))
    (ComposableArrows.arrowEquiv.symm.injective
      ((h f).trans (t.d₀.symm.trans (nerve.δ₂_zero t.simplex))))))

end ComparisonTheorems.TCPresentation
