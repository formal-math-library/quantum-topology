import Canon.Lemmas.ComparisonTheorems.TCPresentation.CatDiagram
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Strings
import Canon.Published2.DuskinNerve
import Canon.TensorCat.TC.Presentation.ChainRows
import Canon.TensorCat.TC.Presentation.Rex

/-!
# Transport of diagrams of categories to families of finitely cocomplete categories

Let `A` be a diagram of categories, with a chain of functors on every edge, and let chains of
1-cells between finite families of finitely cocomplete categories be read as the functors of `A`, by
equivalences from the categories of `A` to the products of the families.  Then the 1-cells form a
diagram, whose 2-cells are determined by those of `A`.

## Main definitions

* `ComparisonTheorems.TCPresentation.CatDiagram.IsCoherent`: the coherence laws of a diagram of
  categories.
* `ComparisonTheorems.TCPresentation.ChainDiagram`: the diagrams of categories with chains of functors.
* `ComparisonTheorems.TCPresentation.ChainReading`: chains of 1-cells that are read as those functors.
* `ComparisonTheorems.TCPresentation.ChainReading.diagram`: the diagram of the 1-cells.
-/

universe a v₁ v₂ u₁ u₂ w

open CategoryTheory Simplicial SSet Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

/-- A diagram of categories is *normal* and coherent: its functors on degenerate edges are
identities, and its isomorphisms are those of a normal pseudofunctor. -/
structure CatDiagram.IsCoherent {K : SSet.{a}} (A : CatDiagram.{a, v₁, u₁} K) : Prop where
  /-- The functor of a degenerate edge is the identity. -/
  map_id (x : K _⦋0⦌) : A.map (.id x) = 𝟭 _
  /-- The isomorphism of a triangle that is degenerate at its first edge is the identity. -/
  comp_idComp {x y : K _⦋0⦌} (e : Edge x y) (p : A.obj x) :
    (A.comp (.idComp e)).hom.app p = eqToHom (by simp [map_id])
  /-- The isomorphism of a triangle that is degenerate at its second edge is the identity. -/
  comp_compId {x y : K _⦋0⦌} (e : Edge x y) (p : A.obj x) :
    (A.comp (.compId e)).hom.app p = eqToHom (by simp [map_id])
  /-- The isomorphisms on the faces of a tetrahedron are compatible. -/
  comp_assoc {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d} {ac : Edge a c}
    {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd) (t₁ : Edge.CompStruct ac cd ad)
    (t₂ : Edge.CompStruct ab bd ad) (t₃ : Edge.CompStruct ab bc ac) (s : K _⦋3⦌)
    (h₀ : K.δ 0 s = t₀.simplex) (h₁ : K.δ 1 s = t₁.simplex) (h₂ : K.δ 2 s = t₂.simplex)
    (h₃ : K.δ 3 s = t₃.simplex) (p : A.obj a) :
    (A.map cd).map ((A.comp t₃).hom.app p) ≫ (A.comp t₁).hom.app p =
      (A.comp t₀).hom.app ((A.map ab).obj p) ≫ (A.comp t₂).hom.app p

/-- Functors that are read as those of a diagram of categories: equivalences from the categories of
the diagram, and isomorphisms. -/
structure CatReading {K : SSet.{a}} (A : CatDiagram.{a, v₁, u₁} K) (T : K _⦋0⦌ → Type u₂)
    [∀ x, Category.{v₂} (T x)] (F : ∀ {x y : K _⦋0⦌}, Edge x y → (T x ⥤ T y)) where
  /-- The functor at a vertex. -/
  app (x : K _⦋0⦌) : A.obj x ⥤ T x
  /-- It is an equivalence. -/
  isEquivalence (x : K _⦋0⦌) : (app x).IsEquivalence
  /-- The isomorphism at an edge. -/
  iso {x y : K _⦋0⦌} (e : Edge x y) : app x ⋙ F e ≅ A.map e ⋙ app y

namespace CatReading

variable {K : SSet.{a}} {A : CatDiagram.{a, v₁, u₁} K} {T : K _⦋0⦌ → Type u₂}
  [∀ x, Category.{v₂} (T x)] {F : ∀ {x y : K _⦋0⦌}, Edge x y → (T x ⥤ T y)} (E : CatReading A T F)

/-- The isomorphism of a triangle that the reading determines. -/
noncomputable def comp {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) : F e ⋙ F f ≅ F g :=
  have := E.isEquivalence x
  ((Functor.whiskeringLeft _ _ (T z)).obj (E.app x)).preimageIso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (E.iso e) (F f) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (A.map e) (E.iso f) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (A.comp t) (E.app z) ≪≫
          (E.iso g).symm)

/-- The isomorphism of a triangle is compatible with the reading. -/
theorem comp_hom_app {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) (p : A.obj x) :
    (E.comp t).hom.app ((E.app x).obj p) ≫ (E.iso g).hom.app p =
      (F f).map ((E.iso e).hom.app p) ≫ (E.iso f).hom.app ((A.map e).obj p) ≫
        (E.app z).map ((A.comp t).hom.app p) := by
  have := E.isEquivalence x
  have h : (E.comp t).hom.app ((E.app x).obj p) = _ := congrArg (fun m => NatTrans.app m p)
    (((Functor.whiskeringLeft _ _ (T z)).obj (E.app x)).map_preimage
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (E.iso e) (F f) ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (A.map e) (E.iso f) ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (A.comp t) (E.app z) ≪≫
            (E.iso g).symm).hom)
  rw [h]
  simp

/-- The isomorphisms of the faces of a tetrahedron are compatible. -/
theorem comp_assoc (hA : A.IsCoherent) {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c}
    {cd : Edge c d} {ac : Edge a c} {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd)
    (t₁ : Edge.CompStruct ac cd ad) (t₂ : Edge.CompStruct ab bd ad) (t₃ : Edge.CompStruct ab bc ac)
    (s : K _⦋3⦌) (h₀ : K.δ 0 s = t₀.simplex) (h₁ : K.δ 1 s = t₁.simplex)
    (h₂ : K.δ 2 s = t₂.simplex) (h₃ : K.δ 3 s = t₃.simplex) (q : T a) :
    (F cd).map ((E.comp t₃).hom.app q) ≫ (E.comp t₁).hom.app q =
      (E.comp t₀).hom.app ((F ab).obj q) ≫ (E.comp t₂).hom.app q := by
  have := E.isEquivalence a
  suffices h : Functor.whiskerRight (E.comp t₃).hom (F cd) ≫ (E.comp t₁).hom =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (F ab) (E.comp t₀).hom ≫
        (E.comp t₂).hom by
    simpa using congrArg (fun m => NatTrans.app m q) h
  refine ((Functor.whiskeringLeft _ _ (T d)).obj (E.app a)).map_injective
    (NatTrans.ext (funext fun p => ?_))
  have e₁ := hA.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ p
  have e₂ := (E.iso cd).hom.naturality ((A.comp t₃).hom.app p)
  have e₃ := (E.comp t₀).hom.naturality ((E.iso ab).hom.app p)
  simp only [Functor.comp_obj, Functor.comp_map] at e₂ e₃
  simp only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.comp_obj, Category.id_comp]
  rw [← cancel_mono ((E.iso ad).hom.app p), Category.assoc, Category.assoc, comp_hom_app,
    comp_hom_app, ← reassoc_of% e₃, reassoc_of% (E.comp_hom_app t₀ ((A.map ab).obj p)),
    ← Functor.map_comp_assoc, comp_hom_app, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, reassoc_of% e₂, ← Functor.map_comp, e₁, Functor.map_comp]

/-- The isomorphism of a triangle that is degenerate at its first edge. -/
theorem comp_idComp (hA : A.IsCoherent) (hF : ∀ x, F (.id x) = 𝟭 (T x))
    (hE : ∀ x p, (E.iso (.id x)).hom.app p = eqToHom (by simp [hF, hA.map_id])) {x y : K _⦋0⦌}
    (e : Edge x y) (q : T x) :
    (E.comp (.idComp e)).hom.app q = eqToHom (by simp [hF]) := by
  have := E.isEquivalence x
  suffices h : (E.comp (.idComp e)).hom = eqToHom (by rw [hF]; rfl) by
    rw [h, eqToHom_app]
  refine ((Functor.whiskeringLeft _ _ (T y)).obj (E.app x)).map_injective
    (NatTrans.ext (funext fun p => ?_))
  have e₁ := E.comp_hom_app (.idComp e) p
  have e₂ := eqToHom_naturality (fun q => (E.iso e).hom.app q) (Functor.congr_obj (hA.map_id x) p)
  rw [hE, hA.comp_idComp, eqToHom_map, eqToHom_map] at e₁
  rw [← cancel_mono ((E.iso e).hom.app p)]
  simp only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, eqToHom_app]
  rw [e₁, e₂]
  simp

/-- The isomorphism of a triangle that is degenerate at its second edge. -/
theorem comp_compId (hA : A.IsCoherent) (hF : ∀ x, F (.id x) = 𝟭 (T x))
    (hE : ∀ x p, (E.iso (.id x)).hom.app p = eqToHom (by simp [hF, hA.map_id])) {x y : K _⦋0⦌}
    (e : Edge x y) (q : T x) :
    (E.comp (.compId e)).hom.app q = eqToHom (by simp [hF]) := by
  have := E.isEquivalence x
  suffices h : (E.comp (.compId e)).hom = eqToHom (by rw [hF]; rfl) by
    rw [h, eqToHom_app]
  refine ((Functor.whiskeringLeft _ _ (T y)).obj (E.app x)).map_injective
    (NatTrans.ext (funext fun p => ?_))
  have e₁ := E.comp_hom_app (.compId e) p
  rw [hE, hA.comp_compId, eqToHom_map, Functor.congr_hom (hF y)] at e₁
  rw [← cancel_mono ((E.iso e).hom.app p)]
  simp only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, eqToHom_app]
  rw [e₁]
  simp

end CatReading

set_option linter.checkUnivs false in
/-- A diagram of categories on a simplicial set `K` with a chain of functors on every edge. -/
structure ChainDiagram (K : SSet.{a}) (l : SimplexCategory) where
  /-- The category at a vertex. -/
  obj (x : K _⦋0⦌) : Type u₁
  /-- The category structure. -/
  [category (x : K _⦋0⦌) : Category.{v₁} (obj x)]
  /-- The chain of functors of an edge. -/
  map {x y : K _⦋0⦌} (e : Edge x y) : Fin (l.len + 1) ⥤ (obj x ⥤ obj y)
  /-- The isomorphisms of a triangle. -/
  comp {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g)
    (i : Fin (l.len + 1)) : (map e).obj i ⋙ (map f).obj i ≅ (map g).obj i
  /-- The isomorphisms of a triangle are compatible with the transformations of the chains. -/
  comp_naturality {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) {i j : Fin (l.len + 1)} (u : i ⟶ j) (p : obj x) :
    ((map f).obj i).map (((map e).map u).app p) ≫ ((map f).map u).app (((map e).obj j).obj p) ≫
        (comp t j).hom.app p =
      (comp t i).hom.app p ≫ ((map g).map u).app p

namespace ChainDiagram

variable {K : SSet.{a}} {l : SimplexCategory}

instance (A : ChainDiagram.{a, v₁, u₁} K l) (x : K _⦋0⦌) : Category.{v₁} (A.obj x) :=
  A.category x

/-- The diagram of categories at a place of the chains. -/
abbrev eval (A : ChainDiagram.{a, v₁, u₁} K l) (i : Fin (l.len + 1)) :
    CatDiagram.{a, v₁, u₁} K where
  obj := A.obj
  map e := (A.map e).obj i
  comp t := A.comp t i

end ChainDiagram

variable {k : Type w} [CommRing k]

/-- Chains of 1-cells between finite families of finitely cocomplete categories that are read as the
functors of a diagram of categories. -/
structure ChainReading {K : SSet.{a}} {l : SimplexCategory} (A : ChainDiagram.{a, v₁, u₁} K l)
    (X : K _⦋0⦌ → RexOp.{w} k)
    (f : ∀ {x y : K _⦋0⦌}, Edge x y → (Fin (l.len + 1) ⥤ (X x ⟶ X y))) where
  /-- The functor at a vertex. -/
  app (x : K _⦋0⦌) : A.obj x ⥤ (X x).total
  /-- It is an equivalence. -/
  isEquivalence (x : K _⦋0⦌) : (app x).IsEquivalence
  /-- The isomorphisms at an edge. -/
  iso {x y : K _⦋0⦌} (e : Edge x y) (i : Fin (l.len + 1)) :
    app x ⋙ ((f e).obj i).functor ≅ (A.map e).obj i ⋙ app y
  /-- They are compatible with the transformations of the chains. -/
  iso_naturality {x y : K _⦋0⦌} (e : Edge x y) {i j : Fin (l.len + 1)} (u : i ⟶ j) (p : A.obj x) :
    ((f e).map u).natTrans.app ((app x).obj p) ≫ (iso e j).hom.app p =
      (iso e i).hom.app p ≫ (app y).map (((A.map e).map u).app p)

namespace ChainReading

variable {K : SSet.{a}} {l : SimplexCategory} {A : ChainDiagram.{a, v₁, u₁} K l}
  {X : K _⦋0⦌ → RexOp.{w} k} {f : ∀ {x y : K _⦋0⦌}, Edge x y → (Fin (l.len + 1) ⥤ (X x ⟶ X y))}
  (E : ChainReading A X f)

/-- The reading at a place of the chains. -/
abbrev eval (i : Fin (l.len + 1)) :
    CatReading (A.eval i) (fun x => (X x).total) fun e => ((f e).obj i).functor where
  app := E.app
  isEquivalence := E.isEquivalence
  iso e := E.iso e i

/-- The 2-cells of the diagram are compatible with the chains. -/
theorem comp_naturality {x y z : K _⦋0⦌} {e : Edge x y} {e' : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e e' g) {i j : Fin (l.len + 1)} (u : i ⟶ j) (q : (X x).total) :
    (((f e').obj i).functor.map (((f e).map u).natTrans.app q) ≫
        ((f e').map u).natTrans.app (((f e).obj j).functor.obj q)) ≫
          ((E.eval j).comp t).hom.app q =
      ((E.eval i).comp t).hom.app q ≫ ((f g).map u).natTrans.app q := by
  have := E.isEquivalence x
  suffices h : (Functor.whiskerRight ((f e).map u).natTrans ((f e').obj i).functor ≫
      Functor.whiskerLeft ((f e).obj j).functor ((f e').map u).natTrans) ≫
        ((E.eval j).comp t).hom = ((E.eval i).comp t).hom ≫ ((f g).map u).natTrans by
    simpa using congrArg (fun m => NatTrans.app m q) h
  refine ((Functor.whiskeringLeft _ _ (X z).total).obj (E.app x)).map_injective
    (NatTrans.ext (funext fun p => ?_))
  have e₁ := (E.eval i).comp_hom_app t p
  have e₂ := (E.eval j).comp_hom_app t p
  have e₃ := ((f e').map u).natTrans.naturality ((E.iso e j).hom.app p)
  have e₄ := (E.iso e' i).hom.naturality (((A.map e).map u).app p)
  have e₅ := congrArg ((f e').obj i).functor.map (E.iso_naturality e u p)
  have e₆ := congrArg (E.app z).map (A.comp_naturality t u p)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at e₁ e₂ e₃ e₄ e₅ e₆
  simp only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.comp_obj]
  rw [← cancel_mono ((E.iso g j).hom.app p)]
  simp only [Category.assoc]
  rw [e₂, ← reassoc_of% e₃, reassoc_of% e₅, reassoc_of% (E.iso_naturality e' u),
    reassoc_of% e₄, e₆, E.iso_naturality g u p, reassoc_of% e₁]

/-- The functors of a degenerate edge, on an object. -/
theorem obj_id_eq (hA : ∀ i, (A.eval i).IsCoherent)
    (hf : ∀ x, f (.id x) = (Functor.const _).obj (𝟙 (X x))) (x : K _⦋0⦌) (i : Fin (l.len + 1))
    (p : A.obj x) : ((f (.id x)).obj i).functor.obj ((E.app x).obj p) =
      (E.app x).obj (((A.map (.id x)).obj i).obj p) := by
  have h : (A.map (.id x)).obj i = 𝟭 _ := (hA i).map_id x
  rw [hf, h]
  rfl

/-- The diagram with the given chains of 1-cells whose 2-cells are those of the diagram of
categories. -/
noncomputable def diagram (hA : ∀ i, (A.eval i).IsCoherent)
    (hf : ∀ x, f (.id x) = (Functor.const _).obj (𝟙 (X x)))
    (hE : ∀ x i p, (E.iso (.id x) i).hom.app p = eqToHom (E.obj_id_eq hA hf x i p))
    (hi : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {e' : Edge y z} {g : Edge x z}
      (_ : Edge.CompStruct e e' g) (i : Fin (l.len + 1)),
      ((f e).obj i).index ≫ ((f e').obj i).index = ((f g).obj i).index) :
    Diagram K (Chains (RexOp.{w} k) l) where
  obj := X
  map e := f e
  comp t := NatIso.ofComponents (fun i => RexOp.isoMk ((E.eval i).comp t) (hi t i)) fun u =>
    RexOp.hom₂_ext (NatTrans.ext (funext fun q => E.comp_naturality t u q))
  map_id := hf
  comp_idComp {x y} e := NatTrans.ext (funext fun i =>
    RexOp.hom₂_ext (NatTrans.ext (funext fun q => by
      have h := (E.eval i).comp_idComp (hA i) (fun x => by rw [hf]; rfl) (fun x p => hE x i p) e q
      rw [NatTrans.comp_app, eqToHom_app]
      refine h.trans (Eq.symm ?_)
      rw [RexOp.comp_natTrans, NatTrans.comp_app, RexOp.eqToHom_natTrans_app]
      exact Category.comp_id _)))
  comp_compId {x y} e := NatTrans.ext (funext fun i =>
    RexOp.hom₂_ext (NatTrans.ext (funext fun q => by
      have h := (E.eval i).comp_compId (hA i) (fun x => by rw [hf]; rfl) (fun x p => hE x i p) e q
      rw [NatTrans.comp_app, eqToHom_app]
      refine h.trans (Eq.symm ?_)
      rw [RexOp.comp_natTrans, NatTrans.comp_app, RexOp.eqToHom_natTrans_app]
      exact Category.comp_id _)))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := NatTrans.ext (funext fun i =>
    RexOp.hom₂_ext (NatTrans.ext (funext fun q =>
      ((E.eval i).comp_assoc (hA i) t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ q).trans
        (Category.id_comp _).symm)))

end ChainReading

end ComparisonTheorems.TCPresentation
