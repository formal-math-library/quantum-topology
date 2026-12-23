/-
Bicolimits in the bicategory of finitely cocomplete linear categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Bicolimit.Exists
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Bicolimit

/-!
# Bicolimits in the bicategory of finitely cocomplete linear categories

A diagram in the bicategory of finitely cocomplete linear categories, that is, a map from a
simplicial set to its Duskin nerve, has a bicolimit cocone if the simplicial set is small.

* `ComparisonTheorems.TCPresentation.Diagrams.toRexDiagram`: the diagram as categories and functors.
* `ComparisonTheorems.TCPresentation.Diagrams.ofCocone`: the cocones of functors are the cocones.
* `ComparisonTheorems.TCPresentation.Diagrams.exists_isBicolimit`: bicolimit cocones exist.
-/

open CategoryTheory CategoryTheory.Limits Simplicial SSet TensorCat Published2.DuskinNerve

universe u w

noncomputable section

namespace ComparisonTheorems.TCPresentation.Diagrams

variable {k : Type w} [CommRing k] {K : SSet.{u}}

section

variable (X : Diagrams K (RexCat.{w, w, w + 1} k))

/-- A diagram in the bicategory of finitely cocomplete linear categories as categories, functors and
isomorphisms. -/
@[simps]
def toRexDiagram : RexDiagram k where
  vertex := K _⦋0⦌
  arrow := Edge
  triangle := Edge.CompStruct
  obj := X.as.obj
  map e := (X.as.map e).functor
  comp t := ⟨(X.as.comp t).hom, (X.as.comp t).inv, (X.as.comp t).hom_inv_id,
    (X.as.comp t).inv_hom_id⟩

/-- The 1-cells of the bicategory are right exact functors. -/
def toFunctors (Y Z : RexCat.{w, w, w + 1} k) : (Y ⟶ Z) ⥤ (rexFunctors k Y Z).FullSubcategory where
  obj F := ⟨F.functor, F.additive, F.linear, F.preservesFiniteColimits⟩
  map η := ObjectProperty.homMk η

/-- Every right exact functor is a 1-cell of the bicategory. -/
instance isEquivalence_toFunctors (Y Z : RexCat.{w, w, w + 1} k) :
    (toFunctors Y Z).IsEquivalence where
  faithful := ⟨fun h => congrArg (fun θ => θ.hom) h⟩
  full := ⟨fun θ => ⟨θ.hom, rfl⟩⟩
  essSurj := ⟨fun F => ⟨
    { functor := F.obj
      additive := F.property.1
      linear := F.property.2.1
      preservesFiniteColimits := F.property.2.2 }, ⟨Iso.refl _⟩⟩⟩

/-- A cocone of functors as a cocone in the bicategory. -/
def ofCocone (Z : RexCat.{w, w, w + 1} k) : (toRexDiagram X).Cocone Z ⥤ (X ⟶ const K Z) where
  obj d :=
    { app x :=
        ({ functor := d.leg x
           additive := (d.isRex x).1
           linear := (d.isRex x).2.1
           preservesFiniteColimits := (d.isRex x).2.2 } : X.as.obj x ⟶ Z)
      naturality e := RexCat.Hom.isoMk (d.iso e)
      naturality_comp {x y z e f g} t := NatTrans.ext (funext fun a => by
        have h {P Q R : Z} (f : P ⟶ Q) (g : Q ⟶ R) : f ≫ g = 𝟙 P ≫ f ≫ 𝟙 Q ≫ g ≫ 𝟙 R ≫ 𝟙 R := by
          simp
        exact (d.iso_comp t a).trans (h _ _)) }
  map {d d'} m :=
    { app := m.app
      naturality e := NatTrans.ext (funext fun a => m.comm e a) }

/-- Every cocone in the bicategory is a cocone of functors. -/
instance isEquivalence_ofCocone (Z : RexCat.{w, w, w + 1} k) : (ofCocone X Z).IsEquivalence where
  faithful := ⟨fun {d d' _ _} h => RexDiagram.Cocone.hom_ext fun x =>
    congrArg (fun n : (ofCocone X Z).obj d ⟶ (ofCocone X Z).obj d' => Modification.app n x) h⟩
  full := ⟨fun {d d'} n =>
    ⟨{ app := n.app, comm := fun e a => NatTrans.congr_app (n.naturality e) a }, rfl⟩⟩
  essSurj := ⟨fun d => by
    let D : (toRexDiagram X).Cocone Z :=
      { leg x := (d.app x).functor
        isRex x := ⟨(d.app x).additive, (d.app x).linear, (d.app x).preservesFiniteColimits⟩
        iso e := ⟨(d.naturality e).hom, (d.naturality e).inv, (d.naturality e).hom_inv_id,
          (d.naturality e).inv_hom_id⟩
        iso_comp t a := by
          have h {P Q R : Z} (f : P ⟶ Q) (g : Q ⟶ R) :
              f ≫ g = 𝟙 P ≫ f ≫ 𝟙 Q ≫ g ≫ 𝟙 R ≫ 𝟙 R := by
            simp
          exact (NatTrans.congr_app (d.naturality_comp t) a).trans (h _ _).symm }
    exact ⟨D, ⟨isoMk (fun x => Iso.refl _) fun {x y} e => NatTrans.ext (funext fun a =>
      (Category.id_comp _).trans (Category.comp_id _).symm)⟩⟩⟩

/-- Composition with a cocone of functors is composition with the cocone in the bicategory. -/
def postOfCoconeIso {L : RexCat.{w, w, w + 1} k} (c : (toRexDiagram X).Cocone L)
    (Z : RexCat.{w, w, w + 1} k) :
    toFunctors L Z ⋙ c.restrict Z ⋙ ofCocone X Z ≅ post ((ofCocone X L).obj c) Z :=
  NatIso.ofComponents
    (fun F => isoMk (fun x => Iso.refl _) fun {x y} e => NatTrans.ext (funext fun a => by
      have h {P Q : Z} (f : P ⟶ Q) : 𝟙 P ≫ 𝟙 P ≫ f ≫ 𝟙 Q ≫ (𝟙 Q ≫ 𝟙 Q) ≫ 𝟙 Q = f ≫ 𝟙 Q := by
        simp
      exact h (F.functor.map ((c.iso e).hom.app a))))
    fun {F G} θ => modification_ext fun x => (Category.comp_id _).trans (Category.id_comp _).symm

end

/-- Every small diagram in the bicategory of finitely cocomplete linear categories has a bicolimit
cocone. -/
theorem exists_isBicolimit {k : Type w} [CommRing k] (X : Diagrams K (RexCat.{w, w, w + 1} k))
    [Small.{w} (K _⦋0⦌)] [∀ x y : K _⦋0⦌, Small.{w} (Edge x y)] :
    ∃ (L : RexCat.{w, w, w + 1} k) (c : X ⟶ const K L), IsBicolimit c := by
  have : Small.{w} (toRexDiagram X).vertex := ‹Small.{w} (K _⦋0⦌)›
  have : ∀ x y, Small.{w} ((toRexDiagram X).arrow x y) := ‹∀ x y : K _⦋0⦌, Small.{w} (Edge x y)›
  obtain ⟨L, c, hc⟩ := (toRexDiagram X).exists_isUniversal
  refine ⟨L, (ofCocone X L).obj c, fun Z => ?_⟩
  have := hc Z
  exact ((toFunctors L Z ⋙ c.restrict Z ⋙ ofCocone X Z).asEquivalence.changeFunctor
    (postOfCoconeIso X c Z)).isEquivalence_functor

end ComparisonTheorems.TCPresentation.Diagrams

end
