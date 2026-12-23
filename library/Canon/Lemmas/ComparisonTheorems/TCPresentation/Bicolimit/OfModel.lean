/-
Cocones from models of the sketch of a bicolimit.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Bicolimit.Sketch
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Cocones from models

Every model of the sketch of a diagram of finitely cocomplete linear categories in a finitely
cocomplete linear category is the functor of a cocone.

* `ComparisonTheorems.TCPresentation.RexDiagram.Cocone.ofModel`: the cocone of a model.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe v₃ v₂ v₁ w

noncomputable section

namespace ComparisonTheorems.TCPresentation.RexDiagram

variable {k : Type w} [CommRing k] {D : RexDiagram.{v₃, v₂, v₁} k}

/-- A morphism of representatives. -/
abbrev nameMap {x : D.vertex} {a b : D.obj x} (u : a ⟶ b) : rep (name a) ⟶ rep (name b) :=
  (nameIso a).hom ≫ u ≫ (nameIso b).inv

variable [Small.{w} D.vertex] [∀ x y, Small.{w} (D.arrow x y)]
  {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
  {T : D.Word ⥤ E} (hT : D.sketch.IsModel T)

include hT in
/-- A model satisfies the relations. -/
theorem map_eq_of_rel {p q : Paths D.Gen} {s t : p ⟶ q} (h : Rel s t) :
    T.map (D.word.functor.map s) = T.map (D.word.functor.map t) :=
  (hT.smul (IsMultiple.rel h)).trans (one_smul k _)

include hT in
/-- A model composes paths as the relations say. -/
theorem map_comp_of_rel {p q r : Paths D.Gen} {s : p ⟶ q} {t : q ⟶ r} {u : p ⟶ r}
    (h : Rel u (s ≫ t)) : T.map (D.word.functor.map s) ≫ T.map (D.word.functor.map t) =
      T.map (D.word.functor.map u) := by
  rw [map_eq_of_rel hT h, Functor.map_comp, Functor.map_comp]

/-- The functor of a model at a vertex. -/
def legOfModel (x : D.vertex) : D.obj x ⥤ E where
  obj a := T.obj (D.word.functor.obj (point (name a)))
  map u := T.map (D.word.functor.map (vert (nameMap u)))
  map_id a := by
    rw [nameMap, Category.id_comp, Iso.hom_inv_id, map_eq_of_rel hT (.vert_id _)]
    exact (D.word.functor ⋙ T).map_id _
  map_comp u v := by
    have h : nameMap (u ≫ v) = nameMap u ≫ nameMap v := by simp [nameMap]
    rw [h, map_comp_of_rel hT (.vert_comp _ _)]

/-- The functor of a model at a vertex is right exact. -/
theorem rexFunctors_legOfModel [HasFiniteColimits E] (x : D.vertex) :
    rexFunctors k (D.obj x) E (legOfModel hT x) := by
  have ha : (legOfModel hT x).Additive := ⟨fun {a b u v} => by
    have h : nameMap (u + v) = nameMap u + nameMap v := by simp [nameMap]
    change T.map _ = T.map _ + T.map _
    rw [h]
    exact hT.add (IsSum.vert _ _)⟩
  refine ⟨ha, ⟨fun {a b} u r => ?_⟩, ?_⟩
  · have h : nameMap (r • u) = r • nameMap u := by simp [nameMap]
    change T.map _ = r • T.map _
    rw [h]
    exact hT.smul (IsMultiple.vert _ _)
  · have hc {a b : D.obj x} (f : a ⟶ b) :
        PreservesColimit (parallelPair f 0) (legOfModel hT x) := by
      have h₀ : nameMap f ≫ nameMap (cokernel.π f) = 0 := by simp [nameMap]
      have hv : IsColimit (CokernelCofork.ofπ (nameMap (cokernel.π f)) h₀) :=
        CokernelCofork.IsColimit.ofπ _ _
          (fun {z} g hg => (nameIso _).hom ≫ cokernel.desc f ((nameIso b).inv ≫ g) (by
            rw [← cancel_epi (nameIso a).hom, comp_zero]
            simpa [nameMap] using hg))
          (fun {z} g hg => by simp [nameMap])
          (fun {z} g hg m hm => by
            rw [← cancel_epi (nameIso _).inv, ← cancel_epi (cokernel.π f),
              ← cancel_epi (nameIso b).hom]
            simpa [nameMap] using hm)
      have := hT.isColimit (IsProjection.vert _ _ h₀ hv)
      refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f) ?_
      exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm this
    have : HasZeroObject (D.obj x) := hasZeroObject_of_hasInitial_object
    have : HasZeroObject E := hasZeroObject_of_hasInitial_object
    have : HasBinaryBiproducts (D.obj x) := HasBinaryBiproducts.of_hasBinaryCoproducts
    exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- The image of a representative along an arrow is isomorphic to the representative of the
image. -/
def pushIso {x y : D.vertex} (e : D.arrow x y) (a : D.obj x) :
    (D.map e).obj (rep (name a)) ≅ rep (name ((D.map e).obj a)) :=
  (D.map e).mapIso (nameIso a) ≪≫ (nameIso _).symm

/-- The isomorphism of a model along an arrow. -/
def isoOfModel {x y : D.vertex} (e : D.arrow x y) :
    legOfModel hT x ≅ D.map e ⋙ legOfModel hT y :=
  NatIso.ofComponents (fun a => @asIso _ _ _ _ _ (hT.inv (IsPush.push e (pushIso e a))))
    fun {a b} u => by
      have h : (D.map e).map (nameMap u) ≫ (pushIso e b).hom =
          (pushIso e a).hom ≫ nameMap ((D.map e).map u) := by simp [pushIso, nameMap]
      exact (map_comp_of_rel hT (.vert_push e _ _)).trans
        ((congrArg (fun t => T.map (D.word.functor.map (push e t))) h).trans
          (map_comp_of_rel hT (.push_vert e _ _)).symm)

/-- The cocone of a model. -/
def Cocone.ofModel [HasFiniteColimits E] : D.Cocone E where
  leg := legOfModel hT
  isRex := rexFunctors_legOfModel hT
  iso e := (isoOfModel hT e).symm
  iso_comp {x y z e f g} t a := by
    have h₀ : (D.comp t).inv.app (rep (name a)) ≫ (D.map f).map (pushIso e a).hom ≫
        (pushIso f ((D.map e).obj a)).hom ≫ nameMap ((D.comp t).hom.app a) =
          (pushIso g a).hom := by
      have hn := (D.comp t).hom.naturality (nameIso a).hom
      rw [← cancel_epi ((D.comp t).hom.app (rep (name a))), Iso.hom_inv_id_app_assoc]
      simp only [pushIso, nameMap, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, ← reassoc_of% hn]
      simp [← Functor.map_comp_assoc]
    have h : (isoOfModel hT e).hom.app a ≫ (isoOfModel hT f).hom.app ((D.map e).obj a) ≫
        (legOfModel hT z).map ((D.comp t).hom.app a) = (isoOfModel hT g).hom.app a :=
      (congrArg (_ ≫ ·) (map_comp_of_rel hT (.push_vert f _ _))).trans
        ((map_comp_of_rel hT (.push_push t _ _)).trans
          (congrArg (fun t => T.map (D.word.functor.map (push g t))) h₀))
    refine (cancel_epi ((isoOfModel hT f).hom.app ((D.map e).obj a))).1
      ((cancel_epi ((isoOfModel hT e).hom.app a)).1 ?_)
    simp [reassoc_of% h]

/-- The image of an isomorphism at a vertex in a model. -/
@[simps]
def vertIso {x : D.vertex} {a b : SmallModel.{w} (D.obj x)} (i : rep a ≅ rep b) :
    T.obj (D.word.functor.obj (point a)) ≅ T.obj (D.word.functor.obj (point b)) where
  hom := T.map (D.word.functor.map (vert i.hom))
  inv := T.map (D.word.functor.map (vert i.inv))
  hom_inv_id := by
    rw [map_comp_of_rel hT (.vert_comp _ _), i.hom_inv_id, map_eq_of_rel hT (.vert_id _)]
    exact (D.word.functor ⋙ T).map_id _
  inv_hom_id := by
    rw [map_comp_of_rel hT (.vert_comp _ _), i.inv_hom_id, map_eq_of_rel hT (.vert_id _)]
    exact (D.word.functor ⋙ T).map_id _

/-- The functor of the cocone of a model is the model. -/
def evalOfModelIso [HasFiniteColimits E] : (Cocone.ofModel hT).eval ≅ D.word.functor ⋙ T :=
  Paths.liftNatIso (fun p => vertIso hT (nameIso (rep p.fib))) fun {p q} u => by
    cases u with
    | @vert x a b u =>
      have h : nameMap u ≫ (nameIso (rep b)).hom = (nameIso (rep a)).hom ≫ u := by simp [nameMap]
      refine (congrArg (· ≫ _) ((Cocone.ofModel hT).eval_vert u)).trans ?_
      exact (map_comp_of_rel hT (.vert_comp _ _)).trans
        ((congrArg (fun t => T.map (D.word.functor.map (vert t))) h).trans
          (map_comp_of_rel hT (.vert_comp _ _)).symm)
    | @push x y e a b u =>
      have h : ((pushIso e (rep a)).hom ≫ nameMap u) ≫ (nameIso (rep b)).hom =
          (D.map e).map (nameIso (rep a)).hom ≫ u := by simp [nameMap, pushIso]
      refine (congrArg (· ≫ _) (((Cocone.ofModel hT).eval_push e u).trans
        (map_comp_of_rel hT (.push_vert e _ _)))).trans ?_
      exact (map_comp_of_rel hT (.push_vert e _ _)).trans
        ((congrArg (fun t => T.map (D.word.functor.map (push e t))) h).trans
          (map_comp_of_rel hT (.vert_push e _ _)).symm)

end ComparisonTheorems.TCPresentation.RexDiagram

end
