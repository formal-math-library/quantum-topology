/-
The linear sketch of a diagram of finitely cocomplete linear categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Bicolimit.Generators
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Presented.Universal

/-!
# The sketch of a bicolimit

The generators of the bicolimit of a diagram of finitely cocomplete linear categories satisfy
relations, are linear and preserve cokernels at the vertices, and the morphisms along the arrows
with an invertible part are invertible.  These conditions form a linear sketch, and the functors
of cocones are models of it.

* `ComparisonTheorems.TCPresentation.RexDiagram.sketch`: the sketch.
* `ComparisonTheorems.TCPresentation.RexDiagram.Cocone.isModel`: the functor of a cocone is a model.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe v₃ v₂ v₁ w

noncomputable section

namespace ComparisonTheorems.TCPresentation.RexDiagram

variable {k : Type w} [CommRing k] (D : RexDiagram.{v₃, v₂, v₁} k) [Small.{w} D.vertex]
  [∀ x y, Small.{w} (D.arrow x y)]

/-- A small category equivalent to the category of paths of generators. -/
abbrev Word : Type w :=
  SmallModel.{w} (Paths D.Gen)

/-- The equivalence with the small category. -/
abbrev word : Paths D.Gen ≌ D.Word :=
  equivSmallModel (Paths D.Gen)

/-- The sums of morphisms at a vertex. -/
inductive IsSum : ∀ {p q : D.Word}, (p ⟶ q) → (p ⟶ q) → (p ⟶ q) → Prop
  /-- A sum. -/
  | vert {x : D.vertex} {a b : SmallModel.{w} (D.obj x)} (u v : rep a ⟶ rep b) :
      IsSum (D.word.functor.map (vert u)) (D.word.functor.map (vert v))
        (D.word.functor.map (vert (u + v)))

/-- The multiples of morphisms at a vertex, with the relations and the vanishing composites. -/
inductive IsMultiple : k → ∀ {p q : D.Word}, (p ⟶ q) → (p ⟶ q) → Prop
  /-- A multiple. -/
  | vert (r : k) {x : D.vertex} {a b : SmallModel.{w} (D.obj x)} (u : rep a ⟶ rep b) :
      IsMultiple r (D.word.functor.map (vert u)) (D.word.functor.map (vert (r • u)))
  /-- A relation. -/
  | rel {p q : Paths D.Gen} {s t : p ⟶ q} (h : Rel s t) :
      IsMultiple 1 (D.word.functor.map t) (D.word.functor.map s)
  /-- A vanishing composite. -/
  | zero {x : D.vertex} {a b c : SmallModel.{w} (D.obj x)} (u : rep a ⟶ rep b)
      (v : rep b ⟶ rep c) (h : u ≫ v = 0) :
      IsMultiple 0 (D.word.functor.map (vert u) ≫ D.word.functor.map (vert v))
        (D.word.functor.map (vert u) ≫ D.word.functor.map (vert v))

/-- The cokernel projections at a vertex. -/
inductive IsProjection : ∀ {p q r : D.Word}, (p ⟶ q) → (q ⟶ r) → Prop
  /-- A cokernel projection. -/
  | vert {x : D.vertex} {a b c : SmallModel.{w} (D.obj x)} (u : rep a ⟶ rep b)
      (v : rep b ⟶ rep c) (h : u ≫ v = 0) (hv : IsColimit (CokernelCofork.ofπ v h)) :
      IsProjection (D.word.functor.map (vert u)) (D.word.functor.map (vert v))

/-- The morphisms along an arrow with an invertible part. -/
inductive IsPush : ∀ {p q : D.Word}, (p ⟶ q) → Prop
  /-- A morphism along an arrow. -/
  | push {x y : D.vertex} (e : D.arrow x y) {a : SmallModel.{w} (D.obj x)}
      {b : SmallModel.{w} (D.obj y)} (u : (D.map e).obj (rep a) ≅ rep b) :
      IsPush (D.word.functor.map (push e u.hom))

/-- The sketch of the bicolimit. -/
def sketch : LinSketch k D.Word where
  add := D.IsSum
  smul r f g := D.IsMultiple r f g
  coker := D.IsProjection
  inv := D.IsPush
  smul_zero_of_coker h := by
    cases h with
    | vert u v h hv => exact .zero u v h

variable {D} {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]

/-- A functor that agrees with the functor of a cocone on the paths is a model. -/
theorem Cocone.isModel (c : D.Cocone E) (T : D.Word ⥤ E) (i : D.word.functor ⋙ T ≅ c.eval) :
    D.sketch.IsModel T := by
  have key {p q : Paths D.Gen} (s : p ⟶ q) :
      T.map (D.word.functor.map s) = i.hom.app p ≫ c.eval.map s ≫ i.inv.app q :=
    (NatIso.naturality_2 i s).symm
  refine ⟨fun {p q f g h} (w : D.IsSum f g h) => ?_, fun {p q r f g} (w : D.IsMultiple r f g) => ?_,
    fun {p q r f g} (w : D.IsProjection f g) {e} x hx => ?_, fun {p q f} (w : D.IsPush f) => ?_⟩
  · cases w with
    | vert u v =>
      have h : c.eval.map (vert (u + v)) = c.eval.map (vert u) + c.eval.map (vert v) :=
        (c.eval_vert _).trans ((c.leg _).map_add.trans
          (congrArg₂ (· + ·) (c.eval_vert u) (c.eval_vert v)).symm)
      rw [key, key, key, h, Preadditive.add_comp, Preadditive.comp_add]
  · cases w with
    | vert r u =>
      have h : c.eval.map (vert (r • u)) = r • c.eval.map (vert u) :=
        (c.eval_vert _).trans (((c.leg _).map_smul r u).trans
          (congrArg (r • ·) (c.eval_vert u)).symm)
      rw [key, key, h, Linear.smul_comp, Linear.comp_smul]
    | rel h => rw [key, key, c.eval_rel h, one_smul]
    | zero u v h =>
      have h : c.eval.map (vert u ≫ vert v) = 0 :=
        (c.eval_rel (.vert_comp u v)).symm.trans ((c.eval_vert _).trans
          ((congrArg (c.leg _).map h).trans ((c.leg _).map_zero _ _)))
      rw [← Functor.map_comp, key, h, zero_comp, comp_zero, smul_zero]
  · cases w with
    | @vert _ a b d u v h hv =>
      have hc := CokernelCofork.mapIsColimit _ hv (c.leg _)
      have hx' : c.eval.map (vert u) ≫ i.inv.app (point b) ≫ x = 0 := by
        rw [key] at hx
        rw [← cancel_epi (i.hom.app (point a)), comp_zero]
        simpa using hx
      obtain ⟨y, hy⟩ := CokernelCofork.IsColimit.desc' hc (i.inv.app (point b) ≫ x)
        ((congrArg (· ≫ _) (c.eval_vert u)).symm.trans hx')
      have hy' : c.eval.map (vert v) ≫ y = i.inv.app (point b) ≫ x :=
        (congrArg (· ≫ y) (c.eval_vert v)).trans hy
      refine ⟨i.hom.app (point d) ≫ y, ?_, fun z hz => ?_⟩
      · dsimp only
        rw [key, Category.assoc, Category.assoc]
        exact (congrArg (i.hom.app (point b) ≫ ·) ((congrArg (c.eval.map (vert v) ≫ ·)
          (i.inv_hom_id_app_assoc _ y)).trans hy')).trans (i.hom_inv_id_app_assoc _ x)
      · dsimp only at hz
        rw [key, Category.assoc, Category.assoc] at hz
        have hz' : i.inv.app (point d) ≫ z = y := Cofork.IsColimit.hom_ext hc (by
          refine (congrArg (· ≫ _) (c.eval_vert v)).symm.trans (Eq.trans ?_ hy.symm)
          exact (i.inv_hom_id_app_assoc _ _).symm.trans (congrArg (i.inv.app (point b) ≫ ·) hz))
        exact (i.hom_inv_id_app_assoc _ z).symm.trans (congrArg (i.hom.app (point d) ≫ ·) hz')
  · cases w with
    | @push _ _ e a b u =>
      have h : IsIso ((c.iso e).inv.app (rep a) ≫ (c.leg _).map u.hom) := inferInstance
      have : IsIso (c.eval.map (push e u.hom)) := by
        rw [c.eval_push]
        exact h
      rw [key]
      infer_instance

end ComparisonTheorems.TCPresentation.RexDiagram

end
