/-
Faces and shapes.
-/
import Canon.Lemmas.CircleCore.Fillers.Faces
import Canon.Lemmas.Checks.FunctorSpace.InnerAnodyne
import Canon.Lemmas.HigherFusion.Pants.FibrantLifts

/-!
# Faces and shapes

A family of faces of an object generates a shape, and the compatible families of cells at the faces
are the maps out of this shape.

## Main results

* `AdditionalLemmas.CircleCore.hasFibrantRestrictions`: injectively fibrant diagrams restrict to shapes
  by fibrations.
* `AdditionalLemmas.CircleCore.isWeakEquivalence_toFaces`: restriction to faces is a weak equivalence if
  restriction to the shape is a trivial fibration.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherFusion
open HomotopicalAlgebra SSet.modelCategoryQuillen
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {C : Type} [SmallCategory C]

/-- The value of a map out of a shape, as the map varies. -/
def evalShape {P : C ⥤ Type u} (Y : C ⥤ SSet.{u}) {d : C} (x : P.obj d) :
    shapeSpace P Y ⟶ Y.obj d where
  app q := ↾fun t => shapeSpace.value (P := P) (H := Y) t x

theorem evalShape_comp_map {P : C ⥤ Type u} (Y : C ⥤ SSet.{u}) {d d' : C} (x : P.obj d)
    (t : d ⟶ d') : evalShape Y x ≫ Y.map t = evalShape Y (P.map t x) := by
  ext q v
  exact (NatTrans.naturality_apply (v : P ⟶ Y.flip.obj q) t x).symm

/-- **Injectively fibrant diagrams restrict to shapes by fibrations.** -/
theorem hasFibrantRestrictions {Y : C ⥤ SSet.{u}} (hY : IsInjectivelyFibrant Y) :
    HasFibrantRestrictions Y := by
  intro c U
  let ι := {x : Σ d, c ⟶ d // ULift.up x.2 ∈ U.obj x.1}
  have h : Fibration ((shapeSpace.evalIso c Y).inv ≫ shapeSpace.res U.ι Y) := by
    refine HigherFusion.Pants.fibration_of_faces hY _ (ι := ι) (fun j => j.1.2)
      (fun j => evalShape Y (P := U.toFunctor) ⟨ULift.up j.1.2, j.2⟩) (fun j => ?_) (fun h => ?_)
      (fun {j j' d} t t' h => ?_)
    · ext q v
      rfl
    · ext q v
      refine shapeSpace.hom_ext fun d x => ?_
      exact congrArg (fun g => g.app q v) (h ⟨⟨d, x.1.down⟩, x.2⟩)
    · refine (evalShape_comp_map (P := U.toFunctor) Y _ t).trans (Eq.trans ?_
        (evalShape_comp_map (P := U.toFunctor) Y _ t').symm)
      exact congrArg (evalShape Y) (Subtype.ext (ULift.ext _ _ h))
  have e : shapeSpace.res U.ι Y = (shapeSpace.evalIso c Y).hom ≫
      (shapeSpace.evalIso c Y).inv ≫ shapeSpace.res U.ι Y := (Iso.hom_inv_id_assoc _ _).symm
  rw [e]
  infer_instance

variable {c₀ : C} {ι : Type} {c : ι → C} (s : ∀ j, c₀ ⟶ c j)

/-- The shape that a family of faces generates. -/
def faceShape : Subfunctor (corepresented.{u} c₀) where
  obj d := {x | ∃ j, ∃ t : c j ⟶ d, s j ≫ t = x.down}
  map g := fun _ ⟨j, t, h⟩ => ⟨j, t ≫ g, by rw [← Category.assoc, h]; rfl⟩

variable {s} {E : Type*} [Category E] {Z : C ⥤ E ⥤ SSet.{u}}

/-- A compatible family of cells at the faces, as a map out of the shape. -/
def ofFaces (e : E) : (faces Z s).obj e ⟶ shapeSpace (faceShape.{u} s).toFunctor (Z.flip.obj e) :=
  have h {q} (v : ((faces Z s).obj e).obj q) {d} (x : (faceShape.{u} s).obj d) {j} (t : c j ⟶ d)
      (ht : s j ≫ t = x.1.down) : ((Z.map x.2.choose_spec.choose).app e).app q (v.1 x.2.choose) =
        ((Z.map t).app e).app q (v.1 j) :=
    v.2 _ _ _ _ _ (x.2.choose_spec.choose_spec.trans ht.symm)
  { app q := ↾fun v =>
      { app d := ↾fun x => ((Z.map x.2.choose_spec.choose).app e).app q (v.1 x.2.choose)
        naturality d d' g := by
          ext x
          obtain ⟨j, t, ht⟩ := x.2
          refine (h v _ (t ≫ g) (by rw [← Category.assoc, ht]; rfl)).trans (Eq.trans ?_
            (congrArg (((Z.map g).app e).app q) (h v x t ht)).symm)
          rw [Z.map_comp]
          rfl }
    naturality q q' θ := by
      ext v
      refine shapeSpace.hom_ext fun d x => ?_
      exact NatTrans.naturality_apply ((Z.map x.2.choose_spec.choose).app e) θ (v.1 x.2.choose) }

theorem ofFaces_comp_evalShape (e : E) {d : C} (x : (faceShape.{u} s).obj d) {j : ι} (t : c j ⟶ d)
    (ht : s j ≫ t = x.1.down) :
    ofFaces (Z := Z) e ≫ evalShape (P := (faceShape.{u} s).toFunctor) (Z.flip.obj e) x =
      (faces.proj Z s j ≫ Z.map t).app e := by
  ext q v
  exact v.2 _ _ _ _ _ (x.2.choose_spec.choose_spec.trans ht.symm)

/-- **Restriction to faces is a weak equivalence** if restriction to the shape they generate is a
trivial fibration. -/
theorem isWeakEquivalence_toFaces (e : E) (h : (monomorphisms SSet.{u}).rlp
    (shapeSpace.res (faceShape.{u} s).ι (Z.flip.obj e))) :
    IsWeakEquivalence ((toFaces Z s).app e) := by
  have hφ {K : SSet.{u}} {f g : K ⟶ (faces Z s).obj e}
      (h : f ≫ ofFaces (Z := Z) e = g ≫ ofFaces e) : f = g := by
    ext q k
    refine Subtype.ext (funext fun j => ?_)
    let x : (faceShape.{u} s).obj (c j) := ⟨ULift.up (s j), j, 𝟙 _, Category.comp_id _⟩
    have h' : f ≫ (faces.proj Z s j ≫ Z.map (𝟙 _)).app e =
        g ≫ (faces.proj Z s j ≫ Z.map (𝟙 _)).app e := by
      rw [← ofFaces_comp_evalShape e x (𝟙 _) (Category.comp_id _), reassoc_of% h]
    rw [Z.map_id, Category.comp_id] at h'
    exact congrArg (fun t => t.app q k) h'
  have he : (toFaces Z s).app e ≫ ofFaces e = (shapeSpace.evalIso c₀ (Z.flip.obj e)).inv ≫
      shapeSpace.res (faceShape.{u} s).ι (Z.flip.obj e) := by
    ext q z
    refine shapeSpace.hom_ext fun d x => ?_
    obtain ⟨j, t, ht⟩ := x.2
    refine (congrArg (fun r => r.app q (((toFaces Z s).app e).app q z))
      (ofFaces_comp_evalShape (Z := Z) e x t ht)).trans ?_
    have h' : Z.map (s j) ≫ Z.map t = Z.map x.1.down := by rw [← Z.map_comp, ht]
    exact congrArg (fun r => (r.app e).app q z) h'
  refine isWeakEquivalence_of_rlp_monomorphisms fun K L i hi => ⟨fun {a b} sq => ?_⟩
  have := (MorphismProperty.cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp
    (shapeSpace.evalIso c₀ (Z.flip.obj e)).inv _).2 h i hi
  rw [← he] at this
  have sq' : CommSq a i ((toFaces Z s).app e ≫ ofFaces e) (b ≫ ofFaces e) := ⟨by rw [sq.w_assoc]⟩
  exact ⟨⟨⟨sq'.lift, sq'.fac_left, hφ (by rw [Category.assoc, sq'.fac_right])⟩⟩⟩

end AdditionalLemmas.CircleCore

end
