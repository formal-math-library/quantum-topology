/-
Elements of a restricted functor on disks as elements of the functor.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Elements
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# Elements along a restriction

An element of a functor on disks restricted along a functor of the objects is an element of the
functor, and a morphism of such elements is a morphism of the images, compatibly with composites,
with maps in one value and with paths.

## Main definitions

* `DiskFunctor.comapElement`, `DiskFunctor.comapHom`: the elements and their morphisms.

## Main results

* `DiskFunctor.comapHom_comp`, `comapHom_lift`, `comapHom_move`.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe w vC uC vC' uC'

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' : C' → Prop}
  {F : DiskFunctor.{w, w + 1} hC' P'} {Φ : C ⥤ C'}
  {hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f} {hP : ∀ X, P X → P' (Φ.obj X)}

/-- An element of the restriction as an element of the functor. -/
abbrev comapElement (X : (F.comap (hC := hC) Φ hΦ hP).Elements) : F.Elements :=
  ⟨comapObj Φ hP X.base, X.fibre⟩

/-- A morphism of elements of the restriction as one of their images. -/
def comapHom {X Y : (F.comap (hC := hC) Φ hΦ hP).Elements} (f : X ⟶ Y) :
    comapElement X ⟶ comapElement Y :=
  ⟨Φ.map (Hom.base (X := X) (Y := Y) f), Hom.fibre (X := X) (Y := Y) f⟩

/-- Composites are kept. -/
@[reassoc]
theorem comapHom_comp {X Y Z : (F.comap (hC := hC) Φ hΦ hP).Elements} (f : X ⟶ Y) (g : Y ⟶ Z) :
    comapHom (f ≫ g) = comapHom f ≫ comapHom g :=
  (Hom.comp_eq (comapHom f) (comapHom g)
    (Φ.map_comp (Hom.base f) (Hom.base g)).symm).symm

/-- Maps in one value are kept. -/
theorem comapHom_lift {X : {X : C // P X}} {u v : (F.comap (hC := hC) Φ hΦ hP).obj X}
    (φ : u ⟶ v) :
    comapHom (lift φ) = lift (F := F) (X := comapObj Φ hP X) φ := by
  have key : ∀ (a : Φ.obj X.1 ⟶ Φ.obj X.1) (e : a = 𝟙 _),
      (Hom.mk (X := ⟨comapObj Φ hP X, u⟩) (Y := ⟨comapObj Φ hP X, v⟩) a
        ((eqToIso (congrArg (fun a => (F.map (comapObj Φ hP X) (comapObj Φ hP X)).obj ⟨a⟩) e) ≪≫
          F.mapId (comapObj Φ hP X)).hom.app u ≫ φ)) =
        lift (F := F) (X := comapObj Φ hP X) φ := by
    rintro _ rfl
    simp [lift]
  exact key _ (Φ.map_id X.1)

/-- Moves along paths are kept. -/
theorem comapHom_move {X Y : (F.comap (hC := hC) Φ hΦ hP).Elements} (f : X ⟶ Y)
    {g : X.base.1 ⟶ Y.base.1} (γ : Path (Hom.base f) g) :
    comapHom (move f γ) = move (comapHom f) (γ.map (hΦ X.base.1 Y.base.1)) :=
  rfl

instance isIso_comapHom {X Y : (F.comap (hC := hC) Φ hΦ hP).Elements} (f : X ⟶ Y)
    [h : IsIso (Hom.fibre f)] :
    @IsIso (no_index (F.obj (comapElement Y).base)) _
      (no_index ((F.app (Hom.base (comapHom f))).obj X.fibre)) (no_index Y.fibre)
      (Hom.fibre (comapHom f)) :=
  h

end FactorizationHomology.Bridge.DiskFunctor

end
