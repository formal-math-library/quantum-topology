import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
/-!
# Diagram spectra

For a lax monoidal functor `R : D ⥤ V` a diagram spectrum over `R` is a functor `X : D ⥤ V` with a
unital and associative right action `X d ⊗ R e ⟶ X (d ⊗ e)`. The file also tensors a diagram, level
by level, with an object of `V`, and uses this for cylinders and homotopies of maps of diagrams.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory

variable {D : Type u₁} [Category.{v₁} D] {V : Type u₂} [Category.{v₂} V] [MonoidalCategory V]

/-- The diagram `d ↦ X d ⊗ A`. -/
abbrev Functor.levelwiseTensor (X : D ⥤ V) (A : V) : D ⥤ V :=
  X ⋙ tensorRight A

/-- The diagram `d ↦ [A, X d]`, the internal hom out of `A` at every level. -/
abbrev Functor.levelwiseCotensor [MonoidalClosed V] (A : V) (X : D ⥤ V) : D ⥤ V :=
  X ⋙ ihom A

/-- The precylinder `d ↦ X d ⊗ P.I` on a diagram `X`, for a precylinder `P` on the unit of `V`: its
two inclusions and its projection are those of `P`, tensored with `X d`. -/
def Functor.levelwisePrecylinder (X : D ⥤ V) (P : HomotopicalAlgebra.Precylinder (𝟙_ V)) :
    HomotopicalAlgebra.Precylinder X where
  I := X.levelwiseTensor P.I
  i₀ := { app d := (ρ_ (X.obj d)).inv ≫ X.obj d ◁ P.i₀
          naturality _ _ f := by
            simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
              Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app, Category.assoc,
              rightUnitor_inv_naturality_assoc, whisker_exchange] }
  i₁ := { app d := (ρ_ (X.obj d)).inv ≫ X.obj d ◁ P.i₁
          naturality _ _ f := by
            simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
              Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app, Category.assoc,
              rightUnitor_inv_naturality_assoc, whisker_exchange] }
  π := { app d := X.obj d ◁ P.π ≫ (ρ_ (X.obj d)).hom
         naturality _ _ f := by
           simp only [Functor.comp_obj, Functor.flip_obj_obj, curriedTensor_obj_obj,
             Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app,
             ← whisker_exchange_assoc, MonoidalCategory.whiskerRight_id, Category.assoc,
             Iso.inv_hom_id, Category.comp_id] }
  i₀_π := by
    ext d
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, HomotopicalAlgebra.Precylinder.i₀_π,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  i₁_π := by
    ext d
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, HomotopicalAlgebra.Precylinder.i₁_π,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- The left homotopies from `f` to `g` on the precylinder `d ↦ X d ⊗ P.I`. -/
abbrev NatTrans.CylinderHomotopy (P : HomotopicalAlgebra.Precylinder (𝟙_ V)) {X Y : D ⥤ V}
    (f g : X ⟶ Y) :=
  (X.levelwisePrecylinder P).LeftHomotopy f g

variable [MonoidalCategory D]

/-- A diagram spectrum over a lax monoidal functor `R : D ⥤ V`: a diagram `X : D ⥤ V` on which `R`
acts from the right, by maps natural in both variables, unital and associative. -/
structure DiagramSpectrum (R : D ⥤ V) [R.LaxMonoidal] where
  /-- The underlying diagram. -/
  X : D ⥤ V
  /-- The action `X d ⊗ R e ⟶ X (d ⊗ e)`. -/
  σ : ∀ d e : D, X.obj d ⊗ R.obj e ⟶ X.obj (d ⊗ e)
  σ_naturality_left : ∀ {d d' : D} (f : d ⟶ d') (e : D),
    X.map f ▷ R.obj e ≫ σ d' e = σ d e ≫ X.map (f ▷ e)
  σ_naturality_right : ∀ (d : D) {e e' : D} (g : e ⟶ e'),
    X.obj d ◁ R.map g ≫ σ d e' = σ d e ≫ X.map (d ◁ g)
  unit : ∀ d : D, X.obj d ◁ ε R ≫ σ d (𝟙_ D) ≫ X.map (ρ_ d).hom = (ρ_ (X.obj d)).hom
  assoc : ∀ d e f : D, σ d e ▷ R.obj f ≫ σ (d ⊗ e) f ≫ X.map (α_ d e f).hom =
    (α_ (X.obj d) (R.obj e) (R.obj f)).hom ≫ X.obj d ◁ μ R e f ≫ σ d (e ⊗ f)

namespace DiagramSpectrum

variable {R : D ⥤ V} [R.LaxMonoidal]

/-- A map of diagram spectra: a natural transformation of the underlying diagrams that commutes with
the actions of `R`. -/
@[ext]
structure Hom (M N : DiagramSpectrum R) where
  /-- The natural transformation of the underlying diagrams. -/
  hom : M.X ⟶ N.X
  comm : ∀ d e : D, M.σ d e ≫ hom.app (d ⊗ e) = hom.app d ▷ R.obj e ≫ N.σ d e

instance : Category (DiagramSpectrum R) where
  Hom := Hom
  id M := ⟨𝟙 M.X, fun d e => by
    simp only [NatTrans.id_app, id_whiskerRight, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun d e => by
    simp only [NatTrans.comp_app, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (f.comm d e), g.comm]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end DiagramSpectrum

end CategoryTheory
