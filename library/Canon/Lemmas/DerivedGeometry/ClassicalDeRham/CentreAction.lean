import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Action
import Canon.Lemmas.InfinityCat.MonoidAction
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# The centre of a prestack in groupoids acts on its crystals

The natural endomorphisms of the identity of the category of points that are constant on algebras
form a monoid.  Its nerve maps to the space of endomorphisms of the de Rham prestack, hence acts
on quasi-coherent sheaves on it.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.baseCenter`: the monoid;
* `DerivedGeometry.ClassicalPrestack.centreMaps`: its nerve, as endomorphisms of the de Rham
  prestack;
* `DerivedGeometry.ClassicalPrestack.centreAction`: the action on sheaves;
* `DerivedGeometry.ClassicalPrestack.hoCentre`: the induced morphism to the centre of the homotopy
  category of sheaves.

## Main results

* `DerivedGeometry.ClassicalPrestack.sectionMap_actEdge`: at a dg point an element acts by the
  value of the sheaf on its loop.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- The natural endomorphisms of the points that are constant on their algebras. -/
def baseCenter : Submonoid (CatCenter X.obj) where
  carrier := {β | ∀ a, X.p.map (β.app a) = 𝟙 _}
  one_mem' a := X.p.map_id a
  mul_mem' {β γ} hβ hγ a := by
    change X.p.map (γ.app a ≫ β.app a) = _
    rw [X.p.map_comp, hβ a, hγ a]
    exact Category.id_comp _

/-- The centre acts on the category of points. -/
def centreFunctor : SingleObj X.baseCenter × X.obj ⥤ X.obj where
  obj z := z.2
  map {z w} φ :=
    let β : X.baseCenter := φ.1
    β.1.app z.2 ≫ φ.2
  map_id z := Category.id_comp _
  map_comp {x y z} φ ψ := by
    let β : X.baseCenter := φ.1
    let γ : X.baseCenter := ψ.1
    change ((γ * β : X.baseCenter).1.app x.2 ≫ (φ.2 ≫ ψ.2)) = _
    change (β.1.app x.2 ≫ γ.1.app x.2) ≫ (φ.2 ≫ ψ.2) =
      (β.1.app x.2 ≫ φ.2) ≫ (γ.1.app y.2 ≫ ψ.2)
    simp only [Category.assoc]
    exact congrArg (β.1.app x.2 ≫ ·) ((γ.1.naturality_assoc φ.2 ψ.2).symm)

/-- The action keeps the algebras. -/
theorem centreFunctor_comp_p : X.centreFunctor ⋙ X.p = CategoryTheory.Prod.snd _ _ ⋙ X.p := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun z w φ => heq_of_eq ?_
  let β : X.baseCenter := φ.1
  change X.p.map (β.1.app z.2 ≫ φ.2) = X.p.map φ.2
  rw [X.p.map_comp, β.2 z.2]
  exact Category.id_comp _

/-- A chain of elements of the centre moves a chain of points. -/
def centreMove {d : SimplexCategoryᵒᵖ} (τ : (nerve (SingleObj X.baseCenter)).obj d)
    (x : X.points.obj d) : X.points.obj d :=
  Functor.prod' τ x ⋙ X.centreFunctor

theorem centreMove_pointsProjection {d : SimplexCategoryᵒᵖ}
    (τ : (nerve (SingleObj X.baseCenter)).obj d) (x : X.points.obj d) :
    X.pointsProjection.app d (X.centreMove τ x) = X.pointsProjection.app d x :=
  congrArg (Functor.prod' τ x ⋙ ·) X.centreFunctor_comp_p

/-- The nerve of the centre as endomorphisms of the de Rham prestack. -/
def centreMaps :
    nerve (SingleObj X.baseCenter) ⟶ SimplicialCategory.sHom (deRham X) (deRham X) where
  app n := ↾fun τ =>
    ⟨{ app := fun m f => ↾fun (z : (deRham X).points.obj m) =>
        (⟨(X.centreMove ((nerve (SingleObj X.baseCenter)).map f τ) z.1.1, z.1.2),
          (X.centreMove_pointsProjection _ _).trans z.2⟩ : (deRham X).points.obj m)
       naturality := fun {m m'} g f => by
        ext z
        refine Subtype.ext (Prod.ext ?_ rfl)
        change X.centreMove ((nerve (SingleObj X.baseCenter)).map (f ≫ g) τ) _ = _
        rfl },
      fun m f => rfl⟩
  naturality {n n'} g := by
    ext τ
    rfl

variable [Algebra ℚ k]

/-- The action of the centre on quasi-coherent sheaves on the de Rham prestack. -/
def centreAction :
    (Prestack.QCoh (deRham X) : SSet.{u + 1}) ⊗ nerve (SingleObj X.baseCenter) ⟶
      Prestack.QCoh (deRham X) :=
  (Prestack.QCoh (deRham X) : SSet.{u + 1}) ◁ X.centreMaps ≫
    Subcomplex.lift _ (Prestack.range_pullbackAction_le (deRham X) (deRham X))

omit [Algebra ℚ k] in
/-- A chain of units does not move points. -/
theorem centreMove_const {d : SimplexCategoryᵒᵖ} (x : X.points.obj d) :
    X.centreMove ((nerve (SingleObj X.baseCenter)).map (d.unop.const _ 0).op
      (InfinityCat.MonoidAction.basePoint X.baseCenter)) x = x :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _)

/-- The unit acts by the identity on sheaves. -/
theorem lift_basePoint_centreAction :
    CartesianMonoidalCategory.lift (𝟙 (Prestack.QCoh (deRham X) : SSet.{u + 1}))
        (SSet.const (InfinityCat.MonoidAction.basePoint X.baseCenter)) ≫ X.centreAction = 𝟙 _ := by
  ext n s
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  apply Functor.HomObj.ext
  funext m f
  ext x
  refine congrArg (fun z => s.1.1.1.app m f z) (Subtype.ext (Prod.ext (Subtype.ext
    (Prod.ext ?_ rfl)) rfl))
  change X.centreMove ((nerve (SingleObj X.baseCenter)).map f ((nerve (SingleObj X.baseCenter)).map
    (n.unop.const _ 0).op (InfinityCat.MonoidAction.basePoint X.baseCenter))) _ = _
  rw [← Functor.map_comp_apply, show (n.unop.const ⦋0⦌ 0).op ≫ f = (m.unop.const ⦋0⦌ 0).op from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  exact X.centreMove_const _

variable [Quasicategory (Prestack.QCoh (deRham X) : SSet.{u + 1})]

/-- The centre of the points acts on the homotopy category of sheaves. -/
def hoCentre : X.baseCenter →* CatCenter
    ((truncation 2).obj (Prestack.QCoh (deRham X) : SSet.{u + 1})).HomotopyCategory :=
  InfinityCat.MonoidAction.toCatCenter X.centreAction X.lift_basePoint_centreAction

omit [Quasicategory (Prestack.QCoh (deRham X) : SSet.{u + 1})] in
/-- At a dg point an element acts by the value of the sheaf on its loop. -/
theorem sectionMap_actEdge (β : X.baseCenter) (F : (Prestack.QCoh (deRham X) : SSet.{u + 1}) _⦋0⦌)
    (v : (Prestack.dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌)
    (e : (Prestack.dgPoints (deRham X) : SSet.{u + 1}) _⦋1⦌)
    (he : e.1.1.1.1 = ComposableArrows.mk₁ (β.1.app (v.1.1.1.1.obj 0)))
    (he₁ : e.1.1.1.2 = (animatedAlgebras k).σ 0 v.1.1.1.2)
    (he₂ : e.1.2 = (DGAlgebra k).σ 0 v.1.2) :
    (InfinityCat.MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction β F).edge.1.1.1.app
        (op ⦋1⦌) (𝟙 _) ((Prestack.dgPoints (deRham X) : SSet.{u + 1}).σ 0 v) =
      (Prestack.sectionMap (deRham X) F).app _ e := by
  refine congrArg₂ (fun f z => F.1.1.1.app (op ⦋1⦌) f z)
    (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) (Subtype.ext (Prod.ext (Subtype.ext
      (Prod.ext ?_ he₁.symm)) he₂.symm))
  rw [he]
  change X.centreMove ((nerve (SingleObj X.baseCenter)).map (𝟙 (op ⦋1⦌))
    (InfinityCat.MonoidAction.elementEdge β).edge) _ = _
  rw [Functor.map_id_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change β.1.app (v.1.1.1.1.obj 0) ≫ v.1.1.1.1.map (𝟙 0) = β.1.app (v.1.1.1.1.obj 0)
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

end DerivedGeometry.ClassicalPrestack

end
