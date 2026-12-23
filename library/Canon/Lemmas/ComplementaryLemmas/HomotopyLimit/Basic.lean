import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# Homotopy limits of infinity-categories

The limit of a diagram `D` of infinity-categories on a category `J`, in the form of Bousfield and
Kan: the natural families of functors from the nerves of the categories of objects over `x` to `D x`
that send every arrow to an equivalence (Lurie, *Higher topos theory*, Corollary 3.3.3.2).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits

noncomputable section

namespace ComplementaryLemmas.HomotopyLimit

variable {J : Type u} [Category.{u} J]

variable (J) in
/-- The diagram of the nerves of the categories of objects over `x`. -/
abbrev bkWeight : J ⥤ SSet.{u} := Over.mapFunctor J ⋙ nerveFunctor

/-- The functor complexes from the nerve of the objects over `x` to `D y`. -/
abbrev bkDiagram (D : J ⥤ SSet.{u}) : Jᵒᵖ ⥤ J ⥤ SSet.{u} :=
  (bkWeight J).op ⋙ internalHom ⋙ (Functor.whiskeringLeft _ _ _).obj D

/-- The functor at `x` that belongs to a vertex of the end of `bkDiagram D`. -/
def bkComponent {D : J ⥤ SSet.{u}} (v : (end_ (bkDiagram D)) _⦋0⦌) (x : J) :
    (bkWeight J).obj x ⟶ D.obj x :=
  lift (𝟙 _) (const (Y := (ihom ((bkWeight J).obj x)).obj (D.obj x))
    ((end_.π (bkDiagram D) x).app _ v)) ≫ (ihom.ev _).app _

/-- The simplices of the end of `bkDiagram D` whose vertices send every arrow to an equivalence. -/
def homotopyLimitSubcomplex (D : J ⥤ SSet.{u}) : (end_ (bkDiagram D)).Subcomplex where
  obj n := {σ | ∀ (g : ⦋0⦌ ⟶ n.unop) (x : J) (e : (bkWeight J).obj x _⦋1⦌),
    Nonempty ((Edge.mk' e).map (bkComponent ((end_ (bkDiagram D)).map g.op σ) x)).InvStruct}
  map f σ hσ g := by
    have h := hσ (g ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h

/-- The limit of a diagram of infinity-categories. -/
def homotopyLimit (D : J ⥤ SSet.{u}) : SSet.{u} := homotopyLimitSubcomplex D

end ComplementaryLemmas.HomotopyLimit

end
