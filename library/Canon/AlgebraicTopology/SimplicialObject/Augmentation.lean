/-
Augmenting simplicial objects: over connected components, and over a terminal object.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Augmentations by connected components and by the terminal object

The functor which forgets the augmentation of an augmented simplicial set has a left adjoint and a
right adjoint.  The left adjoint augments a simplicial set over its set of connected components,
and the right adjoint augments it over a point.  The latter construction only needs a terminal
object, so it is carried out for simplicial objects in any category that has one.

## Main definitions

* `SSet.augmentπ₀`: the augmentation of a simplicial set over its connected components.
* `CategoryTheory.SimplicialObject.trivAugmentation`: the augmentation of a simplicial object over
  the terminal object.
* `CategoryTheory.CosimplicialObject.IsUnaugmentable`: the condition on a cosimplicial object that
  its two cofaces from degree zero to degree one have an initial equalizer.
-/

universe v u

open CategoryTheory
open Limits Opposite Simplicial TypeCat

namespace SSet

/-- The vertices of a simplex all belong to one connected component, because any two of them are
joined by an edge of that simplex. -/
theorem π₀_mk_map_const_eq
    (K : SSet.{u}) {d : ℕ} {i j : Fin (d + 1)}
    (hij : i ≤ j) (σ : K _⦋d⦌) :
    π₀.mk (K.map
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ) =
      π₀.mk (K.map
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op σ) := by
  -- a face of the edge from `i` to `j` is the restriction of `σ` along the composite operator
  have corner (k : Fin 2) (f : ⦋0⦌ ⟶ ⦋d⦌)
      (hf : SimplexCategory.δ k ≫ SimplexCategory.mkOfLe i j hij = f) :
      K.δ k (K.map (SimplexCategory.mkOfLe i j hij).op σ) = K.map f.op σ := by
    subst hf
    exact (ConcreteCategory.congr_hom
      (K.map_comp (SimplexCategory.mkOfLe i j hij).op (SimplexCategory.δ k).op) σ).symm
  have path := π₀.sound (Edge.mk' (K.map (SimplexCategory.mkOfLe i j hij).op σ))
  rw [corner 0 _ (SimplexCategory.eq_const_of_zero _),
    corner 1 _ (SimplexCategory.eq_const_of_zero _)] at path
  exact path

/-- The functor augmenting each simplicial set over its set of connected components.  A simplex is
sent to the component containing its vertices. -/
@[simps]
def augmentπ₀ :
    SSet.{u} ⥤ Augmented.{u} where
  obj K := K.augment (π₀ K) (↾π₀.mk) fun c f g => by
    ext σ
    change π₀.mk (K.map f.op σ) = π₀.mk (K.map g.op σ)
    rw [SimplexCategory.eq_const_of_zero f, SimplexCategory.eq_const_of_zero g]
    obtain hle | hle := le_total (f.toOrderHom 0) (g.toOrderHom 0)
    · exact π₀_mk_map_const_eq K hle σ
    · exact (π₀_mk_map_const_eq K hle σ).symm
  map α :=
    { left := α
      right := ↾(mapπ₀ α)
      w := by
        ext c σ
        have commutes := ConcreteCategory.congr_hom
          (α.naturality (SimplexCategory.const ⦋0⦌ c.unop 0).op) σ
        exact (congrArg π₀.mk commutes).symm }
  map_id K := by
    refine SimplicialObject.Augmented.hom_ext _ _ rfl ?_
    ext c
    exact mapπ₀_id_apply c
  map_comp α β := by
    refine SimplicialObject.Augmented.hom_ext _ _ rfl ?_
    ext c
    exact mapπ₀_comp_apply α β c

end SSet

namespace CategoryTheory

namespace SimplicialObject

/-- The **trivial augmentation** of a simplicial object: nothing changes in degrees `≥ 0`, the
terminal object is placed in degree `-1`, and the augmentation is the unique map to it.  In the
case of simplicial sets, degree `-1` is a one-point set.  This functor is right adjoint to the one
forgetting the augmentation; in other words, it is right Kan extension along the inclusion of `Δ`
in the augmented simplex category.

Original citation: Riehl (2014), Categorical homotopy theory, p.21.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.1.3;
Ramero, ∞-Categories and Homotopical Algebra
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.506.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.1.3;
Ramero, ∞-Categories and Homotopical Algebra
Convention: the construction is made for simplicial objects in any category with a terminal object, and augmented objects are Mathlib's comma category, which is equivalent to presheaves on the augmented simplex category. -/
@[simps]
noncomputable def trivAugmentation
    (D : Type u) [Category.{v} D] [HasTerminal D] :
    SimplicialObject D ⥤ Augmented D where
  obj S := S.augmentOfIsTerminal terminalIsTerminal
  map α :=
    { left := α
      right := 𝟙 (⊤_ D)
      w := by
        refine NatTrans.ext (funext fun _ => ?_)
        exact terminalIsTerminal.hom_ext _ _ }
  map_id _ := by
    refine Augmented.hom_ext _ _ ?_ ?_ <;> rfl
  map_comp _ _ := by
    refine Augmented.hom_ext _ _ rfl ?_
    exact terminalIsTerminal.hom_ext _ _

end SimplicialObject

namespace CosimplicialObject

/-- A cosimplicial object is called unaugmentable if the pair of cofaces from degree `0` to degree
`1` admits an equalizer whose underlying object is initial.  Any object with compatible maps to all
degrees then has these maps factoring through the initial object. -/
def IsUnaugmentable
    {D : Type u} [Category.{v} D]
    (Y : CosimplicialObject D) : Prop :=
  ∃ c : Fork (Y.δ (0 : Fin 2)) (Y.δ 1),
    Nonempty (IsLimit c) ∧ Nonempty (IsInitial c.pt)

end CosimplicialObject

end CategoryTheory
