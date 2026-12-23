import Canon.HigherCat.Core
import Canon.HigherCat.Cell
import Canon.HigherCat.NFold
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.InfinityCat.MappingVertices
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the space of objects

* The objects of an n-uple simplicial space are the vertices of its space of objects.
* A constant n-uple simplicial space has the constant value as its space of objects, and
  extension by a constant direction does not change the space of objects.
* The point, the `0`-cell, has exactly one object and the arrow, the `1`-cell in one direction,
  has exactly two.
* The morphism of the arrow is not invertible and is discarded: the space of objects of the
  arrow has two simplices in every degree, so it has no non-degenerate edge.
* The objects of a product of simplices, one in each direction, are the tuples of their vertices.
* In the complete Segal space of a category the space of objects is the nerve of the groupoid of
  isomorphisms, and in that of an infinity-category it is the core of the infinity-category.
* In a Segal space that is not complete the isomorphisms may be missing.
* Composition with the inclusion of the space of objects is a bijection from the maps of a
  simplicial set `K` to the space of objects of `X` onto the maps from the constant n-uple
  simplicial space at `K` to `X`, and `X` is essentially constant exactly when this inclusion is
  a weak homotopy equivalence at every level.
-/

namespace HigherCat

namespace CoreSanity

universe v u

open CategoryTheory Simplicial Opposite

variable {n : ℕ}

/-- The objects of an n-uple simplicial space are the vertices of its space of objects. -/
theorem obj_eq_core_vertices (X : NUpleSimplicialSpace.{u} n) : X.Obj = (X.core) _⦋0⦌ :=
  rfl

/-- The space of objects of a constant n-uple simplicial space is its value. -/
theorem core_const (K : SSet.{u}) : (NUpleSimplicialSpace.const n K).core = K :=
  rfl

/-- Extending by a constant direction does not change the space of objects. -/
theorem core_extension (X : NUpleSimplicialSpace.{u} n) : X.extension.core = X.core :=
  rfl

/-- The point, the `0`-cell, has exactly one object. -/
theorem core_cell_zero_unique (N : ℕ) : Nonempty (Unique ((representable.{0} (cellIndex N 0)).core
    _⦋0⦌)) := by
  have hs : ∀ i : Fin N, cellIndex N 0 i = ⦋0⦌ := fun i => by simp [cellIndex]
  refine ⟨⟨⟨ULift.up fun i => eqToHom (hs i).symm⟩, fun f => ?_⟩⟩
  obtain ⟨f⟩ := f
  congr 1
  funext i
  have hi : ∀ (b : SimplexCategory) (hb : b = ⦋0⦌) (g g' : (⦋0⦌ : SimplexCategory) ⟶ b),
      g = g' := by
    intro b hb g g'
    subst hb
    exact SimplexCategory.isTerminalZero.hom_ext _ _
  exact hi _ (hs i) _ _

/-- The vertex `j` of the arrow, as an object of the `1`-cell in one direction. -/
def arrowObject (j : Fin 2) : (representable.{0} (cellIndex 1 1)).core _⦋0⦌ :=
  ULift.up (Fin.cases (motive := fun i => zeroIndex 1 i ⟶ cellIndex 1 1 i)
    ((⦋0⦌ : SimplexCategory).const ⦋1⦌ j) (fun i => i.elim0))

/-- The arrow, the `1`-cell in one direction, has exactly two objects. -/
theorem core_cell_one_one_card : Nat.card ((representable.{0} (cellIndex 1 1)).core _⦋0⦌) = 2 := by
  let v : (representable.{0} (cellIndex 1 1)).core _⦋0⦌ → Fin 2 :=
    fun (f : ULift.{0} (zeroIndex 1 ⟶ cellIndex 1 1)) => (f.down 0).toOrderHom 0
  have hv : Function.Bijective v := by
    refine ⟨fun f g h => ?_, fun j => ⟨arrowObject j, rfl⟩⟩
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    congr 1
    funext i
    fin_cases i
    ext x
    fin_cases x
    exact congrArg Fin.val h
  exact (Nat.card_congr (Equiv.ofBijective v hv)).trans (by simp)

/-- The arrow has a morphism that is not invertible, and its space of objects discards it: in
every simplicial degree the space of objects of the `1`-cell in one direction has exactly two
simplices, the degenerate ones on the two objects, so it has no non-degenerate edge. -/
theorem core_cell_one_one_simplices_card (Δ : SimplexCategoryᵒᵖ) :
    Nat.card ((representable.{0} (cellIndex 1 1)).core.obj Δ) = 2 := by
  let v : (representable.{0} (cellIndex 1 1)).core.obj Δ → Fin 2 :=
    fun (f : ULift.{0} (zeroIndex 1 ⟶ cellIndex 1 1)) => (f.down 0).toOrderHom 0
  have hv : Function.Bijective v := by
    refine ⟨fun f g h => ?_, fun j => ⟨arrowObject j, rfl⟩⟩
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    congr 1
    funext i
    fin_cases i
    ext x
    fin_cases x
    exact congrArg Fin.val h
  exact (Nat.card_congr (Equiv.ofBijective v hv)).trans (by simp)

/-- The objects of the product of the simplices `Δ[a₁], …, Δ[a_n]`, one in each direction, are
the tuples of their vertices, and nothing joins them: the square has four objects. -/
theorem card_core_representable (a : Fin n → SimplexCategory) (Δ : SimplexCategoryᵒᵖ) :
    Nat.card ((representable.{0} a).core.obj Δ) = ∏ i, ((a i).len + 1) := by
  let v : (representable.{0} a).core.obj Δ → ∀ i, Fin ((a i).len + 1) :=
    fun (f : ULift.{0} (zeroIndex n ⟶ a)) i => (f.down i).toOrderHom 0
  have hv : Function.Bijective v := by
    refine ⟨fun f g h => ?_, fun w => ⟨ULift.up fun i => (⦋0⦌ : SimplexCategory).const (a i) (w i),
      rfl⟩⟩
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    congr 1
    funext i
    ext x
    fin_cases x
    exact congrArg Fin.val (congrFun h i)
  rw [Nat.card_congr (Equiv.ofBijective v hv), Nat.card_pi]
  simp

/-! ### Categories and infinity-categories -/

/-- The classification diagram of a category `C` is a complete Segal space, and its space of
objects is the nerve of the groupoid of `C`: the isomorphisms are kept, and all other morphisms
are discarded. -/
theorem isCompleteNFoldSegal_and_core_isoNerve (C : Type) [SmallCategory C] :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.ofSimplicial.obj (isoNerve C)) ∧
      Nonempty ((NUpleSimplicialSpace.ofSimplicial.obj (isoNerve C)).core ≅ nerve (Core C)) := by
  refine ⟨(NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).2
    (CobordismProgram.HalfDualizableTarget.isCompleteSegalSpace_classification C), ?_⟩
  let F : Core (Fin 1 ⥤ C) ⥤ Core C := ((evaluation (Fin 1) C).obj 0).core
  let G : Core C ⥤ Core (Fin 1 ⥤ C) := (Functor.const (Fin 1)).core
  have h : F ⋙ G = 𝟭 _ := by
    refine CategoryTheory.Functor.hext (fun X => congrArg Core.mk (ComposableArrows.ext₀ rfl))
      fun X Y f => ?_
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective X
    obtain ⟨y, rfl⟩ := ComposableArrows.mk₀_surjective Y
    refine heq_of_eq (Core.hom_ext (NatTrans.ext (funext fun i => ?_)))
    obtain rfl := Subsingleton.elim i 0
    rfl
  change Nonempty (nerve (Core (Fin 1 ⥤ C)) ≅ nerve (Core C))
  exact ⟨{  hom := nerveMap F
            inv := nerveMap G
            hom_inv_id := congrArg nerveMap h
            inv_hom_id := rfl }⟩

/-- The nerve of a category with discrete levels is a Segal space that is complete only when every
isomorphism is an identity. Its space of objects is the discrete set of the objects, so there the
other isomorphisms are missing. -/
theorem core_nerve_comp_const (C : Type u) [Category.{v} C] :
    (NUpleSimplicialSpace.ofSimplicial.obj
        (nerve C ⋙ SimplicialObject.const (Type (max u v)))).core =
      (SimplicialObject.const (Type (max u v))).obj ((nerve C) _⦋0⦌) :=
  rfl

/-- For an infinity-category `C`, a quasicategory, the space of objects of its classifying diagram
is the core of `C`, the simplicial subset of the simplices with invertible edges. -/
theorem nonempty_core_classifyingDiagram_iso (C : SSet.{u}) :
    Nonempty ((NUpleSimplicialSpace.ofSimplicial.obj (InfinityCat.classifyingDiagram C)).core ≅
      (InfinityCat.core C : SSet.{u})) :=
  ⟨{  hom := InfinityCat.coreMap (InfinityCat.evAt InfinityCat.unitToPoint.{u} C)
      inv := InfinityCat.coreMap (InfinityCat.constPoint C)
      hom_inv_id := (InfinityCat.coreMap_comp _ _).symm.trans
        ((congrArg InfinityCat.coreMap (InfinityCat.evAt_constPoint C)).trans
          (InfinityCat.coreMap_id _))
      inv_hom_id := (InfinityCat.coreMap_comp _ _).symm.trans
        ((congrArg InfinityCat.coreMap (InfinityCat.constPoint_evAt C)).trans
          (InfinityCat.coreMap_id _)) }⟩

/-! ### The universal property -/

/-- The inclusion of the space of objects: the map from the constant n-uple simplicial space at
the space of objects of `X` to `X` whose component at a multi-index `k` is the degeneracy map
from the level `(0, …, 0)` to the level `k`. -/
def coreInclusion (X : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.const n X.core ⟶ X where
  app k := X.map (toZero k.unop).op
  naturality k k' h := by
    change 𝟙 (X.obj (op (zeroIndex n))) ≫ X.map (toZero k'.unop).op =
      X.map (toZero k.unop).op ≫ X.map h
    rw [Category.id_comp, ← X.map_comp]
    exact congrArg X.map (Quiver.Hom.unop_inj
      (funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _))

/-- At the multi-index `(0, …, 0)` the inclusion of the space of objects is the identity. -/
theorem coreInclusion_app_zero (X : NUpleSimplicialSpace.{u} n) :
    (coreInclusion X).app (op (zeroIndex n)) = 𝟙 X.core := by
  have h : (toZero (zeroIndex n)).op = 𝟙 (op (zeroIndex n)) :=
    Quiver.Hom.unop_inj (funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _)
  change X.map (toZero (zeroIndex n)).op = 𝟙 (X.obj (op (zeroIndex n)))
  rw [h, X.map_id]

/-- The universal property of the space of objects: composition with its inclusion is a
bijection from the maps of a simplicial set `K` to the space of objects of `X` onto the maps
from the constant n-uple simplicial space at `K` to `X`. -/
theorem bijective_const_map_comp_coreInclusion (K : SSet.{u}) (X : NUpleSimplicialSpace.{u} n) :
    Function.Bijective fun f : K ⟶ X.core =>
      (Functor.const (Fin n → SimplexCategory)ᵒᵖ).map f ≫ coreInclusion X := by
  constructor
  · intro f f' h
    have h0 := congrArg (fun g => g.app (op (zeroIndex n))) h
    change f ≫ (coreInclusion X).app (op (zeroIndex n)) =
      f' ≫ (coreInclusion X).app (op (zeroIndex n)) at h0
    rw [coreInclusion_app_zero] at h0
    exact ((Category.comp_id f).symm.trans h0).trans (Category.comp_id f')
  · intro g
    refine ⟨g.app (op (zeroIndex n)), ?_⟩
    ext k : 2
    have h := g.naturality (toZero k.unop).op
    change 𝟙 K ≫ g.app k = g.app (op (zeroIndex n)) ≫ X.map (toZero k.unop).op at h
    rw [Category.id_comp] at h
    exact h.symm

/-- An n-uple simplicial space `X` is essentially constant, a model of an ∞-groupoid, exactly
when nothing is discarded in its space of objects: the inclusion of the space of objects is a
weak homotopy equivalence at every level. -/
theorem isEssentiallyConstant_iff_coreInclusion (X : NUpleSimplicialSpace.{u} n) :
    IsEssentiallyConstant X ↔
      ∀ k : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence ((coreInclusion X).app k) :=
  ⟨fun hX k => hX k.unop, fun h k => h (op k)⟩

end CoreSanity

end HigherCat
