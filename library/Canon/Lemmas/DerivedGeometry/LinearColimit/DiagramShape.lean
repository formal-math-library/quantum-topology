import Canon.Lemmas.DerivedGeometry.DGModule.LevelFibration
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramPush
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Elements of the complex of a diagram and maps between shapes over it

A simplex and a basis element of its module give an element of the normalised complex, zero when
the simplex is degenerate and a generator otherwise. A map of shapes over the diagram sends
elements to elements, and turns maps out of the complexes into a functor of the shapes.

* `DerivedGeometry.diagramElement`, with `DerivedGeometry.diagramElement_eq_zero` and
  `DerivedGeometry.diagramElement_val`.
* `DerivedGeometry.diagramComplexMapOf`, with `DerivedGeometry.diagramComplexMapOf_element`.
* `DerivedGeometry.diagramMapsFunctor`: the maps out of the complexes of the shapes over `K`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

variable {𝔄 : Type} [Category.{u} 𝔄] {K L M : SSet.{u}} (p : K ⟶ nerve 𝔄) {k : Type u}
  [Field k] (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The element of a simplex and a basis element of its module. -/
def diagramElement {n : ℕ} (i : DiagramBasis p W (op ⦋n⦌)) :
    (diagramComplex p W).toDGModule.carrier :=
  diagramComplexIncl p W n (diagramProj p W n (Finsupp.single i 1))

/-- Elements at degenerate simplices vanish. -/
theorem diagramElement_eq_zero {n : ℕ} {i : DiagramBasis p W (op ⦋n⦌)}
    (h : i.1 ∈ K.degenerate n) : diagramElement p W i = 0 := by
  have hz : diagramProj p W n (Finsupp.single i (1 : k)) = 0 := Finsupp.ext fun c =>
    Finsupp.single_eq_of_ne fun e => c.2 (show c.1.1 ∈ K.degenerate n from e ▸ h)
  exact (congrArg (diagramComplexIncl p W n) hz).trans (map_zero _)

/-- Elements at nondegenerate simplices are the generators. -/
theorem diagramElement_val {n : ℕ} (c : DiagramModuleCell p W n) :
    diagramElement p W c.1 = ((diagramComplex p W).gen ⟨n, c⟩).val := by
  refine (congrArg (diagramComplexIncl p W n) ?_).trans
    (Finsupp.mapDomain_single (f := diagramGenerator p W n))
  refine Eq.trans ?_ (LinearMap.congr_fun (diagramProj_diagramSect p W n) (Finsupp.single c 1))
  exact congrArg (diagramProj p W n) (Finsupp.mapDomain_single (f := Subtype.val)).symm

/-- The map of complexes sends elements to elements. -/
theorem diagramComplexMap_element (g : L ⟶ K) {n : ℕ}
    (i : DiagramBasis (g ≫ p) W (op ⦋n⦌)) :
    (diagramComplexMap p W g).toLinearMap (diagramElement (g ≫ p) W i) =
      diagramElement p W (diagramPushBasis p W g _ i) :=
  (diagramComplexMap_incl p W g _).trans (congrArg (diagramComplexIncl p W n)
    ((diagramCellPush_proj p W g _).trans
      (congrArg (diagramProj p W n) Finsupp.mapDomain_single)))

section Over

variable {q : L ⟶ nerve 𝔄} {r : M ⟶ nerve 𝔄} (g : L ⟶ K) (e : g ≫ p = q)

/-- A simplex and a basis element, pushed along a map of shapes over the diagram. -/
def diagramPushBasisOf (d : SimplexCategoryᵒᵖ) (i : DiagramBasis q W d) : DiagramBasis p W d :=
  diagramPushBasis p W g d (cast (congrArg (fun s => DiagramBasis s W d) e.symm) i)

theorem diagramPushBasisOf_fst {d : SimplexCategoryᵒᵖ} (i : DiagramBasis q W d) :
    (diagramPushBasisOf p W g e d i).1 = g.app d i.1 := by
  subst e
  rfl

/-- An element over the image of a simplex comes from one over the simplex. -/
theorem exists_diagramPushBasisOf {d : SimplexCategoryᵒᵖ} (τ : L.obj d)
    (b : DiagramBasis p W d) (h : b.1 = g.app d τ) :
    ∃ i : DiagramBasis q W d, i.1 = τ ∧ diagramPushBasisOf p W g e d i = b := by
  subst e
  obtain ⟨σ, b⟩ := b
  subst h
  exact ⟨⟨τ, b⟩, rfl, rfl⟩

/-- Pushing is injective over each simplex. -/
theorem diagramPushBasisOf_injective {d : SimplexCategoryᵒᵖ} {i j : DiagramBasis q W d}
    (h : i.1 = j.1)
    (h' : diagramPushBasisOf p W g e d i = diagramPushBasisOf p W g e d j) : i = j := by
  subst e
  obtain ⟨σ, b⟩ := i
  obtain ⟨τ, c⟩ := j
  obtain rfl : σ = τ := h
  exact congrArg (Sigma.mk σ) (eq_of_heq (Sigma.mk.inj_iff.1 h').2)

theorem diagramPushBasisOf_comp (h : M ⟶ L) (e' : h ≫ q = r) {d : SimplexCategoryᵒᵖ}
    (i : DiagramBasis r W d) :
    diagramPushBasisOf p W g e d (diagramPushBasisOf q W h e' d i) =
      diagramPushBasisOf p W (h ≫ g) (by rw [Category.assoc, e, e']) d i := by
  subst e e'
  rfl

/-- The map of complexes of a map of shapes over the diagram. -/
def diagramComplexMapOf :
    (diagramComplex q W).toDGModule ⟶ (diagramComplex p W).toDGModule :=
  eqToHom (congrArg (fun s => (diagramComplex s W).toDGModule) e.symm) ≫ diagramComplexMap p W g

theorem diagramComplexMapOf_element {n : ℕ} (i : DiagramBasis q W (op ⦋n⦌)) :
    (diagramComplexMapOf p W g e).toLinearMap (diagramElement q W i) =
      diagramElement p W (diagramPushBasisOf p W g e _ i) := by
  subst e
  exact diagramComplexMap_element p W g i

theorem diagramComplexMapOf_comp (h : M ⟶ L) (e' : h ≫ q = r) :
    diagramComplexMapOf q W h e' ≫ diagramComplexMapOf p W g e =
      diagramComplexMapOf p W (h ≫ g) (by rw [Category.assoc, e, e']) := by
  subst e e'
  exact (congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.id_comp _)).trans
    ((diagramComplexMap_comp p W g h).trans (Category.id_comp _).symm)

theorem diagramComplexMapOf_id :
    diagramComplexMapOf p W (𝟙 K) (Category.id_comp p) = 𝟙 _ :=
  (Category.id_comp _).trans (diagramComplexMap_id p W)

end Over

variable (T : SemifreeModule (groundAlgebra k).obj)

/-- The maps out of the complexes of the shapes over `K`. -/
def diagramMapsFunctor : (Over K)ᵒᵖ ⥤ SSet.{u} where
  obj C := DGModule.mapSpace (diagramComplex (C.unop.hom ≫ p) W) T ⋙ forget AddCommGrpCat.{u}
  map {C D} g := Functor.whiskerRight (DGModule.precompMap (diagramComplexMapOf (C.unop.hom ≫ p) W
    g.unop.left (by rw [← Category.assoc, Over.w])) T) (forget AddCommGrpCat.{u})
  map_id C := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun F => ?_
    refine (congrArg (fun φ : (diagramComplex (C.unop.hom ≫ p) W).toDGModule ⟶
      (diagramComplex (C.unop.hom ≫ p) W).toDGModule => DGModule.levelHom φ d ≫ F)
        (diagramComplexMapOf_id (C.unop.hom ≫ p) W)).trans ?_
    exact (congrArg (· ≫ F) DGModule.levelHom_id).trans (Category.id_comp F)
  map_comp {C D E} g g' := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun F => ?_
    refine Eq.trans (congrArg (fun φ : (diagramComplex (E.unop.hom ≫ p) W).toDGModule ⟶
      (diagramComplex (C.unop.hom ≫ p) W).toDGModule => DGModule.levelHom φ d ≫ F)
        (diagramComplexMapOf_comp (C.unop.hom ≫ p) W g.unop.left
          (by rw [← Category.assoc, Over.w]) g'.unop.left
          (by rw [← Category.assoc, Over.w])).symm) ?_
    exact (congrArg (· ≫ F) (DGModule.levelHom_comp _ _)).trans (Category.assoc _ _ _)

end DerivedGeometry
