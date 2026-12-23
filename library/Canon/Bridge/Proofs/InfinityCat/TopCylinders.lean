/-
Cylinders and joins of chains continued by greatest elements.
-/
import Canon.Bridge.Proofs.InfinityCat.TopChains
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Edge
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.CategoryTheory.Products.Basic

/-!
# Cylinders of chains continued by greatest elements

A map out of the nerve of an ordered set with two greatest elements added one after the other
gives a map to the slice over the image of the last edge.  A map out of the nerve of the product
of `{0, 1}` with an ordered set with a greatest element added gives a cylinder on the nerve of the
ordered set in the slice over the image of the last element, which joins the restrictions to the
two ends.

## Main definitions and results

* `Canon.RelativeExtension.ofDoubleTopChains` and its restrictions to the two vertices
* `SSet.overVertex.ofTopCylinder` and its restrictions to the two ends
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

noncomputable section

namespace SSet

variable {T : Type u} [Preorder T]

/-- A chain continued by two greatest elements. -/
abbrev doubleTopChain {m : ℕ} (t : ComposableArrows T m) :
    ComposableArrows (WithTop (WithTop T)) (m + 1 + 1) :=
  topChain (topChain t)

theorem doubleTopChain_obj_left {m : ℕ} (t : ComposableArrows T m) (i : Fin (m + 1)) :
    (doubleTopChain t).obj i.castSucc.castSucc = ((t.obj i : WithTop T) : WithTop (WithTop T)) := by
  rw [topChain_obj_castSucc, topChain_obj_castSucc]

theorem doubleTopChain_obj_middle {m : ℕ} (t : ComposableArrows T m) :
    (doubleTopChain t).obj (Fin.last (m + 1)).castSucc =
      ((⊤ : WithTop T) : WithTop (WithTop T)) := by
  rw [topChain_obj_castSucc, topChain_obj_last]

end SSet

namespace Canon.RelativeExtension

open RelativeJoin SSet

variable {T : Type u} [Preorder T] {X : SSet.{u}} {P : X _⦋0⦌ → Prop}
  (M : nerve (WithTop (WithTop T)) ⟶ X) {e : X _⦋1⦌}
  (he : M.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (le_top :
    ((⊤ : WithTop T) : WithTop (WithTop T)) ≤ ⊤))) = e)
  (hP : ∀ t : T, P (M.app (op ⦋0⦌) (ComposableArrows.mk₀ ((t : WithTop T) : WithTop (WithTop T)))))

/-- The chains continued by two greatest elements, in the slice over the image of the last
edge. -/
def ofDoubleTopChains : nerve T ⟶ overSimplex P e where
  app m := ↾fun t ↦ ⟨M.app (op ⦋m.unop.len + 1 + 1⦌) (doubleTopChain t), by
    refine ⟨(NatTrans.naturality_apply M _ _).symm.trans (Eq.trans ?_ he), fun i ↦ ?_⟩
    · refine congrArg (M.app (op ⦋1⦌)) (preorderChain_ext fun j ↦ ?_)
      show (doubleTopChain t).obj (right (m := m.unop.len) (n := 1) j) = _
      fin_cases j
      · exact (congrArg (doubleTopChain t).obj (Fin.ext rfl :
          right (m := m.unop.len) (n := 1) 0 = (Fin.last (m.unop.len + 1)).castSucc)).trans
          (doubleTopChain_obj_middle t)
      · exact topChain_obj_last _
    · refine (congrArg P ((NatTrans.naturality_apply M _ _).symm.trans
        (congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_)))).mpr (hP (t.obj i))
      exact doubleTopChain_obj_left t i⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (by
    refine Eq.trans (congrArg (M.app _) ?_) (NatTrans.naturality_apply M _ _)
    refine preorderChain_ext fun z ↦ ?_
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m'.unop.len) (n := 1) z
    · exact (doubleTopChain_obj_left _ i).trans (((congrArg (doubleTopChain t).obj
        (joinFun_left g.unop i)).trans (doubleTopChain_obj_left t _)).symm)
    · refine Eq.trans ?_ (congrArg (doubleTopChain t).obj (joinFun_right g.unop i)).symm
      fin_cases i
      · exact ((congrArg (doubleTopChain _).obj (Fin.ext rfl :
          right (m := m'.unop.len) (n := 1) 0 = (Fin.last _).castSucc)).trans
          (doubleTopChain_obj_middle _)).trans ((congrArg (doubleTopChain t).obj (Fin.ext rfl :
            right (m := m.unop.len) (n := 1) 0 = (Fin.last _).castSucc)).trans
          (doubleTopChain_obj_middle t)).symm
      · exact (topChain_obj_last _).trans (topChain_obj_last _).symm)

/-- At an end of the edge the chains continued by two greatest elements are those of one of
them. -/
theorem ofDoubleTopChains_toSlice (v : Fin 2) {f : WithTop T → WithTop (WithTop T)}
    (hf : Monotone f) (hf₀ : ∀ t : T, f t = ((t : WithTop T) : WithTop (WithTop T)))
    (hf₁ : f ⊤ = if v = 0 then ((⊤ : WithTop T) : WithTop (WithTop T)) else ⊤)
    {m : SimplexCategoryᵒᵖ} (t : (nerve T).obj m) :
    ((ofDoubleTopChains M he hP ≫ toSlice P e v).app m t).1.1 =
      (nerveMap hf.functor ≫ M).app (op ⦋m.unop.len + 1⦌) (topChain t) := by
  refine (NatTrans.naturality_apply M _ _).symm.trans (congrArg (M.app _) ?_)
  refine preorderChain_ext fun z ↦ ?_
  show (doubleTopChain t).obj (rightFun (a := m.unop) (k := 0) (vertexMap v) z) =
    f ((topChain t).obj z)
  induction z using Fin.lastCases with
  | last =>
    refine Eq.trans ?_ ((congrArg f (topChain_obj_last t)).trans hf₁).symm
    refine (congrArg (doubleTopChain t).obj
      ((congrArg (rightFun (a := m.unop) (k := 0) (vertexMap v))
      (Fin.ext rfl : (Fin.last (m.unop.len + 1) : Fin (m.unop.len + 0 + 1 + 1)) =
        right (m := m.unop.len) (n := 0) 0)).trans (rightFun_right _ 0))).trans ?_
    fin_cases v
    · exact (congrArg (doubleTopChain t).obj (Fin.ext rfl :
        right (m := m.unop.len) (n := 1) 0 = (Fin.last (m.unop.len + 1)).castSucc)).trans
        (doubleTopChain_obj_middle t)
    · exact topChain_obj_last _
  | cast i =>
    refine Eq.trans ?_ ((congrArg f (topChain_obj_castSucc t i)).trans (hf₀ _)).symm
    exact (congrArg (doubleTopChain t).obj (rightFun_left (k := 0) (vertexMap v) i)).trans
      (doubleTopChain_obj_left t i)

end Canon.RelativeExtension

namespace SSet

variable {T : Type u} [Preorder T]

/-- A chain continued by the greatest element and a simplex of `Δ[1]` continued by `1`. -/
def topCylinderChain {m : SimplexCategoryᵒᵖ} (z : (nerve T ⊗ Δ[1]).obj m) :
    ComposableArrows (Fin 2 × WithTop T) (m.unop.len + 1) :=
  Functor.prod'
    (Monotone.functor (f := fun i ↦ Fin.lastCases (motive := fun _ ↦ Fin 2) 1
      (fun i ↦ (stdSimplex.objEquiv z.2).toOrderHom i) i) fun i j hij ↦ by
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
          | cast i =>
            simp only [Fin.lastCases_castSucc]
            exact (stdSimplex.objEquiv z.2).toOrderHom.monotone
              (Fin.castSucc_le_castSucc_iff.1 hij))
    (topChain z.1)

theorem topCylinderChain_obj_last {m : SimplexCategoryᵒᵖ} (z : (nerve T ⊗ Δ[1]).obj m) :
    (topCylinderChain z).obj (Fin.last _) = (1, ⊤) :=
  Prod.ext (Fin.lastCases_last (motive := fun _ ↦ Fin 2)) (topChain_obj_last z.1)

theorem topCylinderChain_obj_castSucc {m : SimplexCategoryᵒᵖ} (z : (nerve T ⊗ Δ[1]).obj m)
    (i : Fin (m.unop.len + 1)) :
    (topCylinderChain z).obj i.castSucc =
      ((stdSimplex.objEquiv z.2).toOrderHom i, (z.1.obj i : WithTop T)) :=
  Prod.ext (Fin.lastCases_castSucc (motive := fun _ ↦ Fin 2) i)
    (topChain_obj_castSucc z.1 i)

/-- Chains in the product of `{0, 1}` and an ordered set with the same members are equal. -/
theorem cylinderChain_ext {n : ℕ} {c c' : ComposableArrows (Fin 2 × WithTop T) n}
    (h : ∀ i, c.obj i = c'.obj i) : c = c' :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

namespace overVertex

variable {X : SSet.{u}} (M : nerve (Fin 2 × WithTop T) ⟶ X) {x : X _⦋0⦌}
  (hx : M.app (op ⦋0⦌) (ComposableArrows.mk₀ (1, ⊤)) = x)

/-- The cylinder on the chains in the slice over the image of the last element. -/
def ofTopCylinder : nerve T ⊗ Δ[1] ⟶ overVertex x where
  app m := ↾fun z ↦ ⟨M.app (op ⦋m.unop.len + 1⦌) (topCylinderChain z), by
    refine (NatTrans.naturality_apply M _ _).symm.trans (Eq.trans ?_ hx)
    exact congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ (topCylinderChain_obj_last z))⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
    refine Eq.trans (congrArg (M.app _) ?_) (NatTrans.naturality_apply M _ _)
    refine cylinderChain_ext fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      exact (topCylinderChain_obj_last _).trans (((congrArg (topCylinderChain z).obj
        (extendLast_last g.unop)).trans (topCylinderChain_obj_last z)).symm)
    | cast i =>
      exact (topCylinderChain_obj_castSucc _ i).trans (((congrArg (topCylinderChain z).obj
        (extendLast_castSucc g.unop i)).trans (topCylinderChain_obj_castSucc z _)).symm))

/-- The vertices of the cylinder are the images of the vertices. -/
theorem ofTopCylinder_forget_vertex (z : (nerve T ⊗ Δ[1]) _⦋0⦌) :
    (forget x).app (op ⦋0⦌) ((ofTopCylinder M hx).app (op ⦋0⦌) z) =
      M.app (op ⦋0⦌) (ComposableArrows.mk₀
        ((stdSimplex.objEquiv z.2).toOrderHom 0, (z.1.obj 0 : WithTop T))) :=
  (NatTrans.naturality_apply M _ _).symm.trans
    (congrArg (M.app _) (ComposableArrows.ext₀ (topCylinderChain_obj_castSucc z 0)))

/-- At an end the cylinder is the map of the chains along the element of `{0, 1}`, continued by
`1`. -/
theorem ι_comp_ofTopCylinder_app (v : Fin 2) {f : WithTop T ⥤ Fin 2 × WithTop T}
    (hf₀ : ∀ t : T, f.obj t = (v, (t : WithTop T))) (hf₁ : f.obj ⊤ = (1, ⊤))
    {m : SimplexCategoryᵒᵖ} (t : (nerve T).obj m) :
    ((ofTopCylinder M hx).app m (t, stdSimplex.const 1 v _)).1 =
      (nerveMap f ≫ M).app (op ⦋m.unop.len + 1⦌) (topChain t) := by
  refine congrArg (M.app _) (cylinderChain_ext fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last =>
    exact (topCylinderChain_obj_last _).trans
      ((congrArg f.obj (topChain_obj_last t)).trans hf₁).symm
  | cast i =>
    exact (topCylinderChain_obj_castSucc _ i).trans
      ((congrArg f.obj (topChain_obj_castSucc t i)).trans (hf₀ _)).symm

end overVertex

end SSet
