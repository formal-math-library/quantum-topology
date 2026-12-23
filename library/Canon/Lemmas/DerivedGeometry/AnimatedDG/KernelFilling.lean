import Canon.Lemmas.DerivedGeometry.AnimatedDG.SphereFilling
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Lifting fillers along a surjection of simplicial abelian groups

Let `f : A ⟶ B` be a map of simplicial abelian groups that is surjective in every dimension.  A
simplex of `B` whose faces away from one vanish is the image of one with the same property, and
when `A` has vertex weights that keep the kernel of `f`, a simplex of `B` with lifts of its faces
that agree where they meet has a lift with those faces.

## Main results

* `DerivedGeometry.exists_preimage_horn`: lifts with vanishing faces away from one.
* `DerivedGeometry.VertexWeights.exists_preimage_faces_eq`: lifts with given faces.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B)

/-- Maps of simplicial abelian groups commute with the faces. -/
theorem app_δ_apply {n : ℕ} (j : Fin (n + 2)) (x : A _⦋n + 1⦌) :
    f.app (op ⦋n⦌) (A.δ j x) = B.δ j (f.app (op ⦋n + 1⦌) x) :=
  NatTrans.naturality_apply f (SimplexCategory.δ j).op x

/-- The kernel of a map of simplicial abelian groups. -/
noncomputable def kernelObject : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (f.app d).hom.ker
  map {d e} g := AddCommGrpCat.ofHom (((A.map g).hom.comp (f.app d).hom.ker.subtype).codRestrict _
    fun x => by
      refine (AddMonoidHom.mem_ker).2 ((NatTrans.naturality_apply f g x.1).trans ?_)
      exact (congrArg (B.map g).hom (AddMonoidHom.mem_ker.1 x.2)).trans (map_zero _))
  map_id d := by
    ext x
    exact ConcreteCategory.congr_hom (A.map_id d) x.1
  map_comp g h := by
    ext x
    exact ConcreteCategory.congr_hom (A.map_comp g h) x.1

/-- A horn of zeros in the image lifts to a simplex with the same vanishing faces. -/
theorem exists_preimage_horn {n : ℕ} (k : Fin (n + 2))
    (hf : Function.Surjective (f.app (op ⦋n + 1⦌))) {w : B _⦋n + 1⦌}
    (hw : ∀ j, j ≠ k → B.δ j w = 0) :
    ∃ y : A _⦋n + 1⦌, f.app _ y = w ∧ ∀ j, j ≠ k → A.δ j y = 0 := by
  obtain ⟨v, rfl⟩ := hf w
  let K := kernelObject f
  have hK : ∀ (j : Fin (n + 2)), j ≠ k → f.app _ (A.δ j v) = 0 := fun j hj =>
    (app_δ_apply f j v).trans (hw j hj)
  let x : Fin (n + 2) → K _⦋n⦌ := fun j =>
    if hj : j ≠ k then ⟨A.δ j v, hK j hj⟩ else 0
  have hx : IsHorn k x := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hj hi
      rw [show x j.succ = _ from dif_pos hj, show x i.castSucc = _ from dif_pos hi]
      exact Subtype.ext (isSphere_faces v i j hij)
  obtain ⟨y, hy⟩ := exists_horn_eq hx
  refine ⟨v - y.1, ?_, fun j hj => ?_⟩
  · rw [map_sub, show f.app _ y.1 = 0 from y.2, sub_zero]
  · rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val ((hy j hj).trans (dif_pos hj))).symm

namespace VertexWeights

variable {f} (W : VertexWeights A)
  (hW : ∀ (n : ℕ) (i : Fin (n + 1)) (x : A _⦋n⦌), f.app _ x = 0 → f.app _ (W.weight n i x) = 0)

/-- Weights that keep the kernel restrict to it. -/
noncomputable def kernelWeights : VertexWeights (kernelObject f) where
  weight n i := ((W.weight n i).comp (f.app (op ⦋n⦌)).hom.ker.subtype).codRestrict _
    fun x => hW n i x.1 x.2
  sum_weight n x := Subtype.ext
    ((map_sum (f.app (op ⦋n⦌)).hom.ker.subtype _ _).trans (W.sum_weight n x.1))
  δ_weight_self n j x := Subtype.ext (W.δ_weight_self n j x.1)
  δ_weight n j i x := Subtype.ext (W.δ_weight n j i x.1)

include W hW in
/-- A simplex of the image with compatible lifts of its faces lifts with these faces. -/
theorem exists_preimage_faces_eq {n : ℕ} (hf : Function.Surjective (f.app (op ⦋n + 1⦌)))
    {x : Fin (n + 2) → A _⦋n⦌} (hx : IsSphere x) {w : B _⦋n + 1⦌}
    (hw : ∀ j, f.app _ (x j) = B.δ j w) :
    ∃ y : A _⦋n + 1⦌, f.app _ y = w ∧ ∀ j, A.δ j y = x j := by
  obtain ⟨v, rfl⟩ := hf w
  let z : Fin (n + 2) → (kernelObject f) _⦋n⦌ := fun j => ⟨x j - A.δ j v, AddMonoidHom.mem_ker.2
    ((map_sub _ _ _).trans (sub_eq_zero.2 ((hw j).trans (app_δ_apply f j v).symm)))⟩
  have hz : IsSphere z := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij
      refine Subtype.ext ((map_sub (A.δ i).hom _ _).trans
        (Eq.trans ?_ (map_sub (A.δ j).hom _ _).symm))
      exact congrArg₂ (· - ·) (hx i j hij) (isSphere_faces v i j hij)
  obtain ⟨y, hy⟩ := (W.kernelWeights hW).exists_faces_eq hz
  refine ⟨v + y.1, ?_, fun j => ?_⟩
  · rw [map_add, show f.app _ y.1 = 0 from y.2, add_zero]
  · rw [map_add, show A.δ j y.1 = x j - A.δ j v from congrArg Subtype.val (hy j)]
    exact add_sub_cancel _ _

end VertexWeights

end DerivedGeometry
