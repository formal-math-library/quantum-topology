import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Functions on the simplices of a simplicial set

A homotopy between two maps `f` and `g` of simplicial sets `X ⟶ Y` shows that the pullbacks along
`f` and `g` of a cocycle on `Y`, a function on simplices killed by the alternating sum over the
faces, are cohomologous.

## Main results

* `SSet.exists_sub_eq_of_homotopy`, `SSet.eq_of_homotopy`: positive degrees and degree zero.
* `SSet.sum_comp_app`: the coboundary of a pullback.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

noncomputable section

universe u t

namespace SSet

variable {A : Type t} [AddCommGroup A]

variable (A) in
/-- The functions on a set with values in `A`, as a functor to the opposite of the category of
abelian groups. -/
def functionsOp : Type u ⥤ AddCommGrpCat.{max u t}ᵒᵖ where
  obj S := op (.of (S → A))
  map f := (AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun c x => c (f x)) fun _ _ => rfl)).op

variable {X Y : SSet.{u}} {f g : X ⟶ Y}

/-- The differential of the complex of functions is the alternating sum over the faces. -/
theorem unop_d_functionsOp {n : ℕ} (b : X _⦋n⦌ → A) (x : X _⦋n + 1⦌) :
    (((alternatingFaceMapComplex _).obj
      (((SimplicialObject.whiskering _ _).obj (functionsOp A)).obj X)).d (n + 1) n).unop.hom b x =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b (X.δ i x) := by
  let ev : ((((SimplicialObject.whiskering _ _).obj (functionsOp A)).obj X) _⦋n + 1⦌ ⟶
      (((SimplicialObject.whiskering _ _).obj (functionsOp A)).obj X) _⦋n⦌) →+ A :=
    AddMonoidHom.mk' (fun φ => φ.unop.hom b x) fun _ _ => rfl
  rw [alternatingFaceMapComplex_obj_d]
  exact (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul ev _ _)

/-- **Homotopic maps of simplicial sets** pull a cocycle of positive degree back to cohomologous
ones. -/
theorem exists_sub_eq_of_homotopy (H : Homotopy f g) {n : ℕ} {c : Y _⦋n + 1⦌ → A}
    (hc : ∀ y, ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • c (Y.δ i y) = 0) :
    ∃ b : X _⦋n⦌ → A, ∀ x : X _⦋n + 1⦌, c (f.app _ x) - c (g.app _ x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b (X.δ i x) := by
  let h := (H.toSimplicialObjectHomotopy.whiskerRight (functionsOp A)).toChainHomotopy
  have key := h.comm (n + 1)
  rw [dNext_eq h.hom (i' := n) rfl, prevD_eq h.hom (j' := n + 2) rfl] at key
  refine ⟨(h.hom n (n + 1)).unop.hom c, fun x => ?_⟩
  have key' : c (f.app _ x) = _ := congrFun (congrArg (fun φ => φ.unop.hom c) key) x
  have h0 : (((alternatingFaceMapComplex _).obj
      (((SimplicialObject.whiskering _ _).obj (functionsOp A)).obj Y)).d (n + 2)
        (n + 1)).unop.hom c = 0 := funext fun y => (unop_d_functionsOp c y).trans (hc y)
  rw [sub_eq_iff_eq_add, key']
  exact congrArg₂ (· + ·)
    ((congrArg₂ (· + ·) (unop_d_functionsOp ((h.hom n (n + 1)).unop.hom c) x)
      (congrFun ((congrArg (h.hom (n + 1) (n + 2)).unop.hom h0).trans (map_zero _)) x)).trans
        (add_zero _)) rfl

/-- Homotopic maps of simplicial sets pull a cocycle of degree zero back to the same one. -/
theorem eq_of_homotopy (H : Homotopy f g) {c : Y _⦋0⦌ → A}
    (hc : ∀ y, ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • c (Y.δ i y) = 0) (x : X _⦋0⦌) :
    c (f.app _ x) = c (g.app _ x) := by
  have h := hc (H.toSimplicialObjectHomotopy.h 0 x)
  have h₀ := ConcreteCategory.congr_hom (H.toSimplicialObjectHomotopy.h_zero_comp_δ_zero 0) x
  have h₁ := ConcreteCategory.congr_hom (H.toSimplicialObjectHomotopy.h_last_comp_δ_last 0) x
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul,
    ← sub_eq_add_neg, sub_eq_zero] at h
  exact (congrArg c h₁).symm.trans (h.symm.trans (congrArg c h₀))

/-- The coboundary of the values of a cochain at the images of the simplices. -/
theorem sum_comp_app (f : X ⟶ Y) {n : ℕ} (c : Y _⦋n⦌ → A) (x : X _⦋n + 1⦌) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c (f.app _ (X.δ i x)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c (Y.δ i (f.app _ x)) :=
  Finset.sum_congr rfl fun i _ => by rw [δ_naturality_apply]

end SSet
