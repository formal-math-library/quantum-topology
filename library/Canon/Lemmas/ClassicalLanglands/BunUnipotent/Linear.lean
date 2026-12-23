/-
Linear equations with finite-dimensional kernel and cokernel, over every algebra.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Linear equations over every algebra

A linear map `D : U → V` over a field with finite-dimensional kernel and cokernel is split by
finitely many coordinates: `LinearSolver D`. Its identities are identities of linear maps, so
they solve `D u = c` in `A ⊗ U` for every algebra `A`, naturally in `A`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

variable {k : Type u} [Field k] {U V W : Type u} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] {A B C : CommAlgCat.{u} k}

/-- Change of algebra on a vector functor. -/
abbrev tensorMap (V : Type u) [AddCommGroup V] [Module k V] (f : A ⟶ B) :
    A ⊗[k] V →ₗ[k] B ⊗[k] V :=
  LinearMap.rTensor V f.hom.toLinearMap

/-- Change of algebra along an identity. -/
theorem tensorMap_id (x : A ⊗[k] V) : tensorMap V (𝟙 A) x = x := by
  simp [tensorMap, LinearMap.rTensor_id]

/-- Changes of algebra compose. -/
theorem tensorMap_comp (f : A ⟶ B) (g : B ⟶ C) (x : A ⊗[k] V) :
    tensorMap V (f ≫ g) x = tensorMap V g (tensorMap V f x) := by
  simp [tensorMap, ← LinearMap.rTensor_comp_apply]

/-- Change of algebra commutes with linear maps. -/
theorem tensorMap_lTensor (f : A ⟶ B) (D : U →ₗ[k] V) (x : A ⊗[k] U) :
    tensorMap V f (D.lTensor A x) = D.lTensor B (tensorMap U f x) := by
  simp [tensorMap, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

/-- The coordinate of an element of `A ⊗ V` in the direction of a functional. -/
def coord (e : V →ₗ[k] k) : A ⊗[k] V →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ e.lTensor A

/-- The coordinate of a pure tensor. -/
@[simp] theorem coord_tmul (e : V →ₗ[k] k) (a : A) (v : V) : coord e (a ⊗ₜ v) = e v • a := by
  simp [coord]

/-- Coordinates are natural in the algebra. -/
theorem coord_tensorMap (e : V →ₗ[k] k) (f : A ⟶ B) (x : A ⊗[k] V) :
    coord e (tensorMap V f x) = f (coord e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [tensorMap]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The element of `A ⊗ V` with given coordinates in a finite family of vectors. -/
def combine {n : ℕ} (w : Fin n → V) (y : Fin n → A) : A ⊗[k] V := ∑ i, y i ⊗ₜ[k] w i

/-- Combinations are natural in the algebra. -/
theorem tensorMap_combine {n : ℕ} (w : Fin n → V) (f : A ⟶ B) (y : Fin n → A) :
    tensorMap V f (combine w y) = combine w (fun i ↦ f (y i)) := by
  simp [combine, map_sum, tensorMap]

/-- Coordinates of a combination. -/
theorem coord_combine {n : ℕ} {w : Fin n → V} {e : Fin n → (V →ₗ[k] k)}
    (h : ∀ i j, e i (w j) = if i = j then 1 else 0) (y : Fin n → A) (i : Fin n) :
    coord (e i) (combine w y) = y i := by
  simp [combine, map_sum, h, ite_smul]

/-- A splitting of `D : U → V` by `n` coordinates on the kernel and `h` on the cokernel. -/
structure LinearSolver (D : U →ₗ[k] V) (n h : ℕ) where
  /-- A basis of the kernel. -/
  ker : Fin n → U
  /-- Coordinates on the kernel, extended to `U`. -/
  kerCoord : Fin n → (U →ₗ[k] k)
  /-- An inverse of `D` up to kernel and cokernel. -/
  inv : V →ₗ[k] U
  /-- Vectors spanning a complement of the image. -/
  coker : Fin h → V
  /-- Coordinates on the cokernel. -/
  cokerCoord : Fin h → (V →ₗ[k] k)
  kerCoord_ker : ∀ i j, kerCoord i (ker j) = if i = j then 1 else 0
  map_ker : ∀ j, D (ker j) = 0
  eq_inv_add : ∀ x, x = inv (D x) + ∑ i, kerCoord i x • ker i
  cokerCoord_coker : ∀ i j, cokerCoord i (coker j) = if i = j then 1 else 0
  cokerCoord_map : ∀ i x, cokerCoord i (D x) = 0
  eq_map_inv_add : ∀ v, v = D (inv v) + ∑ i, cokerCoord i v • coker i

/-- Every map with finite-dimensional kernel and cokernel can be split. -/
theorem exists_linearSolver (D : U →ₗ[k] V) [FiniteDimensional k (LinearMap.ker D)]
    [FiniteDimensional k (V ⧸ LinearMap.range D)] :
    Nonempty (LinearSolver D (Module.finrank k (LinearMap.ker D))
      (Module.finrank k (V ⧸ LinearMap.range D))) := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker D).subtype
    (Submodule.ker_subtype _)
  obtain ⟨Q, hQ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range D).subtype
    (Submodule.ker_subtype _)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.rangeRestrict
    (LinearMap.range_rangeRestrict D)
  have hP' (x : LinearMap.ker D) : P x = x := LinearMap.congr_fun hP x
  have hQ' (x : LinearMap.range D) : Q x = x := LinearMap.congr_fun hQ x
  have hs' (x : LinearMap.range D) : D (s x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  let bK := Module.finBasis k (LinearMap.ker D)
  let bC := Module.finBasis k (V ⧸ LinearMap.range D)
  let lift (c : V ⧸ LinearMap.range D) : V :=
    c.out - (Q c.out : LinearMap.range D)
  let cw (i) : V := lift (bC i)
  let T : V →ₗ[k] V := LinearMap.id - (LinearMap.range D).subtype ∘ₗ Q
  have hT (v : V) : T v = v - (Q v : V) := rfl
  have hT0 (v : V) (hv : Submodule.Quotient.mk (p := LinearMap.range D) v = 0) : T v = 0 := by
    rw [Submodule.Quotient.mk_eq_zero] at hv
    rw [hT, hQ' ⟨v, hv⟩, sub_self]
  have hTw (v : V) : T v = ∑ i, bC.coord i (Submodule.Quotient.mk v) • cw i := by
    have h1 : T (v - ∑ i, bC.coord i (Submodule.Quotient.mk v) • (bC i).out) = 0 := by
      refine hT0 _ ?_
      simp only [← Submodule.mkQ_apply, map_sub, map_sum, map_smul, Module.Basis.coord_apply]
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_out, bC.sum_repr, sub_self]
    rw [map_sub, sub_eq_zero, map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, hT]
  refine ⟨{
    ker := fun i ↦ bK i
    kerCoord := fun i ↦ bK.coord i ∘ₗ P
    inv := (LinearMap.id - (LinearMap.ker D).subtype ∘ₗ P) ∘ₗ s ∘ₗ Q
    coker := cw
    cokerCoord := fun i ↦ bC.coord i ∘ₗ (LinearMap.range D).mkQ
    kerCoord_ker := fun i j ↦ by simp [hP', Finsupp.single_apply, eq_comm]
    map_ker := fun j ↦ LinearMap.mem_ker.mp (bK j).2
    eq_inv_add := fun x ↦ ?_
    cokerCoord_coker := fun i j ↦ ?_
    cokerCoord_map := fun i x ↦ ?_
    eq_map_inv_add := fun v ↦ ?_ }⟩
  · have hd : D (s (Q (D x)) - x) = 0 := by
      rw [map_sub, hQ' ⟨D x, LinearMap.mem_range_self D x⟩, hs', sub_self]
    have e : (P (s (Q (D x)) - x) : U) = s (Q (D x)) - x :=
      congrArg Subtype.val (hP' ⟨_, LinearMap.mem_ker.mpr hd⟩)
    have e2 : ∑ i, bK.coord i (P x) • (bK i : U) = (P x : U) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.coord_apply] using
        congrArg Subtype.val (bK.sum_repr (P x))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.subtype_apply, e2]
    rw [map_sub, Submodule.coe_sub] at e
    rw [eq_add_of_sub_eq e]; abel
  · have e0 : (LinearMap.range D).mkQ (Q (bC j).out : V) = 0 := by simp
    simp only [cw, lift, LinearMap.comp_apply, map_sub, e0]
    simp [Finsupp.single_apply, eq_comm]
  · have : (LinearMap.range D).mkQ (D x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self D x)
    rw [LinearMap.comp_apply, this, map_zero]
  · have hd (x : U) : D (x - (P x : U)) = D x := by
      rw [map_sub, LinearMap.mem_ker.mp (P x).2, sub_zero]
    have := hTw v
    rw [hT] at this
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.subtype_apply, hd, hs', Submodule.mkQ_apply] at this ⊢
    rw [← this]; abel

namespace LinearSolver

variable {D : U →ₗ[k] V} {n h : ℕ} (S : LinearSolver D n h)

/-- The splitting of the source over every algebra. -/
theorem eq_inv_add_combine (x : A ⊗[k] U) :
    x = S.inv.lTensor A (D.lTensor A x) + combine S.ker (fun i ↦ coord (S.kerCoord i) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [combine]
  | tmul a v =>
    conv_lhs => rw [S.eq_inv_add v]
    simp [combine, tmul_add, tmul_sum, smul_tmul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [combine, map_add, add_tmul, Finset.sum_add_distrib]
    abel

/-- The splitting of the target over every algebra. -/
theorem eq_map_inv_add_combine (c : A ⊗[k] V) :
    c = D.lTensor A (S.inv.lTensor A c) +
      combine S.coker (fun i ↦ coord (S.cokerCoord i) c) := by
  induction c using TensorProduct.induction_on with
  | zero => simp [combine]
  | tmul a v =>
    conv_lhs => rw [S.eq_map_inv_add v]
    simp [combine, tmul_add, tmul_sum, smul_tmul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [combine, map_add, add_tmul, Finset.sum_add_distrib]
    abel

/-- The image has no cokernel coordinates. -/
theorem coord_map (i : Fin h) (x : A ⊗[k] U) : coord (S.cokerCoord i) (D.lTensor A x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [S.cokerCoord_map]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Combinations of the kernel basis are in the kernel. -/
theorem map_combine_ker (y : Fin n → A) : D.lTensor A (combine S.ker y) = 0 := by
  simp [combine, map_sum, S.map_ker]

/-- The solution of `D u = c` with kernel coordinates `y`. -/
def solution (c : A ⊗[k] V) (y : Fin n → A) : A ⊗[k] U :=
  S.inv.lTensor A c - combine S.ker (fun i ↦ coord (S.kerCoord i) (S.inv.lTensor A c)) +
    combine S.ker y

/-- The solution is natural. -/
theorem tensorMap_solution (f : A ⟶ B) (c : A ⊗[k] V) (y : Fin n → A) :
    tensorMap U f (S.solution c y) = S.solution (tensorMap V f c) (fun i ↦ f (y i)) := by
  simp only [solution, map_add, map_sub, tensorMap_combine, tensorMap_lTensor]
  simp [← tensorMap_lTensor, coord_tensorMap]

/-- The kernel coordinates of the solution. -/
theorem coord_solution (c : A ⊗[k] V) (y : Fin n → A) (i : Fin n) :
    coord (S.kerCoord i) (S.solution c y) = y i := by
  simp [solution, coord_combine S.kerCoord_ker]

/-- It solves the equation as soon as the cokernel coordinates vanish. -/
theorem map_solution (c : A ⊗[k] V) (hc : ∀ i, coord (S.cokerCoord i) c = 0) (y : Fin n → A) :
    D.lTensor A (S.solution c y) = c := by
  conv_rhs => rw [S.eq_map_inv_add_combine c]
  rw [solution, map_add, map_sub, S.map_combine_ker, S.map_combine_ker, sub_zero, add_zero]
  simp [combine, hc]

/-- Every solution is the one of its kernel coordinates. -/
theorem eq_solution {c : A ⊗[k] V} {x : A ⊗[k] U} (hx : D.lTensor A x = c) :
    x = S.solution c (fun i ↦ coord (S.kerCoord i) x) := by
  have hx' := S.eq_inv_add_combine x
  rw [hx] at hx'
  have hy : S.inv.lTensor A c =
      x - combine S.ker (fun i ↦ coord (S.kerCoord i) x) := eq_sub_of_add_eq hx'.symm
  have h0 : (fun i ↦ coord (S.kerCoord i)
      (x - combine S.ker fun j ↦ coord (S.kerCoord j) x)) = fun _ ↦ 0 := by
    funext i; rw [map_sub, coord_combine S.kerCoord_ker, sub_self]
  rw [solution, hy, h0]
  simp [combine]

end LinearSolver

end BunUnipotent
