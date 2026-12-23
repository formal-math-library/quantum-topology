/-
Adapting a basis to the filtration that a handle induces on one step.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Graded
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The filtration induced through a handle

In a basis `B`, the matrix `gluing B` carries the coordinates of one side to those of the opposite
side.  For a step `c` and a threshold `q` it cuts out a subspace of the step; a graded change of
basis makes it a coordinate subspace.

## Main definitions

* `BorderedFloer.CurveClassification.gluing`: the handle in the basis `B`.
* `BorderedFloer.CurveClassification.lifts`, `inducedStep`: the vectors whose image lies above the
  threshold and their classes in a step.
* `BorderedFloer.CurveClassification.IsAdapted`: that subspace is a coordinate subspace.
-/

namespace BorderedFloer.CurveClassification

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] (F : Frame I) (κ : I → ℕ)

/-- The handle in the basis given by the rows of `B`. -/
def gluing (B : (Matrix I I (ZMod 2))ˣ) : Matrix I I (ZMod 2) :=
  B.val * (F.handle.permMatrix (ZMod 2)) * (↑(B⁻¹) : Matrix I I (ZMod 2))

/-- The permutation matrix of the handle squares to one. -/
theorem permMatrix_handle_mul_self :
    F.handle.permMatrix (ZMod 2) * F.handle.permMatrix (ZMod 2) = 1 := by
  rw [← Matrix.permMatrix_mul]
  have : F.handle * F.handle = 1 := Equiv.ext fun i => F.handle_handle i
  rw [this, Matrix.permMatrix_one]

/-- Going through the handle twice is the identity. -/
theorem gluing_mul_self (B : (Matrix I I (ZMod 2))ˣ) : gluing F B * gluing F B = 1 := by
  calc gluing F B * gluing F B
      = B.val * F.handle.permMatrix (ZMod 2) * ((↑(B⁻¹) : Matrix I I (ZMod 2)) * B.val) *
          F.handle.permMatrix (ZMod 2) * ↑(B⁻¹) := by simp only [gluing, Matrix.mul_assoc]
    _ = B.val * (F.handle.permMatrix (ZMod 2) * F.handle.permMatrix (ZMod 2)) * ↑(B⁻¹) := by
        rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc B.val]
    _ = 1 := by rw [permMatrix_handle_mul_self, Matrix.mul_one, Units.mul_inv]

/-- The handle leads to the opposite side. -/
theorem gluing_eq_zero {B : (Matrix I I (ZMod 2))ˣ} (hB : IsSideDiagonal F B.val) {i j : I}
    (h : F.side j ≠ F.side i + 2) : gluing F B i j = 0 := by
  rw [gluing, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : F.side i = F.side l
  · rw [show ((F.handle.permMatrix (ZMod 2)) * (↑(B⁻¹) : Matrix I I (ZMod 2))) l j =
        (↑(B⁻¹) : Matrix I I (ZMod 2)) (F.handle l) j by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul], hB.inv F _ _ ?_, mul_zero]
    rw [F.side_handle, ← hl]
    exact Ne.symm h
  · rw [hB i l hl, zero_mul]

/-- In a changed basis the handle is conjugated. -/
theorem gluing_mul (U B : (Matrix I I (ZMod 2))ˣ) :
    gluing F (U * B) = U.val * gluing F B * (↑(U⁻¹) : Matrix I I (ZMod 2)) := by
  simp [gluing, _root_.mul_inv_rev, Matrix.mul_assoc]

/-- The vectors of the side `a` in steps from `c` on whose image through the handle lies in steps
from `q` on. -/
def lifts (R : Matrix I I (ZMod 2)) (a : Fin 4) (c q : ℕ) : Submodule (ZMod 2) (I → ZMod 2) where
  carrier := {x | (∀ i, F.side i ≠ a → x i = 0) ∧ (∀ i, κ i < c → x i = 0) ∧
    ∀ j, κ j < q → (x ᵥ* R) j = 0}
  add_mem' {x y} hx hy := ⟨fun i h => by simp [hx.1 i h, hy.1 i h],
    fun i h => by simp [hx.2.1 i h, hy.2.1 i h],
    fun j h => by simp [Matrix.add_vecMul, hx.2.2 j h, hy.2.2 j h]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun j _ => by simp⟩
  smul_mem' r x hx := ⟨fun i h => by simp [hx.1 i h], fun i h => by simp [hx.2.1 i h],
    fun j h => by simp [Matrix.smul_vecMul, hx.2.2 j h]⟩

/-- The classes in the step `c` of `lifts`. -/
def inducedStep (R : Matrix I I (ZMod 2)) (a : Fin 4) (c q : ℕ) :
    Submodule (ZMod 2) ({i : I // κ i = c} → ZMod 2) :=
  (lifts F κ R a c q).map (LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val)

omit [DecidableEq I] in
/-- A class lies in `inducedStep` if it is the class of a lift. -/
theorem mem_inducedStep {R : Matrix I I (ZMod 2)} {a : Fin 4} {c q : ℕ}
    {v : {i : I // κ i = c} → ZMod 2} :
    v ∈ inducedStep F κ R a c q ↔
      ∃ x ∈ lifts F κ R a c q, ∀ i : {i : I // κ i = c}, x i.1 = v i := by
  simp only [inducedStep, Submodule.mem_map]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, fun i => congrFun e i⟩,
    fun ⟨x, hx, e⟩ => ⟨x, hx, funext e⟩⟩

omit [DecidableEq I] in
/-- A subspace of a coordinate space is a coordinate subspace after a change of coordinates. -/
theorem exists_equiv_mem_iff {C : Type*} [Fintype C] [DecidableEq C]
    (H : Submodule (ZMod 2) (C → ZMod 2)) :
    ∃ (φ : (C → ZMod 2) ≃ₗ[ZMod 2] (C → ZMod 2)) (S : C → Prop),
      ∀ x, x ∈ H ↔ ∀ i, ¬ S i → φ x i = 0 := by
  obtain ⟨H', hc⟩ := Submodule.exists_isCompl H
  let bH := Module.finBasis (ZMod 2) H
  let bH' := Module.finBasis (ZMod 2) H'
  let b := (bH.prod bH').map (Submodule.prodEquivOfIsCompl H H' hc)
  have e : C ≃ Fin (Module.finrank (ZMod 2) H) ⊕ Fin (Module.finrank (ZMod 2) H') :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card])
  refine ⟨(b.reindex e.symm).equivFun, fun i => (e i).isLeft, fun x => ?_⟩
  have key : ∀ z : H × H', Submodule.prodEquivOfIsCompl H H' hc z ∈ H ↔ z.2 = 0 := fun z => by
    rw [Submodule.coe_prodEquivOfIsCompl']
    refine ⟨fun hz => ?_, fun hz => by simp [hz]⟩
    have : (z.2 : C → ZMod 2) ∈ H := by simpa using H.sub_mem hz z.1.2
    exact Subtype.ext (Submodule.disjoint_def.1 hc.disjoint _ this z.2.2)
  obtain ⟨z, rfl⟩ := (Submodule.prodEquivOfIsCompl H H' hc).surjective x
  rw [key]
  simp only [Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm, b,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  constructor
  · intro hz i hi
    rcases he : e i with a | a
    · simp [he] at hi
    · simp [Module.Basis.prod_repr_inr, hz]
  · intro h
    refine bH'.repr.injective (Finsupp.ext fun a => ?_)
    simpa [Module.Basis.prod_repr_inr] using h (e.symm (Sum.inr a)) (by simp)

/-- The inclusion of a step, followed by `f`, as a matrix. -/
def stepIncl (c : ℕ) (f : I → I) : Matrix {i : I // κ i = c} I (ZMod 2) :=
  Matrix.of fun i j => if f i.1 = j then 1 else 0

/-- The matrix that acts by `A` on a step and on the matched step. -/
def onStep (c : ℕ) (A : Matrix {i : I // κ i = c} {i : I // κ i = c} (ZMod 2)) :
    Matrix I I (ZMod 2) :=
  1 + (stepIncl κ c id)ᵀ * (A - 1) * stepIncl κ c id +
    (stepIncl κ c F.partner)ᵀ * (A - 1) * stepIncl κ c F.partner

/-- The entries of `onStep`. -/
theorem onStep_apply (c : ℕ) (A : Matrix {i : I // κ i = c} {i : I // κ i = c} (ZMod 2))
    (i j : I) :
    onStep F κ c A i j = (1 : Matrix I I (ZMod 2)) i j +
      (if h : κ i = c ∧ κ j = c then (A - 1) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) +
      (if h : κ (F.partner i) = c ∧ κ (F.partner j) = c then
        (A - 1) ⟨F.partner i, h.1⟩ ⟨F.partner j, h.2⟩ else 0) := by
  simp only [onStep, Matrix.add_apply]
  have hsub : ∀ (f : I → I) (_ : ∀ x, f (f x) = x) (x : I),
      (∑ l : {i : I // κ i = c}, ∑ l' : {i : I // κ i = c},
        if f l.1 = j then if f l'.1 = x then (A - 1) l' l else 0 else 0) =
      if h : κ (f x) = c ∧ κ (f j) = c then (A - 1) ⟨f x, h.1⟩ ⟨f j, h.2⟩ else 0 := by
    intro f hf x
    have e : ∀ (y : I) (l : {i : I // κ i = c}), f l.1 = y ↔ l.1 = f y := fun y l =>
      ⟨fun h => by rw [← h, hf], fun h => by rw [h, hf]⟩
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨f j, h.2⟩, Finset.sum_eq_single ⟨f x, h.1⟩]
      · simp [hf]
      · intro l _ hl
        simp only [hf, if_true]
        rw [if_neg fun e' => hl (Subtype.ext ((e x l).1 e'))]
      · simp
      · intro l _ hl
        refine Finset.sum_eq_zero fun l' _ => ?_
        rw [if_neg fun e' => hl (Subtype.ext ((e j l).1 e'))]
      · simp
    · refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
      split_ifs with h1 h2
      · exact absurd ⟨(e x l').1 h2 ▸ l'.2, (e j l).1 h1 ▸ l.2⟩ h
      · rfl
      · rfl
  have e : ∀ (f : I → I) (a b : I),
      ((stepIncl κ c f)ᵀ * (A - 1) * stepIncl κ c f : Matrix I I (ZMod 2)) a b =
      ∑ l : {i : I // κ i = c}, ∑ l' : {i : I // κ i = c},
        if f l.1 = b then if f l'.1 = a then (A - 1) l' l else 0 else 0 := fun f a b => by
    simp only [stepIncl, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l' _ => ?_
    split_ifs <;> simp
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · exact (e id i j).trans (hsub id (fun _ => rfl) i)
  · exact (e F.partner i j).trans (hsub F.partner F.partner_partner i)

/-- `onStep` is graded. -/
theorem isGraded_onStep (hκ : IsLabelling F κ) (c : ℕ)
    (A : Matrix {i : I // κ i = c} {i : I // κ i = c} (ZMod 2)) :
    IsGraded F κ (onStep F κ c A) := by
  have hzero : ∀ i j, κ i ≠ κ j → onStep F κ c A i j = 0 := fun i j h => by
    rw [onStep_apply, Matrix.one_apply_ne (fun e => h (congrArg κ e)),
      dif_neg (fun h' => h (h'.1.trans h'.2.symm)),
      dif_neg (fun h' => h ((hκ.partner_eq_iff F i j).1 (h'.1.trans h'.2.symm)))]
    simp
  refine ⟨fun i j h => hzero i j fun e => h (hκ.side_eq i j e),
    fun i j h => hzero i j h.ne', fun i j h => ?_⟩
  simp only [onStep_apply, F.partner_partner, Matrix.one_apply, F.partner.injective.eq_iff]
  abel

/-- `onStep` is multiplicative. -/
theorem onStep_mul (hκ : IsLabelling F κ) (c : ℕ)
    (A A' : Matrix {i : I // κ i = c} {i : I // κ i = c} (ZMod 2)) :
    onStep F κ c A * onStep F κ c A' = onStep F κ c (A * A') := by
  set J := stepIncl κ c (id : I → I) with hJ
  set J' := stepIncl κ c F.partner with hJ'
  have h1 : J * Jᵀ = 1 := by
    ext i j
    simp [hJ, stepIncl, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff, eq_comm]
  have h2 : J' * J'ᵀ = 1 := by
    ext i j
    simp [hJ', stepIncl, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff, eq_comm,
      F.partner.injective.eq_iff]
  have h3 : J * J'ᵀ = 0 := by
    ext i j
    have : i.1 ≠ F.partner j.1 := fun e => F.side_partner j.1
      (by rw [← e]; exact hκ.side_eq _ _ (i.2.trans j.2.symm))
    simpa [hJ, hJ', stepIncl, Matrix.mul_apply] using this
  have h4 : J' * Jᵀ = 0 := by
    have := congrArg Matrix.transpose h3
    simpa using this
  show (1 + Jᵀ * (A - 1) * J + J'ᵀ * (A - 1) * J') *
    (1 + Jᵀ * (A' - 1) * J + J'ᵀ * (A' - 1) * J') =
    1 + Jᵀ * (A * A' - 1) * J + J'ᵀ * (A * A' - 1) * J'
  have hA : A * A' - 1 = (A - 1) * (A' - 1) + (A - 1) + (A' - 1) := by noncomm_ring
  rw [hA]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc J Jᵀ, ← Matrix.mul_assoc J' J'ᵀ, ← Matrix.mul_assoc J J'ᵀ,
    ← Matrix.mul_assoc J' Jᵀ, h1, h2, h3, h4, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero]
  abel

/-- The subspace induced at a step is spanned by the basis vectors with the property `p`. -/
structure IsAdapted (R : Matrix I I (ZMod 2)) (a : Fin 4) (c q : ℕ) (p : I → Prop) : Prop where
  /-- The property is one of corners in the step. -/
  eq_step : ∀ i, p i → κ i = c
  /-- A lift has no coordinates in the step outside the property. -/
  apply_eq_zero : ∀ x ∈ lifts F κ R a c q, ∀ i, κ i = c → ¬ p i → x i = 0
  /-- Each basis vector with the property has a lift. -/
  exists_lift : ∀ i, p i → ∃ x ∈ lifts F κ R a c q,
    ∀ j, κ j = c → x j = (1 : Matrix I I (ZMod 2)) i j

/-- A graded change adapts a flexible basis to a subspace induced at a step, keeping it neither
zero nor full. -/
theorem exists_isAdapted {d : Matrix I I (ZMod 2)} {B : (Matrix I I (ZMod 2))ˣ}
    (hB : IsFlexible F d κ B) {a : Fin 4} {c q : ℕ}
    (hbot : inducedStep F κ (gluing F B) a c q ≠ ⊥)
    (htop : inducedStep F κ (gluing F B) a c q ≠ ⊤) :
    ∃ (B' : (Matrix I I (ZMod 2))ˣ) (p : I → Prop), IsFlexible F d κ B' ∧
      IsAdapted F κ (gluing F B') a c q p ∧ (∃ i, κ i = c ∧ p i) ∧ ∃ i, κ i = c ∧ ¬ p i := by
  obtain ⟨φ, S, hS⟩ := exists_equiv_mem_iff (inducedStep F κ (gluing F B) a c q)
  let A : Matrix {i : I // κ i = c} {i : I // κ i = c} (ZMod 2) :=
    (LinearMap.toMatrix' φ.symm.toLinearMap)ᵀ
  let A' : Matrix {i : I // κ i = c} {i : I // κ i = c} (ZMod 2) :=
    (LinearMap.toMatrix' φ.toLinearMap)ᵀ
  have hA : A * A' = 1 := by
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
    simp
  have hA' : A' * A = 1 := mul_eq_one_comm.1 hA
  have hone : onStep F κ c (1 : Matrix {i : I // κ i = c} {i : I // κ i = c} (ZMod 2)) = 1 := by
    simp [onStep]
  let U : (Matrix I I (ZMod 2))ˣ := ⟨onStep F κ c A, onStep F κ c A',
    by rw [onStep_mul F κ hB.1, hA, hone], by rw [onStep_mul F κ hB.1, hA', hone]⟩
  have hU : IsGraded F κ U.val := isGraded_onStep F κ hB.1 c A
  have hUi : IsGraded F κ (↑(U⁻¹) : Matrix I I (ZMod 2)) := isGraded_onStep F κ hB.1 c A'
  -- a vector supported from a step on stays so
  have hsupp : ∀ (V : Matrix I I (ZMod 2)) (_ : V.BlockTriangular κ) (n : ℕ) (y : I → ZMod 2),
      (∀ i, κ i < n → y i = 0) → ∀ i, κ i < n → (y ᵥ* V) i = 0 := by
    intro V hV n y hy i hi
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge (κ l) n with h | h
    · simp [hy l h]
    · simp [hV (lt_of_lt_of_le hi h)]
  have hside : ∀ (V : Matrix I I (ZMod 2)) (_ : IsSideDiagonal F V) (y : I → ZMod 2),
      (∀ i, F.side i ≠ a → y i = 0) → ∀ i, F.side i ≠ a → (y ᵥ* V) i = 0 := by
    intro V hV y hy i hi
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : F.side l = a
    · simp [hV l i (h ▸ Ne.symm hi)]
    · simp [hy l h]
  have hR : gluing F (U * B) = U.val * gluing F B * (↑(U⁻¹) : Matrix I I (ZMod 2)) := gluing_mul F U B
  have hto : ∀ x ∈ lifts F κ (gluing F B) a c q,
      x ᵥ* (↑(U⁻¹) : Matrix I I (ZMod 2)) ∈ lifts F κ (gluing F (U * B)) a c q := fun x hx =>
    ⟨hside _ hUi.sideDiagonal x hx.1, hsupp _ hUi.blockTriangular c x hx.2.1, by
      rw [hR, Matrix.mul_assoc, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul,
        Matrix.one_mul, ← Matrix.vecMul_vecMul]
      exact hsupp _ hUi.blockTriangular q _ hx.2.2⟩
  have hfrom : ∀ x ∈ lifts F κ (gluing F (U * B)) a c q,
      x ᵥ* U.val ∈ lifts F κ (gluing F B) a c q := fun x hx =>
    ⟨hside _ hU.sideDiagonal x hx.1, hsupp _ hU.blockTriangular c x hx.2.1, by
      have h := hx.2.2
      rw [hR, ← Matrix.vecMul_vecMul] at h
      have h' := hsupp _ hU.blockTriangular q _ h
      intro j hj
      have h'' := h' j hj
      simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at h''
      rw [Matrix.vecMul_vecMul]
      exact h''⟩
  -- the effect on the step
  have hblock : ∀ (V : Matrix {i : I // κ i = c} {i : I // κ i = c} (ZMod 2)) (y : I → ZMod 2)
      (_ : ∀ i, κ i < c → y i = 0) (i : {i : I // κ i = c}),
      (y ᵥ* onStep F κ c V) i.1 = ((fun l : {i : I // κ i = c} => y l.1) ᵥ* V) i := by
    intro V y hy i
    have hz : ∀ l : I, ¬ κ l = c → onStep F κ c V l i.1 * y l = 0 := fun l hl => by
      rcases lt_or_gt_of_ne hl with h | h
      · simp [hy l h]
      · rw [(isGraded_onStep F κ hB.1 c V).blockTriangular (i.2.symm ▸ h), zero_mul]
    simp only [Matrix.vecMul, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun l => κ l = c))
      (fun l _ hl => by rw [mul_comm]; exact hz l (by simpa using hl))]
    rw [Finset.sum_subtype (Finset.univ.filter fun l => κ l = c) (p := fun l => κ l = c)
      (by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hne : ¬ (κ (F.partner l.1) = c ∧ κ (F.partner i.1) = c) := fun h =>
      F.side_partner l.1 (hB.1.side_eq _ _ (h.1.trans l.2.symm))
    rw [onStep_apply, dif_pos ⟨l.2, i.2⟩, dif_neg hne, add_zero, Matrix.sub_apply]
    simp [Matrix.one_apply, Subtype.ext_iff]
  have hφ : ∀ v, v ᵥ* A' = φ v := fun v => by
    simp only [A', Matrix.vecMul_transpose]
    exact congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' φ.toLinearMap)) v
  have hψ : ∀ v, v ᵥ* A = φ.symm v := fun v => by
    simp only [A, Matrix.vecMul_transpose]
    exact congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' φ.symm.toLinearMap)) v
  let p : I → Prop := fun i => ∃ h : κ i = c, S ⟨i, h⟩
  refine ⟨U * B, p, hB.mul F hU, ⟨fun i hi => hi.1, fun x hx i hi hp => ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · have hm : (fun l : {i : I // κ i = c} => (x ᵥ* U.val) l.1) ∈
        inducedStep F κ (gluing F B) a c q := (mem_inducedStep F κ).2 ⟨_, hfrom x hx, fun l => rfl⟩
    have h := (hS _).1 hm ⟨i, hi⟩ fun h => hp ⟨hi, h⟩
    have e : (fun l : {i : I // κ i = c} => (x ᵥ* U.val) l.1) =
        φ.symm fun l => x l.1 := funext fun l => (hblock A x hx.2.1 l).trans (congrFun (hψ _) l)
    rw [e, LinearEquiv.apply_symm_apply] at h
    exact h
  · obtain ⟨hic, hi⟩ := hi
    have hm : φ.symm (Pi.single ⟨i, hic⟩ 1) ∈ inducedStep F κ (gluing F B) a c q := by
      rw [hS, LinearEquiv.apply_symm_apply]
      exact fun l hl => Pi.single_eq_of_ne (fun e => hl (by rwa [e])) _
    obtain ⟨x, hx, hxv⟩ := (mem_inducedStep F κ).1 hm
    refine ⟨_, hto x hx, fun j hj => ?_⟩
    rw [show (↑(U⁻¹) : Matrix I I (ZMod 2)) = onStep F κ c A' from rfl,
      hblock A' x hx.2.1 ⟨j, hj⟩, hφ, funext hxv, LinearEquiv.apply_symm_apply]
    simp [Pi.single_apply, Matrix.one_apply, Subtype.ext_iff, eq_comm]
  · by_contra h
    push Not at h
    refine hbot (eq_bot_iff.2 fun v hv => ?_)
    rw [Submodule.mem_bot]
    refine φ.injective (funext fun i => ?_)
    rw [map_zero]
    exact (hS v).1 hv i fun hi => h i.1 i.2 ⟨i.2, hi⟩
  · by_contra h
    push Not at h
    refine htop (eq_top_iff.2 fun v _ => (hS v).2 fun i hi => absurd ?_ hi)
    obtain ⟨h', hi'⟩ := h i.1 i.2
    exact hi'

end BorderedFloer.CurveClassification
