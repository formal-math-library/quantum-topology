/-
The Witt group of nonsingular hermitian forms over a field with involution.
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The Witt group of hermitian forms

A nonsingular hermitian form over a field with involution is metabolic if it vanishes on a subspace
of half the dimension.  Two forms are equivalent if the orthogonal sum of the one and the negative
of the other is metabolic, and the classes form a group, the orthogonal sum being the addition.

## Main results

* `Checks.HermitianForm.IsMetabolic.cancel`: a metabolic summand may be left out.
* `Checks.HermitianForm.WittGroup`: the group of the classes.
* `Checks.HermitianForm.WittGroup.mk_eq_zero_iff`: a form has class zero exactly when it is
  metabolic.
* `Checks.HermitianForm.WittGroup.mk_copies`: the class of several copies of a form.
-/

open Matrix Module

namespace Checks.HermitianForm

variable {F : Type*} [Field F] [StarRing F] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The hermitian form of the matrix `B` vanishes on a subspace of half the dimension. -/
def IsMetabolic (B : Matrix ι ι F) : Prop :=
  ∃ L : Submodule F (ι → F), 2 * finrank F L = Fintype.card ι ∧
    ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ B *ᵥ star y = 0

/-- The vectors that are orthogonal to the subspace `P` for the form of `B`. -/
def perp (B : Matrix ι ι F) (P : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {x | ∀ y ∈ P, x ⬝ᵥ B *ᵥ star y = 0}
  zero_mem' y _ := zero_dotProduct _
  add_mem' hx hx' y hy := by rw [add_dotProduct, hx y hy, hx' y hy, add_zero]
  smul_mem' c x hx y hy := by rw [smul_dotProduct, hx y hy, smul_zero]

/-- For a nonsingular form the dimensions of a subspace and of its orthogonal space add up to that
of the whole space. -/
theorem finrank_add_finrank_perp [DecidableEq ι] {B : Matrix ι ι F} (hB : B.det ≠ 0)
    (P : Submodule F (ι → F)) : finrank F P + finrank F (perp B P) = Fintype.card ι := by
  let b := finBasis F P
  let M : Matrix (Fin (finrank F P)) ι F := Matrix.of fun j => B *ᵥ star (b j : ι → F)
  have hM : LinearIndependent F M.row := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h : B *ᵥ star (∑ j, star (c j) • (b j : ι → F)) = 0 := by
      rw [star_sum, Matrix.mulVec_sum, ← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_smul, star_star, Matrix.mulVec_smul]
      rfl
    have h0 := star_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hB h)
    have h1 : ∑ j, star (c j) • b j = 0 := Subtype.ext (by simpa using h0)
    exact fun j => star_eq_zero.1 (Fintype.linearIndependent_iff.1 b.linearIndependent _ h1 j)
  have hk : perp B P = LinearMap.ker M.mulVecLin := by
    ext x
    refine ⟨fun hx => funext fun j => ?_, fun hx y hy => ?_⟩
    · exact (dotProduct_comm _ _).trans (hx _ (b j).2)
    · have hc : ∑ j, b.repr ⟨y, hy⟩ j • (b j : ι → F) = y := by
        have h := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
        rwa [Submodule.coe_sum] at h
      rw [← hc, star_sum, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_comm,
        show (B *ᵥ star (b j : ι → F)) ⬝ᵥ x = 0 from congrFun hx j, smul_zero]
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← hk, finrank_fintype_fun_eq_card] at h
  rw [← h]
  congr 1
  exact (Fintype.card_fin _).symm.trans hM.rank_matrix.symm

/-- A subspace on which a nonsingular form vanishes has at most half the dimension. -/
theorem two_mul_finrank_le [DecidableEq ι] {B : Matrix ι ι F} (hB : B.det ≠ 0)
    {L : Submodule F (ι → F)} (hL : ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ B *ᵥ star y = 0) :
    2 * finrank F L ≤ Fintype.card ι := by
  have h := finrank_add_finrank_perp hB L
  have h' := Submodule.finrank_mono (show L ≤ perp B L from fun x hx => hL x hx)
  omega

omit [StarRing F] in
/-- The value of an orthogonal sum is the sum of the values. -/
theorem dotProduct_fromBlocks (B : Matrix ι ι F) (C : Matrix κ κ F) (x y : ι ⊕ κ → F) :
    x ⬝ᵥ fromBlocks B 0 0 C *ᵥ y =
      (x ∘ Sum.inl) ⬝ᵥ B *ᵥ (y ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ C *ᵥ (y ∘ Sum.inr) := by
  simp [dotProduct, Matrix.fromBlocks_mulVec]

/-- A nonsingular form that vanishes on an embedded space of at least half the dimension is
metabolic. -/
theorem IsMetabolic.of_injective [DecidableEq ι] {B : Matrix ι ι F} (hB : B.det ≠ 0) {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (f : V →ₗ[F] ι → F)
    (hf : Function.Injective f) (hc : Fintype.card ι ≤ 2 * finrank F V)
    (h : ∀ v w, f v ⬝ᵥ B *ᵥ star (f w) = 0) : IsMetabolic B := by
  have h' : ∀ x ∈ LinearMap.range f, ∀ y ∈ LinearMap.range f, x ⬝ᵥ B *ᵥ star y = 0 := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact h v w
  refine ⟨LinearMap.range f, le_antisymm (two_mul_finrank_le hB h') ?_, h'⟩
  rwa [LinearMap.finrank_range_of_inj hf]

omit [StarRing F] in
/-- An orthogonal sum of nonsingular forms is nonsingular. -/
theorem det_fromBlocks_ne_zero [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι F}
    {C : Matrix κ κ F} (hB : B.det ≠ 0) (hC : C.det ≠ 0) : (fromBlocks B 0 0 C).det ≠ 0 := by
  rw [det_fromBlocks_zero₁₂]
  exact mul_ne_zero hB hC

/-- An orthogonal sum of metabolic forms is metabolic. -/
theorem IsMetabolic.fromBlocks [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι F}
    {C : Matrix κ κ F} (hB : B.det ≠ 0) (hC : C.det ≠ 0) (h : IsMetabolic B)
    (h' : IsMetabolic C) : IsMetabolic (Matrix.fromBlocks B 0 0 C) := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨M, hM, h'⟩ := h'
  let e := (LinearEquiv.sumArrowLequivProdArrow ι κ F F).symm
  refine .of_injective (det_fromBlocks_ne_zero hB hC)
    (e.toLinearMap ∘ₗ L.subtype.prodMap M.subtype)
    (e.injective.comp (Prod.map_injective.2 ⟨L.subtype_injective, M.subtype_injective⟩))
    (by rw [finrank_prod, Fintype.card_sum]; omega) fun v w => ?_
  rw [dotProduct_fromBlocks]
  exact (congrArg₂ (· + ·) (h _ v.1.2 _ w.1.2) (h' _ v.2.2 _ w.2.2)).trans (add_zero 0)

/-- **A metabolic summand may be left out.** -/
theorem IsMetabolic.cancel [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι F} {C : Matrix κ κ F}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hm : IsMetabolic C)
    (h : IsMetabolic (Matrix.fromBlocks B 0 0 C)) : IsMetabolic B := by
  obtain ⟨M, hM, hM0⟩ := hm
  obtain ⟨L, hL, hL0⟩ := h
  let l : (ι ⊕ κ → F) →ₗ[F] ι → F := LinearMap.funLeft F F Sum.inl
  let r : (ι ⊕ κ → F) →ₗ[F] κ → F := LinearMap.funLeft F F Sum.inr
  let U := M.comap r
  let S := L ⊓ U
  have hU : Fintype.card ι + finrank F M ≤ finrank F U := by
    let e := (LinearEquiv.sumArrowLequivProdArrow ι κ F F).symm
    rw [← finrank_fintype_fun_eq_card F, ← finrank_prod]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict U
      (e.toLinearMap ∘ₗ LinearMap.id.prodMap M.subtype) fun v => v.2.2) fun v w hvw => ?_
    exact Prod.map_injective.2 ⟨Function.injective_id, M.subtype_injective⟩
      (e.injective (congrArg Subtype.val hvw))
  have h4 := LinearMap.finrank_range_add_finrank_ker (l.domRestrict S)
  let P := (LinearMap.ker (l.domRestrict S)).map S.subtype
  have hP : finrank F P = finrank F (LinearMap.ker (l.domRestrict S)) :=
    Submodule.finrank_map_subtype_eq S _
  have hLU : L ⊔ U ≤ perp (Matrix.fromBlocks B 0 0 C) P := by
    refine sup_le ?_ ?_
    · rintro x hx _ ⟨y, -, rfl⟩
      exact hL0 x hx _ y.2.1
    · rintro x hx _ ⟨y, hy, rfl⟩
      rw [dotProduct_fromBlocks]
      have h0 : l y = 0 := hy
      refine (congrArg₂ (· + ·) ?_ (hM0 (r x) hx (r y) y.2.2)).trans (add_zero 0)
      refine (congrArg (fun v => l x ⬝ᵥ B *ᵥ star v) h0).trans ?_
      rw [star_zero, Matrix.mulVec_zero, dotProduct_zero]
  have h1 := finrank_add_finrank_perp (det_fromBlocks_ne_zero hB hC) P
  have h2 := Submodule.finrank_mono hLU
  have h3 : finrank F (L ⊔ U : Submodule F _) + finrank F S = finrank F L + finrank F U :=
    Submodule.finrank_sup_add_finrank_inf_eq L U
  rw [Fintype.card_sum] at h1 hL
  refine .of_injective hB (LinearMap.range (l.domRestrict S)).subtype
    (Submodule.subtype_injective _) (by omega) ?_
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  have h5 := hL0 x x.2.1 y y.2.1
  rw [dotProduct_fromBlocks] at h5
  exact (add_eq_right.1 (h5.trans (hM0 (r x) x.2.2 (r y) y.2.2).symm))

/-- A nonsingular form minus an isometric one is metabolic, the graph of the isometry being the
subspace. -/
theorem isMetabolic_fromBlocks_neg [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι F}
    {C : Matrix κ κ F} (hB : B.det ≠ 0) (e : ι ≃ κ) (h : C.submatrix e e = B) :
    IsMetabolic (fromBlocks B 0 0 (-C)) := by
  have hC : C.det ≠ 0 := by rwa [← det_submatrix_equiv_self e C, h]
  let f := (LinearEquiv.sumArrowLequivProdArrow ι κ F F).symm.toLinearMap ∘ₗ
    LinearMap.id.prod (LinearMap.funLeft F F e.symm)
  refine .of_injective (det_fromBlocks_ne_zero hB (by
      rw [det_neg]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hC)) f
    (fun v w hvw => funext fun i => congrFun hvw (.inl i))
    (by rw [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_congr e]; omega)
    fun v w => ?_
  rw [dotProduct_fromBlocks, Matrix.neg_mulVec, dotProduct_neg, ← sub_eq_add_neg, sub_eq_zero, ← h,
    submatrix_mulVec_equiv]
  exact (comp_equiv_symm_dotProduct v _ e).symm

/-- A form with the rows and columns named otherwise is metabolic if the form is. -/
theorem IsMetabolic.submatrix {B : Matrix ι ι F} (h : IsMetabolic B) (e : κ ≃ ι) :
    IsMetabolic (B.submatrix e e) := by
  obtain ⟨L, hL, h⟩ := h
  let f := LinearEquiv.funCongrLeft F F e
  refine ⟨L.map f.toLinearMap, ?_, ?_⟩
  · rw [f.finrank_map_eq, hL, Fintype.card_congr e]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine Eq.trans ?_ (h x hx y hy)
    rw [submatrix_mulVec_equiv, ← comp_equiv_dotProduct_comp_equiv x _ e]
    congr 4
    exact funext fun i => congrArg (fun j => star (y j)) (e.apply_symm_apply i)

/-- The names of the rows and columns do not matter. -/
theorem isMetabolic_submatrix_iff {B : Matrix ι ι F} (e : κ ≃ ι) :
    IsMetabolic (B.submatrix e e) ↔ IsMetabolic B := by
  refine ⟨fun h => ?_, fun h => h.submatrix e⟩
  have h' := h.submatrix e.symm
  rwa [submatrix_submatrix, e.self_comp_symm, submatrix_id_id] at h'

/-- Equal matrices are metabolic together. -/
theorem IsMetabolic.congr {B C : Matrix ι ι F} (h : IsMetabolic B) (e : B = C) : IsMetabolic C :=
  e ▸ h

/-- A nonsingular hermitian form over `F`, given by its matrix. -/
structure Form (F : Type*) [Field F] [StarRing F] where
  /-- The names of the basis vectors. -/
  index : Type
  /-- The basis is finite. -/
  [fintype : Fintype index]
  /-- Names can be compared. -/
  [decidableEq : DecidableEq index]
  /-- The matrix of the form. -/
  matrix : Matrix index index F
  /-- The form is hermitian. -/
  isHermitian : matrix.IsHermitian
  /-- The form is nonsingular. -/
  det_ne_zero : matrix.det ≠ 0

namespace Form

/-- The basis is finite. -/
instance (A : Form F) : Fintype A.index := A.fintype

/-- The basis vectors can be compared. -/
instance (A : Form F) : DecidableEq A.index := A.decidableEq

/-- The orthogonal sum of two forms. -/
def sum (A B : Form F) : Form F where
  index := A.index ⊕ B.index
  matrix := fromBlocks A.matrix 0 0 B.matrix
  isHermitian := A.isHermitian.fromBlocks (by simp) B.isHermitian
  det_ne_zero := det_fromBlocks_ne_zero A.det_ne_zero B.det_ne_zero

/-- The negative of a form. -/
def neg (A : Form F) : Form F where
  index := A.index
  matrix := -A.matrix
  isHermitian := A.isHermitian.neg
  det_ne_zero := by
    rw [det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) A.det_ne_zero

/-- The form on the space zero. -/
def zero : Form F where
  index := Empty
  matrix := 0
  isHermitian := isHermitian_zero
  det_ne_zero := by rw [det_isEmpty]; exact one_ne_zero

/-- Two forms are **Witt equivalent** if the first minus the second is metabolic. -/
def Equivalent (A B : Form F) : Prop := IsMetabolic (A.sum B.neg).matrix

/-- Isometric forms are equivalent. -/
theorem equivalent_of_equiv {A B : Form F} (e : A.index ≃ B.index)
    (h : B.matrix.submatrix e e = A.matrix) : A.Equivalent B :=
  isMetabolic_fromBlocks_neg A.det_ne_zero e h

/-- A form is equivalent to the form on the space zero if and only if it is metabolic. -/
theorem equivalent_zero_iff {A : Form F} : A.Equivalent zero ↔ IsMetabolic A.matrix := by
  have h0 : IsMetabolic (zero (F := F)).neg.matrix :=
    .of_injective (zero (F := F)).neg.det_ne_zero (0 : PUnit.{1} →ₗ[F] _) (fun _ _ _ => rfl)
      (Nat.zero_le _) fun _ _ => zero_dotProduct _
  exact ⟨fun h => h0.cancel A.det_ne_zero zero.neg.det_ne_zero h,
    fun h => h.fromBlocks A.det_ne_zero zero.neg.det_ne_zero h0⟩

/-- The summands of a metabolic sum can be exchanged. -/
theorem isMetabolic_swap {A B : Form F} (h : IsMetabolic (A.sum B).matrix) :
    IsMetabolic (B.sum A).matrix := by
  refine (h.submatrix (Equiv.sumComm B.index A.index)).congr (ext ?_)
  rintro (i | i) (j | j) <;> rfl

/-- The middle summands of a metabolic sum can be exchanged. -/
theorem isMetabolic_sumSumSumComm {A B C D : Form F}
    (h : IsMetabolic ((A.sum B).sum (C.sum D)).matrix) :
    IsMetabolic ((A.sum C).sum (B.sum D)).matrix := by
  refine (h.submatrix (Equiv.sumSumSumComm A.index C.index B.index D.index)).congr (ext ?_)
  rintro ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl

/-- Forms with the same matrix are equal. -/
theorem eq_of_matrix {ι : Type} [Fintype ι] [DecidableEq ι] {B C : Matrix ι ι F}
    {hB : B.IsHermitian} {hB' : B.det ≠ 0} {hC : C.IsHermitian} {hC' : C.det ≠ 0} (h : B = C) :
    (⟨ι, B, hB, hB'⟩ : Form F) = ⟨ι, C, hC, hC'⟩ := by
  subst h
  rfl

/-- The negative of a sum is the sum of the negatives. -/
theorem neg_sum (A B : Form F) : (A.sum B).neg = A.neg.sum B.neg :=
  eq_of_matrix ((fromBlocks_neg A.matrix 0 0 B.matrix).trans
    (congrArg₂ (fun X Y => fromBlocks (-A.matrix) X Y (-B.matrix)) neg_zero neg_zero))

/-- A form is the negative of its negative. -/
theorem neg_neg (A : Form F) : A.neg.neg = A := eq_of_matrix (_root_.neg_neg A.matrix)

/-- The negative of a metabolic form is metabolic. -/
theorem isMetabolic_neg {A : Form F} (h : IsMetabolic A.matrix) : IsMetabolic A.neg.matrix := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨L, hL, fun x hx y hy => ?_⟩
  exact (congrArg (x ⬝ᵥ ·) (Matrix.neg_mulVec _ _)).trans
    ((dotProduct_neg _ _).trans (neg_eq_zero.2 (h x hx y hy)))

/-- Negatives of equivalent forms are equivalent. -/
theorem Equivalent.neg {A B : Form F} (h : A.Equivalent B) : A.neg.Equivalent B.neg := by
  rw [Equivalent, ← neg_sum]
  exact isMetabolic_neg h

/-- Equivalence is symmetric. -/
theorem Equivalent.symm {A B : Form F} (h : A.Equivalent B) : B.Equivalent A := by
  have h' := isMetabolic_swap h.neg
  rwa [neg_neg] at h'

/-- Equivalence is transitive. -/
theorem Equivalent.trans {A B C : Form F} (h : A.Equivalent B) (h' : B.Equivalent C) :
    A.Equivalent C := by
  have h0 : IsMetabolic (B.neg.sum B).matrix :=
    isMetabolic_swap (isMetabolic_fromBlocks_neg B.det_ne_zero (Equiv.refl _) rfl)
  exact h0.cancel (A.sum C.neg).det_ne_zero (B.neg.sum B).det_ne_zero (isMetabolic_sumSumSumComm
    (h.fromBlocks (A.sum B.neg).det_ne_zero (C.neg.sum B).det_ne_zero (isMetabolic_swap h')))

/-- Orthogonal sums of equivalent forms are equivalent. -/
theorem Equivalent.sum {A A' B B' : Form F} (h : A.Equivalent A') (h' : B.Equivalent B') :
    (A.sum B).Equivalent (A'.sum B') := by
  rw [Equivalent, neg_sum]
  exact isMetabolic_sumSumSumComm
    (h.fromBlocks (A.sum A'.neg).det_ne_zero (B.sum B'.neg).det_ne_zero h')

/-- Witt equivalence of nonsingular hermitian forms. -/
instance setoid (F : Type*) [Field F] [StarRing F] : Setoid (Form F) where
  r := Equivalent
  iseqv := ⟨fun _ => equivalent_of_equiv (Equiv.refl _) rfl, Equivalent.symm, Equivalent.trans⟩

end Form

/-- The **Witt group** of the nonsingular hermitian forms over `F`. -/
def WittGroup (F : Type*) [Field F] [StarRing F] := Quotient (Form.setoid F)

namespace WittGroup

/-- The class of a form. -/
def mk (A : Form F) : WittGroup F := Quotient.mk _ A

/-- Two classes are equal exactly when the forms are equivalent. -/
theorem mk_eq_mk_iff {A B : Form F} : mk A = mk B ↔ A.Equivalent B := Quotient.eq

/-- Classes are added by orthogonal sums. -/
instance : Add (WittGroup F) := ⟨Quotient.map₂ Form.sum fun _ _ h _ _ h' => h.sum h'⟩

/-- The zero is the class of the form on the space zero. -/
instance : Zero (WittGroup F) := ⟨mk .zero⟩

/-- The negative of a class is that of the negative form. -/
instance : Neg (WittGroup F) := ⟨Quotient.map Form.neg fun _ _ h => h.neg⟩

/-- The classes form a commutative group. -/
instance : AddCommGroup (WittGroup F) where
  __ := AddGroup.ofLeftAxioms (G := WittGroup F)
    (by
      rintro ⟨A⟩ ⟨B⟩ ⟨C⟩
      refine mk_eq_mk_iff.2 (Form.equivalent_of_equiv (Equiv.sumAssoc _ _ _) (ext ?_))
      rintro ((i | i) | i) ((j | j) | j) <;> rfl)
    (by
      rintro ⟨A⟩
      refine mk_eq_mk_iff.2 (Form.equivalent_of_equiv (Equiv.emptySum Empty _) (ext ?_))
      rintro (i | i) (j | j)
      · exact i.elim
      · exact i.elim
      · exact j.elim
      · rfl)
    (by
      rintro ⟨A⟩
      exact mk_eq_mk_iff.2 (Form.equivalent_zero_iff.2 (Form.isMetabolic_swap
        (isMetabolic_fromBlocks_neg A.det_ne_zero (Equiv.refl _) rfl))))
  add_comm := by
    rintro ⟨A⟩ ⟨B⟩
    refine mk_eq_mk_iff.2 (Form.equivalent_of_equiv (Equiv.sumComm _ _) (ext ?_))
    rintro (i | i) (j | j) <;> rfl

/-- The class of an orthogonal sum. -/
theorem mk_sum (A B : Form F) : mk (A.sum B) = mk A + mk B := rfl

/-- The class of the negative of a form. -/
theorem mk_neg (A : Form F) : mk A.neg = -mk A := rfl

/-- **A form has class zero exactly when it is metabolic.** -/
theorem mk_eq_zero_iff {A : Form F} : mk A = 0 ↔ IsMetabolic A.matrix :=
  mk_eq_mk_iff.trans Form.equivalent_zero_iff

/-- The orthogonal sum of `N` copies of a form. -/
def copies (N : ℕ) (A : Form F) : Form F where
  index := A.index × Fin N
  matrix := blockDiagonal fun _ => A.matrix
  isHermitian := (blockDiagonal_conjTranspose _).trans (congrArg _ (funext fun _ => A.isHermitian))
  det_ne_zero := by
    rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => A.det_ne_zero

/-- The class of a sum of copies is the multiple of the class. -/
theorem mk_copies (N : ℕ) (A : Form F) : mk (copies N A) = N • mk A := by
  induction N with
  | zero =>
    rw [zero_nsmul]
    have : IsEmpty (A.index × Fin 0) := ⟨fun x => x.2.elim0⟩
    exact mk_eq_mk_iff.2 (Form.equivalent_of_equiv (Equiv.equivOfIsEmpty (A.index × Fin 0) Empty)
      (ext fun i => i.2.elim0))
  | succ N ih =>
    rw [succ_nsmul, ← ih, ← mk_sum]
    let e : (A.index × Fin N) ⊕ A.index ≃ A.index × Fin (N + 1) :=
      Equiv.ofBijective (Sum.elim (fun x => (x.1, x.2.castSucc)) fun i => (i, Fin.last N)) (by
        refine ⟨?_, fun x => ?_⟩
        · rintro (x | x) (y | y) h <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
          · exact congrArg Sum.inl (Prod.ext h1 (Fin.castSucc_injective N h2))
          · exact absurd h2 (Fin.castSucc_ne_last x.2)
          · exact absurd h2.symm (Fin.castSucc_ne_last y.2)
          · exact congrArg Sum.inr h1
        · obtain ⟨x, i⟩ := x
          exact Fin.lastCases ⟨.inr x, rfl⟩ (fun i => ⟨.inl (x, i), rfl⟩) i)
    refine (mk_eq_mk_iff.2 (Form.equivalent_of_equiv e (ext ?_))).symm
    rintro (x | x) (y | y)
    · exact if_congr (Fin.castSucc_injective N).eq_iff rfl rfl
    · exact if_neg (Fin.castSucc_ne_last x.2)
    · exact if_neg (Fin.castSucc_ne_last y.2).symm
    · exact if_pos rfl

end WittGroup

end Checks.HermitianForm
