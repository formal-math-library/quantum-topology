import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.DerivedGeometry.DG.TensorMaps

/-!
# Extensions free on cycles of degree zero

Let `φ : A → B` be a map of dg algebras such that `B` is free as a left module over `A` on
finitely many central cycles of degree zero.  Such a basis survives tensoring with a commutative
dg algebra, and taking coefficients commutes with the differentials of base changes of semifree
modules: an element of the base change to `B` is a finite family of elements of that to `A`.

## Main definitions and results

* `DerivedGeometry.DegreeZeroBasis φ ι`: such a basis, with its coefficient functionals.
* `DerivedGeometry.DegreeZeroBasis.tensor`: the basis after tensoring.
* `DerivedGeometry.DegreeZeroBasis.coefficient`: the coefficient of an element of a base change.
* `DerivedGeometry.DegreeZeroBasis.sum_extension`, `coefficient_extension`: the coefficients
  determine the element and are arbitrary.
-/

universe u v w

open CategoryTheory DirectSum

noncomputable section

namespace DerivedGeometry

/-- A basis of `B` as a left module over `A` made of central cycles of degree zero, with the
coefficient functionals, which keep the degree. -/
structure DegreeZeroBasis {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B)
    (ι : Type w) [Fintype ι] [DecidableEq ι] where
  /-- The coefficient functionals. -/
  coeff : ι → B.carrier →ₗ[k] A.carrier
  /-- The elements of the basis. -/
  elem : ι → B.carrier
  /-- They have degree zero. -/
  elem_mem : ∀ i, elem i ∈ B.deg 0
  /-- They are cycles. -/
  d_elem : ∀ i, B.d (elem i) = 0
  /-- They are central. -/
  elem_comm : ∀ i y, elem i * y = y * elem i
  /-- Coefficients keep the degree. -/
  coeff_mem : ∀ i {n : ℤ} {y : B.carrier}, y ∈ B.deg n → coeff i y ∈ A.deg n
  /-- Coefficients are linear over `A`. -/
  coeff_mul : ∀ i a y, coeff i (φ.toAlgHom a * y) = a * coeff i y
  /-- An element is the combination with its coefficients. -/
  sum_coeff : ∀ y, ∑ i, φ.toAlgHom (coeff i y) * elem i = y
  /-- The coefficients of the basis. -/
  coeff_elem : ∀ i j, coeff i (elem j) = if i = j then 1 else 0

namespace DegreeZeroBasis

section Coefficients

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {ι : Type w} [Fintype ι]
  [DecidableEq ι] (b : DegreeZeroBasis φ ι)

/-- The coefficients of a combination. -/
theorem coeff_sum (a : ι → A.carrier) (i : ι) :
    b.coeff i (∑ j, φ.toAlgHom (a j) * b.elem j) = a i := by
  simp [b.coeff_mul, b.coeff_elem]

/-- Coefficients are linear over `A` on the right too, the basis being central. -/
theorem coeff_mul_right (i : ι) (y : B.carrier) (a : A.carrier) :
    b.coeff i (y * φ.toAlgHom a) = b.coeff i y * a := by
  conv_lhs => rw [← b.sum_coeff y]
  rw [Finset.sum_mul]
  refine (congrArg (b.coeff i) (Finset.sum_congr rfl fun j _ => ?_)).trans
    (b.coeff_sum (fun j => b.coeff j y * a) i)
  rw [mul_assoc, b.elem_comm, ← mul_assoc, map_mul]

/-- Coefficients commute with the differentials. -/
theorem coeff_d (i : ι) (y : B.carrier) : b.coeff i (B.d y) = A.d (b.coeff i y) := by
  conv_lhs => rw [← b.sum_coeff y]
  rw [map_sum]
  refine (congrArg (b.coeff i) (Finset.sum_congr rfl fun j _ => ?_)).trans
    (b.coeff_sum (fun j => A.d (b.coeff j y)) i)
  rw [Twist.d_mul, b.d_elem, mul_zero, add_zero, φ.map_d]

/-- Coefficients commute with the sign involutions. -/
theorem coeff_twist (i : ι) (y : B.carrier) :
    b.coeff i (Twist.twist B y) = Twist.twist A (b.coeff i y) := by
  induction y using DirectSum.Decomposition.inductionOn B.deg with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous m y =>
    rw [Twist.twist_apply y.2, map_zsmul, Twist.twist_apply (b.coeff_mem i y.2)]

/-- On free modules coefficients commute with the differentials given by values on the
generators that come from `A`. -/
theorem mapRange_extendD {J : Type u} {δ : J → (J →₀ A.carrier)} {δ' : J → (J →₀ B.carrier)}
    (i : ι) (h : ∀ l j, δ' l j = φ.toAlgHom (δ l j)) (x : J →₀ B.carrier) :
    (SemifreeModule.extendD B δ' x).mapRange (b.coeff i) (map_zero _) =
      SemifreeModule.extendD A δ (x.mapRange (b.coeff i) (map_zero _)) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.mapRange_add (map_add (b.coeff i)), hx, hy,
      Finsupp.mapRange_add (map_add (b.coeff i)), map_add]
  | single l y =>
    rw [Finsupp.mapRange_single, SemifreeModule.extendD_single, SemifreeModule.extendD_single]
    refine Finsupp.ext fun j => ?_
    rw [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.add_apply, map_add,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, h, b.coeff_mul_right,
      b.coeff_twist, Finsupp.single_apply, Finsupp.single_apply, apply_ite (b.coeff i),
      map_zero, b.coeff_d]

end Coefficients

section Tensor

open CommDGAlgCat

variable {k : Type u} [CommRing k] {A B F : CommDGAlgCat.{v} k} {φ : A ⟶ B} {ι : Type w}
  [Fintype ι] [DecidableEq ι] (b : DegreeZeroBasis φ.hom ι)

variable (F) in
/-- A linear map on the first factor of a tensor product. -/
def tensorFirst (f : B.obj.carrier →ₗ[k] A.obj.carrier) :
    TensorCarrier B F →ₗ[k] TensorCarrier A F :=
  (GradedTensorProduct.of k A.obj.deg F.obj.deg).toLinearMap ∘ₗ
    LinearMap.rTensor F.obj.carrier f ∘ₗ
    (GradedTensorProduct.of k B.obj.deg F.obj.deg).symm.toLinearMap

theorem tensorFirst_tm (f : B.obj.carrier →ₗ[k] A.obj.carrier) (y : B.obj.carrier)
    (w : F.obj.carrier) : tensorFirst F f (tm y w) = tm (f y) w :=
  rfl

theorem elem_tm_comm (i : ι) (y : TensorCarrier B F) :
    tm (b.elem i) 1 * y = y * tm (b.elem i) 1 := by
  induction y using tensor_induction with
  | h0 => rw [mul_zero, zero_mul]
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]
  | h p q y w hy hw =>
    rw [tm_mul _ _ (SetLike.one_mem_graded F.obj.deg) hy, tm_mul _ _ hw (b.elem_mem i), one_mul,
      mul_one, b.elem_comm, zero_mul, mul_zero]

theorem tensorFirst_mem (i : ι) {n : ℤ} {y : TensorCarrier B F} (hy : y ∈ tensorDeg B F n) :
    tensorFirst F (b.coeff i) y ∈ tensorDeg A F n := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨p, q, y, w, rfl, hy, hw, rfl⟩ := hx
    rw [tensorFirst_tm]
    exact tm_mem (b.coeff_mem i hy) hw

theorem tensorFirst_mul (i : ι) (a : TensorCarrier A F) (y : TensorCarrier B F) :
    tensorFirst F (b.coeff i) (tensorMapLinear φ (𝟙 F) a * y) =
      a * tensorFirst F (b.coeff i) y := by
  induction a using tensor_induction with
  | h0 => rw [map_zero, zero_mul, map_zero, zero_mul]
  | hadd x x' hx hx' => rw [map_add, add_mul, map_add, hx, hx', add_mul]
  | h p q a w ha hw =>
    induction y using tensor_induction with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd x x' hx hx' => rw [mul_add, map_add, hx, hx', map_add, mul_add]
    | h r t y w' hy hw' =>
      rw [tensorMapLinear_tm, tensorFirst_tm]
      refine (congrArg (tensorFirst F (b.coeff i))
        (tm_mul (φ.hom.toAlgHom a) w' (show (𝟙 F : F ⟶ F).hom.toAlgHom w ∈ _ from hw) hy)).trans ?_
      rw [map_zsmul, tensorFirst_tm, b.coeff_mul, tm_mul _ _ hw (b.coeff_mem i hy)]
      rfl

theorem sum_tensorFirst (y : TensorCarrier B F) :
    ∑ i, tensorMapLinear φ (𝟙 F) (tensorFirst F (b.coeff i) y) * tm (b.elem i) 1 = y := by
  induction y using tensor_induction with
  | h0 => simp only [map_zero, zero_mul, Finset.sum_const_zero]
  | hadd x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]
  | h p q y w hy hw =>
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (Eq.trans (map_sum ((GradedTensorProduct.of k B.obj.deg F.obj.deg).toLinearMap ∘ₗ
        (TensorProduct.mk k B.obj.carrier F.obj.carrier).flip w)
          (fun i => φ.hom.toAlgHom (b.coeff i y) * b.elem i) _).symm
        (congrArg (fun t => tm t w) (b.sum_coeff y)))
    rw [tensorFirst_tm, tensorMapLinear_tm]
    refine (tm_mul _ _ (show (𝟙 F : F ⟶ F).hom.toAlgHom w ∈ _ from hw) (b.elem_mem i)).trans ?_
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, mul_one]
    rfl

theorem tensorFirst_elem (i j : ι) :
    tensorFirst F (b.coeff i) (tm (b.elem j) 1) = if i = j then 1 else 0 := by
  rw [tensorFirst_tm, b.coeff_elem]
  split_ifs
  · exact tm_one.symm
  · exact zero_tm _

variable (F) in
/-- The basis after tensoring with a commutative dg algebra. -/
def tensor : DegreeZeroBasis (tensorMap φ (𝟙 F)).hom ι where
  coeff i := tensorFirst F (b.coeff i)
  elem i := tm (b.elem i) 1
  elem_mem i := (tensorLeft B F).hom.map_mem (b.elem_mem i)
  d_elem i := ((tensorLeft B F).hom.map_d (b.elem i)).symm.trans
    ((congrArg (tensorLeft B F).hom.toAlgHom (b.d_elem i)).trans (map_zero _))
  elem_comm := b.elem_tm_comm
  coeff_mem i {_ _} hy := b.tensorFirst_mem i hy
  coeff_mul := b.tensorFirst_mul
  sum_coeff := b.sum_tensorFirst
  coeff_elem := b.tensorFirst_elem

end Tensor

section Modules

variable {k : Type v} [CommRing k] {R A A' B B' : DGAlgCat.{u} k} {η : R ⟶ A} {α : A ⟶ A'}
  {θ : R ⟶ B} {β : B ⟶ B'} {φ' : A' ⟶ B'} {ι : Type w} [Fintype ι] [DecidableEq ι]
  (c : DegreeZeroBasis φ' ι) (h : η ≫ α ≫ φ' = θ ≫ β)

/-- The coefficient of an element of the base change of `N` along a square over `φ'`. -/
def coefficient (N : SemifreeModule R) (i : ι) :
    ((N.baseChange θ).baseChange β).toDGModule.carrier →+
      ((N.baseChange η).baseChange α).toDGModule.carrier :=
  Finsupp.mapRange.addMonoidHom (c.coeff i).toAddMonoidHom

variable {N : SemifreeModule R}

theorem coefficient_mem (i : ι) {n : ℤ}
    {x : ((N.baseChange θ).baseChange β).toDGModule.carrier}
    (hx : x ∈ ((N.baseChange θ).baseChange β).toDGModule.deg n) :
    c.coefficient (η := η) (α := α) N i x ∈
      ((N.baseChange η).baseChange α).toDGModule.deg n :=
  fun j => c.coeff_mem i (hx j)

theorem coefficient_smul (i : ι) (a : A'.carrier)
    (x : ((N.baseChange θ).baseChange β).toDGModule.carrier) :
    c.coefficient (η := η) (α := α) N i (φ'.toAlgHom a • x) =
      a • c.coefficient (η := η) (α := α) N i x :=
  Finsupp.ext fun _ => c.coeff_mul i a _

include h in
/-- The differentials of the two base changes of the generators. -/
theorem differential_square (N : SemifreeModule R) (i j : N.basis) :
    ((N.baseChange θ).baseChange β).differential i j =
      φ'.toAlgHom (((N.baseChange η).baseChange α).differential i j) :=
  (congrArg (fun t : R ⟶ B' => t.toAlgHom (N.differential i j)) h).symm

include h in
/-- Coefficients commute with the differentials. -/
theorem coefficient_d (i : ι) (x : ((N.baseChange θ).baseChange β).toDGModule.carrier) :
    c.coefficient (η := η) (α := α) N i (((N.baseChange θ).baseChange β).toDGModule.d x) =
      ((N.baseChange η).baseChange α).toDGModule.d (c.coefficient N i x) := by
  change N.basis →₀ B'.carrier at x
  exact c.mapRange_extendD i (fun l j => differential_square h N l j) x

variable (φ') (N) in
/-- An element of the base change to `A'`, in the base change to `B'`. -/
def extension : ((N.baseChange η).baseChange α).toDGModule.carrier →+
    ((N.baseChange θ).baseChange β).toDGModule.carrier :=
  ((N.baseChange η).baseChange α).toBaseChange φ'

theorem extension_mem {n : ℤ} {x : ((N.baseChange η).baseChange α).toDGModule.carrier}
    (hx : x ∈ ((N.baseChange η).baseChange α).toDGModule.deg n) :
    extension (θ := θ) (β := β) φ' N x ∈ ((N.baseChange θ).baseChange β).toDGModule.deg n :=
  ((N.baseChange η).baseChange α).toBaseChange_mem φ' hx

include h in
theorem extension_d (x : ((N.baseChange η).baseChange α).toDGModule.carrier) :
    extension (θ := θ) (β := β) φ' N (((N.baseChange η).baseChange α).toDGModule.d x) =
      ((N.baseChange θ).baseChange β).toDGModule.d (extension φ' N x) := by
  refine (((N.baseChange η).baseChange α).toBaseChange_d φ' x).trans ?_
  refine congrArg (fun δ =>
    SemifreeModule.extendD B' δ (((N.baseChange η).baseChange α).toBaseChange φ' x)) ?_
  funext i
  exact Finsupp.ext fun j => (differential_square h N i j).symm

/-- The coefficients are arbitrary. -/
theorem coefficient_extension (i j : ι) (a : A'.carrier)
    (x : ((N.baseChange η).baseChange α).toDGModule.carrier) :
    c.coefficient (θ := θ) (β := β) N i ((φ'.toAlgHom a * c.elem j) • extension φ' N x) =
      if i = j then a • x else 0 := by
  have key : ∀ l : N.basis, c.coeff i (φ'.toAlgHom a * c.elem j *
      φ'.toAlgHom ((show N.basis →₀ A'.carrier from x) l)) =
        if i = j then a * (show N.basis →₀ A'.carrier from x) l else 0 := fun l => by
    rw [c.coeff_mul_right, c.coeff_mul, c.coeff_elem]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, zero_mul]
  refine Finsupp.ext fun l => (key l).trans ?_
  split_ifs <;> rfl

/-- The coefficients determine the element. -/
theorem sum_extension (x : ((N.baseChange θ).baseChange β).toDGModule.carrier) :
    ∑ i, c.elem i • extension (θ := θ) (β := β) φ' N (c.coefficient (η := η) (α := α) N i x) = x := by
  refine Finsupp.ext fun l => ?_
  refine (Finsupp.finsetSum_apply _ _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (c.sum_coeff ((show N.basis →₀ B'.carrier from x) l))
  exact c.elem_comm i _

end Modules

end DegreeZeroBasis

end DerivedGeometry

end
