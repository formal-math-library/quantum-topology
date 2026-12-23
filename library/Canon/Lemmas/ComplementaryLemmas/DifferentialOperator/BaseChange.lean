/-
Differential operators and extension of scalars.
-/
import Canon.AlgebraicGeometry.DModule.Transfer
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Differential operators commute with extension of scalars

Let `A` be a finitely generated algebra over `k` and `R` a `k`-algebra that is free as a module
(any `k`-algebra, if `k` is a field).  The `R`-linear differential operators of `R ⊗ A` are
`R ⊗ D(A)`.

## Main results

All names are in `ComplementaryLemmas.DiffOpBaseChange`.

* `exists_finite_determining`: a differential operator of bounded order of a finitely generated
  algebra is determined by its values on a finite set.
* `hom`: the homomorphism `R ⊗ D(A) → D_R(R ⊗ A)`.
* `hom_injective`, `hom_surjective`, `equiv`: it is an isomorphism.
-/

noncomputable section

open Algebra TensorProduct

namespace ComplementaryLemmas.DiffOpBaseChange

variable {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]

section Order

/-- The commutator with a sum. -/
theorem commutator_add_right (P : Module.End k A) (a b : A) :
    diffOpCommutator (AlgHom.id k A) P (a + b) =
      diffOpCommutator (AlgHom.id k A) P a + diffOpCommutator (AlgHom.id k A) P b :=
  LinearMap.ext fun x => by
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.add_apply, add_mul, map_add]
    abel

/-- The value of the commutator. -/
theorem commutator_apply (P : Module.End k A) (a x : A) :
    diffOpCommutator (AlgHom.id k A) P a x = P (a * x) - a * P x := rfl

/-- The operators of order less than `n` grow with `n`. -/
theorem diffOpOrderLT_mono : Monotone (diffOpOrderLT (AlgHom.id k A)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact bot_le
  | succ n ih => exact fun P hP b => ih (hP b)

/-- A differential operator has an order. -/
theorem exists_mem_diffOpOrderLT (P : diffOp k A) :
    ∃ n, P.1 ∈ diffOpOrderLT (AlgHom.id k A) n :=
  (Submodule.mem_iSup_of_directed _ diffOpOrderLT_mono.directed_le).1 P.2

/-- An endomorphism of bounded order is a differential operator. -/
theorem mem_diffOp {n : ℕ} {P : Module.End k A} (hP : P ∈ diffOpOrderLT (AlgHom.id k A) n) :
    P ∈ diffOp k A :=
  show P ∈ diffOpAlong (AlgHom.id k A) from Submodule.mem_iSup_of_mem n hP

end Order

section Determining

/-- **A differential operator of order less than `n` of a finitely generated algebra is determined
by its values on a finite set**. -/
theorem exists_finite_determining [Algebra.FiniteType k A] (n : ℕ) :
    ∃ F : Set A, F.Finite ∧ ∀ P ∈ diffOpOrderLT (AlgHom.id k A) n, (∀ f ∈ F, P f = 0) → P = 0 := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  induction n with
  | zero => exact ⟨∅, Set.finite_empty, fun P hP _ => (Submodule.mem_bot _).1 hP⟩
  | succ n ih =>
    obtain ⟨F, hF, hd⟩ := ih
    refine ⟨insert 1 (F ∪ Set.image2 (· * ·) (S : Set A) F), (hF.union
      (S.finite_toSet.image2 _ hF)).insert _, fun P hP h0 => ?_⟩
    have hc : ∀ s ∈ S, diffOpCommutator (AlgHom.id k A) P s = 0 := fun s hs =>
      hd _ (hP s) fun f hf => by
        rw [commutator_apply, h0 f (.inr (.inl hf)),
          h0 (s * f) (.inr (.inr (Set.mem_image2_of_mem hs hf))), mul_zero, sub_zero]
    have hall : ∀ a x : A, P (a * x) = a * P x := fun a => by
      have ha : a ∈ Algebra.adjoin k (S : Set A) := hS ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem s hs => exact fun x => sub_eq_zero.1 (LinearMap.congr_fun (hc s hs) x)
      | algebraMap c => exact fun x => by rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
      | add a b _ _ ha hb => exact fun x => by rw [add_mul, map_add, ha, hb, add_mul]
      | mul a b _ _ ha hb => exact fun x => by rw [mul_assoc, ha, hb, mul_assoc]
    exact LinearMap.ext fun a => by
      rw [← mul_one a, hall, h0 1 (.inl rfl), mul_zero, LinearMap.zero_apply]

end Determining

section Slice

/-- The slice of `R ⊗ A` along a functional on `R`. -/
def slice (l : R →ₗ[k] k) : R ⊗[k] A →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ l.rTensor A

/-- The slice of a pure tensor. -/
theorem slice_tmul (l : R →ₗ[k] k) (r : R) (a : A) : slice l (r ⊗ₜ a) = l r • a := by
  simp only [slice, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul]

/-- The slice is linear over `A`. -/
theorem slice_one_tmul_mul (l : R →ₗ[k] k) (a : A) (x : R ⊗[k] A) :
    slice l ((1 ⊗ₜ a) * x) = a * slice l x := by
  induction x with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | tmul r b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, slice_tmul, slice_tmul,
      mul_smul_comm]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

/-- The slice of an operator on `R ⊗ A` along a functional on `R`. -/
def sliceOp (l : R →ₗ[k] k) (Q : Module.End R (R ⊗[k] A)) : Module.End k A :=
  slice l ∘ₗ Q.restrictScalars k ∘ₗ TensorProduct.mk k R A 1

/-- The value of a slice. -/
theorem sliceOp_apply (l : R →ₗ[k] k) (Q : Module.End R (R ⊗[k] A)) (a : A) :
    sliceOp l Q a = slice l (Q (1 ⊗ₜ a)) := rfl

/-- A slice of a differential operator is a differential operator. -/
theorem sliceOp_mem (l : R →ₗ[k] k) (n : ℕ) : ∀ Q : Module.End R (R ⊗[k] A),
    Q ∈ diffOpOrderLT (AlgHom.id R (R ⊗[k] A)) n →
      sliceOp l Q ∈ diffOpOrderLT (AlgHom.id k A) n := by
  induction n with
  | zero =>
    intro Q hQ
    rw [(Submodule.mem_bot _).1 hQ]
    exact (Submodule.mem_bot _).2 (LinearMap.ext fun a => map_zero (slice l))
  | succ n ih =>
    intro Q hQ a
    have h : diffOpCommutator (AlgHom.id k A) (sliceOp l Q) a =
        sliceOp l (diffOpCommutator (AlgHom.id R (R ⊗[k] A)) Q (1 ⊗ₜ a)) :=
      LinearMap.ext fun x => by
        rw [commutator_apply, sliceOp_apply, sliceOp_apply, sliceOp_apply, commutator_apply,
          map_sub, slice_one_tmul_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h]
    exact ih _ (hQ _)

end Slice

section Extension

/-- The extension of scalars of a differential operator is a differential operator. -/
theorem baseChange_mem (n : ℕ) : ∀ P : Module.End k A, P ∈ diffOpOrderLT (AlgHom.id k A) n →
    P.baseChange R ∈ diffOpOrderLT (AlgHom.id R (R ⊗[k] A)) n := by
  induction n with
  | zero =>
    intro P hP
    rw [(Submodule.mem_bot _).1 hP, LinearMap.baseChange_zero]
    exact zero_mem _
  | succ n ih =>
    intro P hP b
    induction b with
    | zero =>
      have h : diffOpCommutator (AlgHom.id R (R ⊗[k] A)) (P.baseChange R) 0 = 0 :=
        LinearMap.ext fun x => by
          rw [commutator_apply, zero_mul, map_zero, zero_mul, sub_zero, LinearMap.zero_apply]
      rw [h]
      exact zero_mem _
    | tmul r a =>
      have h : diffOpCommutator (AlgHom.id R (R ⊗[k] A)) (P.baseChange R) (r ⊗ₜ a) =
          (r ⊗ₜ[k] (1 : A)) • (diffOpCommutator (AlgHom.id k A) P a).baseChange R := by
        refine TensorProduct.AlgebraTensorModule.ext fun s x => ?_
        rw [commutator_apply, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.smul_apply,
          LinearMap.baseChange_tmul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          commutator_apply, TensorProduct.tmul_sub]
      rw [h]
      exact Submodule.smul_mem _ _ (ih _ (hP a))
    | add b c hb hc =>
      rw [commutator_add_right]
      exact add_mem hb hc

variable (k A R) in
/-- Extension of scalars of endomorphisms. -/
def endHom : Module.End k A →ₐ[k] Module.End R (R ⊗[k] A) where
  toFun P := P.baseChange R
  map_one' := LinearMap.baseChange_id
  map_mul' P Q := LinearMap.baseChange_comp _ _
  map_zero' := LinearMap.baseChange_zero
  map_add' P Q := LinearMap.baseChange_add _ _
  commutes' c := by
    refine TensorProduct.AlgebraTensorModule.ext fun s x => ?_
    rw [LinearMap.baseChange_tmul, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      TensorProduct.tmul_smul]

variable (k A R) in
/-- The action of `R ⊗ D(A)` on `R ⊗ A`. -/
def actHom : R ⊗[k] diffOp k A →ₐ[R] Module.End R (R ⊗[k] A) :=
  Algebra.TensorProduct.lift (Algebra.ofId R _) ((endHom k A R).comp (diffOp k A).val)
    fun r _ => Algebra.commute_algebraMap_left r _

/-- `r ⊗ P` acts on `R ⊗ A` by `r` and the extension of scalars of `P`. -/
theorem actHom_tmul (r : R) (P : diffOp k A) :
    actHom k A R (r ⊗ₜ P) = algebraMap R _ r * P.1.baseChange R :=
  Algebra.TensorProduct.lift_tmul _ _ _ r P

/-- `R ⊗ D(A)` acts by differential operators. -/
theorem actHom_mem (x : R ⊗[k] diffOp k A) : actHom k A R x ∈ diffOp R (R ⊗[k] A) := by
  induction x with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul r P =>
    obtain ⟨n, hn⟩ := exists_mem_diffOpOrderLT P
    rw [actHom_tmul]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (mem_diffOp (baseChange_mem n _ hn))
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable (k A R) in
/-- **The homomorphism `R ⊗ D(A) → D_R(R ⊗ A)`**, extension of scalars of differential operators. -/
def hom : R ⊗[k] diffOp k A →ₐ[R] diffOp R (R ⊗[k] A) :=
  (actHom k A R).codRestrict _ actHom_mem

/-- `r ⊗ P` acts on `R ⊗ A` by `r` and `P`. -/
@[simp] theorem hom_tmul_apply (r s : R) (P : diffOp k A) (a : A) :
    (hom k A R (r ⊗ₜ P)).1 (s ⊗ₜ a) = (r * s) ⊗ₜ P.1 a := by
  change actHom k A R (r ⊗ₜ P) (s ⊗ₜ a) = _
  rw [actHom_tmul, Module.End.mul_apply, LinearMap.baseChange_tmul, Module.algebraMap_end_apply,
    TensorProduct.smul_tmul', smul_eq_mul]

/-- The action of a sum. -/
theorem hom_add_apply (x y : R ⊗[k] diffOp k A) (z : R ⊗[k] A) :
    (hom k A R (x + y)).1 z = (hom k A R x).1 z + (hom k A R y).1 z := by
  rw [map_add]; rfl

end Extension

section Equiv

variable [Module.Free k R]

variable (k A R) in
/-- `R ⊗ D(A) → D_R(R ⊗ A)` is injective. -/
theorem hom_injective : Function.Injective (hom k A R) := by
  classical
  let b := Module.Free.chooseBasis k R
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine Subtype.ext (LinearMap.ext fun a => ?_)
  have h : ∀ y : R ⊗[k] diffOp k A, slice (b.coord i) ((hom k A R y).1 (1 ⊗ₜ a)) =
      (TensorProduct.equivFinsuppOfBasisLeft b y i).1 a := fun y => by
    induction y with
    | zero => simp only [map_zero, ZeroMemClass.coe_zero, LinearMap.zero_apply, Finsupp.coe_zero,
        Pi.zero_apply]
    | tmul r P =>
      rw [hom_tmul_apply, slice_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        mul_one]
      rfl
    | add y z hy hz =>
      rw [map_add, map_add, Finsupp.add_apply]
      change slice (b.coord i) ((hom k A R y).1 (1 ⊗ₜ a) + (hom k A R z).1 (1 ⊗ₜ a)) = _
      rw [map_add, hy, hz]
      rfl
  rw [← h x, hx]
  exact map_zero (slice (b.coord i))

variable (k A R) in
/-- `R ⊗ D(A) → D_R(R ⊗ A)` is surjective if `A` is finitely generated. -/
theorem hom_surjective [Algebra.FiniteType k A] : Function.Surjective (hom k A R) := by
  classical
  let b := Module.Free.chooseBasis k R
  intro Q
  obtain ⟨n, hn⟩ := exists_mem_diffOpOrderLT Q
  obtain ⟨F, hF, hd⟩ := exists_finite_determining (k := k) (A := A) n
  let T : Finset (Module.Free.ChooseBasisIndex k R) :=
    hF.toFinset.biUnion fun f => (TensorProduct.equivFinsuppOfBasisLeft b (Q.1 (1 ⊗ₜ f))).support
  let P (i : Module.Free.ChooseBasisIndex k R) : diffOp k A :=
    ⟨sliceOp (b.coord i) Q.1, mem_diffOp (sliceOp_mem _ n _ hn)⟩
  have hP : ∀ i ∉ T, P i = 0 := fun i hi => Subtype.ext <|
    hd _ (sliceOp_mem _ n _ hn) fun f hf => by
      by_contra h
      refine hi (Finset.mem_biUnion.2 ⟨f, hF.mem_toFinset.2 hf, Finsupp.mem_support_iff.2 ?_⟩)
      rwa [TensorProduct.equivFinsuppOfBasisLeft_apply]
  refine ⟨∑ i ∈ T, b i ⊗ₜ P i, Subtype.ext (TensorProduct.AlgebraTensorModule.ext fun r a => ?_)⟩
  have h1 : Q.1 (1 ⊗ₜ a) = ∑ i ∈ T, b i ⊗ₜ (P i).1 a := by
    refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
    rw [map_sum, Finsupp.finsetSum_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
    simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne' hj, zero_smul])
      fun hi => by rw [hP i hi, ZeroMemClass.coe_zero, LinearMap.zero_apply, smul_zero],
      Finsupp.single_eq_same, one_smul]
    rfl
  have h2 : (hom k A R (∑ i ∈ T, b i ⊗ₜ P i)).1 = ∑ i ∈ T, (hom k A R (b i ⊗ₜ P i)).1 := by
    rw [map_sum]
    exact map_sum (diffOp R (R ⊗[k] A)).val _ _
  change (hom k A R (∑ i ∈ T, b i ⊗ₜ P i)).1 (r ⊗ₜ a) = Q.1 (r ⊗ₜ a)
  rw [h2, LinearMap.sum_apply, ← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, h1,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, hom_tmul_apply, mul_one]

variable (k A R) in
/-- **Differential operators commute with extension of scalars**: `R ⊗ D(A) ≃ D_R(R ⊗ A)` for a
finitely generated algebra `A` and an algebra `R` that is free as a module. -/
def equiv [Algebra.FiniteType k A] : R ⊗[k] diffOp k A ≃ₐ[R] diffOp R (R ⊗[k] A) :=
  AlgEquiv.ofBijective (hom k A R) ⟨hom_injective k A R, hom_surjective k A R⟩

/-- The isomorphism is the homomorphism `hom`. -/
@[simp] theorem equiv_apply [Algebra.FiniteType k A] (x : R ⊗[k] diffOp k A) :
    equiv k A R x = hom k A R x := rfl

end Equiv

section Natural

variable {S : Type*} [CommRing S] [Algebra k S]

/-- The homomorphisms `R ⊗ D(A) → D_R(R ⊗ A)` are compatible with homomorphisms `f : R → S`. -/
theorem hom_map (f : R →ₐ[k] S) (x : R ⊗[k] diffOp k A) (y : R ⊗[k] A) :
    (hom k A S (Algebra.TensorProduct.map f (AlgHom.id k (diffOp k A)) x)).1
        (Algebra.TensorProduct.map f (AlgHom.id k A) y) =
      Algebra.TensorProduct.map f (AlgHom.id k A) ((hom k A R x).1 y) := by
  induction x with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero, LinearMap.zero_apply]
  | tmul r P =>
    induction y with
    | zero => simp only [map_zero]
    | tmul s a =>
      rw [hom_tmul_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply, AlgHom.id_apply,
        hom_tmul_apply, map_mul]
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, map_add]
  | add x x' hx hx' => rw [map_add, hom_add_apply, hom_add_apply, map_add, hx, hx']

end Natural

section Transport

variable {B : Type*} [CommRing B] [Algebra k B]

/-- Transport of structure along an automorphism keeps the order of an operator. -/
theorem conj_mem (e : B ≃ₐ[k] B) (n : ℕ) : ∀ P : Module.End k B,
    P ∈ diffOpOrderLT (AlgHom.id k B) n →
      e.toLinearMap ∘ₗ P ∘ₗ e.symm.toLinearMap ∈ diffOpOrderLT (AlgHom.id k B) n := by
  induction n with
  | zero =>
    intro P hP
    rw [(Submodule.mem_bot _).1 hP, LinearMap.zero_comp, LinearMap.comp_zero]
    exact zero_mem _
  | succ n ih =>
    intro P hP b
    have h : diffOpCommutator (AlgHom.id k B) (e.toLinearMap ∘ₗ P ∘ₗ e.symm.toLinearMap) b =
        e.toLinearMap ∘ₗ diffOpCommutator (AlgHom.id k B) P (e.symm b) ∘ₗ e.symm.toLinearMap :=
      LinearMap.ext fun x => by
        change e (P (e.symm (b * x))) - b * e (P (e.symm x)) =
          e (P (e.symm b * e.symm x) - e.symm b * P (e.symm x))
        rw [map_mul e.symm, map_sub, map_mul e, AlgEquiv.apply_symm_apply]
    rw [h]
    exact ih _ (hP _)

/-- Transport of structure along an automorphism `e` of `B`: the operator `P` goes to `e P e⁻¹`. -/
def conjHom (e : B ≃ₐ[k] B) : diffOp k B →ₐ[k] diffOp k B :=
  ((e.toLinearEquiv.conjAlgEquiv k).toAlgHom.comp (diffOp k B).val).codRestrict _ fun P => by
    obtain ⟨n, hn⟩ := exists_mem_diffOpOrderLT P
    exact mem_diffOp (conj_mem e n _ hn)

/-- Transport of structure along an automorphism `e` of `B`, as an automorphism of `D(B)`. -/
def conj (e : B ≃ₐ[k] B) : diffOp k B ≃ₐ[k] diffOp k B :=
  AlgEquiv.ofAlgHom (conjHom e) (conjHom e.symm)
    (AlgHom.ext fun P => Subtype.ext (LinearMap.ext fun x => by
      change e (e.symm (P.1 (e.symm.symm (e.symm x)))) = P.1 x
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]))
    (AlgHom.ext fun P => Subtype.ext (LinearMap.ext fun x => by
      change e.symm (e (P.1 (e.symm (e.symm.symm x)))) = P.1 x
      rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply]))

/-- The transported operator. -/
theorem conj_apply (e : B ≃ₐ[k] B) (P : diffOp k B) (x : B) :
    (conj e P).1 x = e (P.1 (e.symm x)) := rfl

variable [Module.Free k R] [Algebra.FiniteType k A]

/-- **Transport of structure on `R ⊗ D(A)`** along an automorphism of the `R`-algebra `R ⊗ A`. -/
def transport (e : R ⊗[k] A ≃ₐ[R] R ⊗[k] A) : R ⊗[k] diffOp k A ≃ₐ[R] R ⊗[k] diffOp k A :=
  (equiv k A R).trans ((conj e).trans (equiv k A R).symm)

/-- The transported operator acts on the transported function. -/
theorem transport_apply (e : R ⊗[k] A ≃ₐ[R] R ⊗[k] A) (x : R ⊗[k] diffOp k A) (y : R ⊗[k] A) :
    (hom k A R (transport e x)).1 (e y) = e ((hom k A R x).1 y) := by
  have h : hom k A R (transport e x) = conj e (hom k A R x) :=
    (equiv k A R).apply_symm_apply (conj e (hom k A R x))
  rw [h, conj_apply, AlgEquiv.symm_apply_apply]

/-- An element of `R ⊗ D(A)` that acts on `R ⊗ A` as the transport of `x` is the transport. -/
theorem eq_transport {e : R ⊗[k] A ≃ₐ[R] R ⊗[k] A} {x x' : R ⊗[k] diffOp k A}
    (h : ∀ y, (hom k A R x').1 (e y) = e ((hom k A R x).1 y)) : x' = transport e x :=
  hom_injective k A R (Subtype.ext (LinearMap.ext fun z => by
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [h, transport_apply]))

/-- Transport along the identity. -/
theorem transport_one : transport (1 : R ⊗[k] A ≃ₐ[R] R ⊗[k] A) = 1 :=
  AlgEquiv.ext fun _ => (eq_transport fun _ => rfl).symm

/-- Transport along a composite. -/
theorem transport_mul (e e' : R ⊗[k] A ≃ₐ[R] R ⊗[k] A) :
    transport (e * e') = transport e * transport e' :=
  AlgEquiv.ext fun x => (eq_transport fun y => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, transport_apply,
      transport_apply]).symm

/-- Transport is natural in `R`. -/
theorem transport_map {S : Type*} [CommRing S] [Algebra k S] [Module.Free k S] (f : R →ₐ[k] S)
    (e : R ⊗[k] A ≃ₐ[R] R ⊗[k] A) (e' : S ⊗[k] A ≃ₐ[S] S ⊗[k] A)
    (h : ∀ y, e' (Algebra.TensorProduct.map f (AlgHom.id k A) y) =
      Algebra.TensorProduct.map f (AlgHom.id k A) (e y)) (x : R ⊗[k] diffOp k A) :
    transport e' (Algebra.TensorProduct.map f (AlgHom.id k (diffOp k A)) x) =
      Algebra.TensorProduct.map f (AlgHom.id k (diffOp k A)) (transport e x) := by
  refine (eq_transport fun y => ?_).symm
  induction y with
  | zero => simp only [map_zero]
  | tmul s a =>
    have h1 : s ⊗ₜ[k] a = s • Algebra.TensorProduct.map f (AlgHom.id k A) (1 ⊗ₜ[k] a) := by
      rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul, map_smul, h, hom_map, transport_apply, hom_map, h]
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

end Transport

end ComplementaryLemmas.DiffOpBaseChange
