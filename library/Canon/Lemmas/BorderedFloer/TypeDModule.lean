/-
Type D structures as modules over the ground ring.
-/
import Canon.BorderedFloer.TypeDStructure
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Type D structures as modules over the ground ring

A type D structure is a module `N` over the ground ring `k = F₂^I` of the algebra `A` with a linear
map `δ : N → A ⊗ N` such that `(μ₂ ⊗ 1)(1 ⊗ δ)δ + (μ₁ ⊗ 1)δ` vanishes.  If `N` is finite, it has a
basis of elements that each lie in one idempotent, and the matrix of `δ` in it is a type D structure
in the form of the library; every such matrix satisfies the equation.

## Main result

* `BorderedFloer.exists_typeDStructure_iff_structureEquation`
-/

open scoped TensorProduct

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [DecidableEq I]
  {N : Type*} [AddCommGroup N] [Module (I → ZMod 2) N]

private theorem eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  revert r
  decide

/-- A module over the ground ring has a finite basis of elements that each lie in one idempotent. -/
private theorem exists_basis (I N : Type*) [DecidableEq I] [AddCommGroup N] [Module (I → ZMod 2) N]
    [Fintype I] [Finite N] [Module (ZMod 2) N] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (ZMod 2) N) (idem : Fin n → I),
      ∀ x, (Pi.single (idem x) 1 : I → ZMod 2) • b x = b x := by
  let S : Set N := {n | ∃ i : I, (Pi.single i 1 : I → ZMod 2) • n = n}
  have hS : Submodule.span (ZMod 2) S = ⊤ := by
    refine eq_top_iff.2 fun n _ => ?_
    have h : ∑ i : I, (Pi.single i 1 : I → ZMod 2) • n = n := by
      rw [← Finset.sum_smul]
      exact (congrArg (· • n) (Finset.univ_sum_single (1 : I → ZMod 2))).trans (one_smul _ n)
    rw [← h]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, ?_⟩
    rw [smul_smul, ← Pi.single_mul, one_mul]
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent (ZMod 2) S
  choose i hi using fun x : s => hs x.2
  refine ⟨Nat.card s, (Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hS])).reindex
    (Finite.equivFin s), fun x => i ((Finite.equivFin s).symm x), fun x => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact hi ((Finite.equivFin s).symm x)

/-- Scalars of the ground ring in a basis of elements that each lie in one idempotent. -/
private theorem repr_smul_apply [Module (ZMod 2) N] {G : Type*} [Fintype G]
    {b : Module.Basis G (ZMod 2) N} {idem : G → I}
    (hb : ∀ x, (Pi.single (idem x) 1 : I → ZMod 2) • b x = b x) (r : I → ZMod 2) (n : N) (y : G) :
    b.repr (r • n) y = r (idem y) * b.repr n y := by
  have h1 (x : G) : r • b x = r (idem x) • b x := by
    have h : r * Pi.single (idem x) 1 = Pi.single (idem x) (r (idem x)) := by
      ext j
      obtain rfl | hj := eq_or_ne j (idem x)
      · simp
      · simp [hj]
    rw [← hb, smul_smul, h]
    obtain e | e := eq_zero_or_one (r (idem x)) <;> simp [e, hb]
  have h (x : G) (c : ZMod 2) : r • c • b x = (r (idem x) * c) • b x := by
    obtain rfl | rfl := eq_zero_or_one c
    · simp
    · rw [one_smul, mul_one, h1]
  conv_lhs => rw [← b.sum_repr n, Finset.smul_sum]
  simp_rw [h]
  exact congrFun (b.repr_sum_self fun x => r (idem x) * b.repr n x) y

variable [Fintype I] (D : GroundedDGA A I) [Module (I → ZMod 2) A]
  (hA : ∀ (r : I → ZMod 2) (a : A), r • a = a * ∑ i, r i • D.ι i)

omit [Module (I → ZMod 2) A] in
private theorem sum_single (i : I) : ∑ j, (Pi.single i 1 : I → ZMod 2) j • D.ι j = D.ι i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
    Pi.single_eq_same, one_smul]

include hA

/-- The coefficients of an element of `A ⊗ N`. -/
private theorem exists_coefficient [Module (ZMod 2) N] {G : Type*} [Fintype G]
    (b : Module.Basis G (ZMod 2) N) {idem : G → I}
    (hb : ∀ x, (Pi.single (idem x) 1 : I → ZMod 2) • b x = b x) (y : G) :
    ∃ F : A ⊗[I → ZMod 2] N →+ A, ∀ a n, F (a ⊗ₜ n) = b.repr n y • (a * D.ι (idem y)) := by
  let f : A →+ N →+ A := .mk' (fun a => .mk' (fun n => b.repr n y • (a * D.ι (idem y)))
    fun n n' => by rw [map_add, Finsupp.add_apply, add_smul]) fun a a' => by
      ext n
      simp [add_mul]
  refine ⟨TensorProduct.liftAddHom f fun r a n => ?_, fun a n => rfl⟩
  show b.repr n y • ((r • a) * D.ι (idem y)) = b.repr (r • n) y • (a * D.ι (idem y))
  have h : (∑ i, r i • D.ι i) * D.ι (idem y) = r (idem y) • D.ι (idem y) := by
    rw [Finset.sum_mul, Finset.sum_eq_single (idem y) (fun i _ hi => by
      rw [smul_mul_assoc, D.ι_mul_ι, if_neg hi, smul_zero]) (by simp), smul_mul_assoc, D.ι_mul_ι,
      if_pos rfl]
  rw [hA, mul_assoc, h, repr_smul_apply hb, mul_smul_comm, smul_smul, mul_comm]

/-- **Type D structures as modules**: a finite module `N` over the ground ring `k = F₂^I` with a
`k`-linear map `δ : N → A ⊗ N` satisfies the equation `(μ₂ ⊗ 1)(1 ⊗ δ)δ + (μ₁ ⊗ 1)δ = 0` exactly
when the matrix of `δ`, in a basis of elements that each lie in one idempotent, is a type D
structure.  Here `k` acts on `A` from the right, and `m` is `(μ₂ ⊗ 1)(1 ⊗ δ) + μ₁ ⊗ 1`. -/
theorem exists_typeDStructure_iff_structureEquation [SMulCommClass (I → ZMod 2) A A] [Finite N]
    (δ : N →+ A ⊗[I → ZMod 2] N)
    (hδ : ∀ (r : I → ZMod 2) (n : N), δ (r • n) = (∑ i, r i • D.ι i) • δ n) :
    (∃ m : A ⊗[I → ZMod 2] N →+ A ⊗[I → ZMod 2] N,
        (∀ a n, m (a ⊗ₜ n) = a • δ n + D.d a ⊗ₜ n) ∧ ∀ n, m (δ n) = 0) ↔
      ∃ (P : TypeDStructure D) (b : P.Gen → N), (∀ n, ∃! s : Finset P.Gen, n = ∑ x ∈ s, b x) ∧
        (∀ x, (Pi.single (P.idem x) 1 : I → ZMod 2) • b x = b x) ∧
          ∀ x, δ (b x) = ∑ y, P.δ x y ⊗ₜ b y := by
  classical
  constructor
  · rintro ⟨m, hm, hmδ⟩
    let _ : Module (ZMod 2) N := Module.compHom N (Pi.constRingHom I (ZMod 2))
    obtain ⟨k, b, idem, hb⟩ := exists_basis I N
    choose F hF using exists_coefficient D hA b hb
    have hsum (t : A ⊗[I → ZMod 2] N) : t = ∑ y, F y t ⊗ₜ b y := by
      induction t with
      | zero => simp
      | add t t' h h' =>
        conv_lhs => rw [h, h', ← Finset.sum_add_distrib]
        simp_rw [map_add, TensorProduct.add_tmul]
      | tmul a n =>
        conv_lhs => rw [← b.sum_repr n, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hF]
        obtain h | h := eq_zero_or_one (b.repr n y)
        · simp [h]
        · rw [h, one_smul, one_smul, ← sum_single D, ← hA, TensorProduct.smul_tmul, hb]
    have hsmul (y) (a : A) (t : A ⊗[I → ZMod 2] N) : F y (a • t) = a * F y t := by
      induction t with
      | zero => simp
      | add t t' h h' => rw [smul_add, map_add, h, h', map_add, mul_add]
      | tmul a' n => rw [TensorProduct.smul_tmul', hF, hF, smul_eq_mul, mul_assoc, mul_smul_comm]
    have hright (y) (t : A ⊗[I → ZMod 2] N) : F y t * D.ι (idem y) = F y t := by
      induction t with
      | zero => simp
      | add t t' h h' => rw [map_add, add_mul, h, h']
      | tmul a n => rw [hF, smul_mul_assoc, mul_assoc, D.ι_mul_ι, if_pos rfl]
    have hself (x y) (a : A) : F y (a ⊗ₜ b x) = if x = y then a * D.ι (idem y) else 0 := by
      rw [hF, b.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    refine ⟨{
      Gen := Fin k
      idem := idem
      δ := .of fun x y => F y (δ (b x))
      idem_mul_δ_mul_idem := fun x y => ?_
      relation := ?_ }, b, fun n => ?_, hb, fun x => hsum _⟩
    · rw [Matrix.of_apply, mul_assoc, hright, ← hsmul, ← sum_single D, ← hδ, hb]
    · ext x z
      have h := congrArg (F z) (hmδ (b x))
      rw [hsum (δ (b x)), map_sum, map_sum, map_zero] at h
      simp_rw [hm, map_add, hsmul, hself, Finset.sum_add_distrib] at h
      rw [Finset.sum_ite_eq' Finset.univ z, if_pos (Finset.mem_univ z)] at h
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply, ← h]
      simp only [Matrix.of_apply]
      congr 1
      conv_lhs => rw [← hright, D.d_mul, D.d_ι, mul_zero, add_zero]
    · have h (s : Finset (Fin k)) (y) : b.repr (∑ x ∈ s, b x) y = if y ∈ s then 1 else 0 := by
        simp [Finsupp.single_apply]
      refine ⟨Finset.univ.filter fun x => b.repr n x = 1, b.ext_elem fun y => ?_, fun s hs => ?_⟩
      · rw [h]
        obtain h | h := eq_zero_or_one (b.repr n y) <;> simp [h]
      · ext y
        have e := (congrArg (fun n => b.repr n y) hs).trans (h s y)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, ite_eq_left_iff]
        simp
  · rintro ⟨P, b, hb, -, hδb⟩
    have hε (r : I → ZMod 2) : D.d (∑ i, r i • D.ι i) = 0 := by simp [D.d_ι]
    let f : A →+ N →+ A ⊗[I → ZMod 2] N := .mk' (fun a => .mk' (fun n => a • δ n + D.d a ⊗ₜ n)
      fun n n' => by rw [map_add, smul_add, TensorProduct.tmul_add]; abel) fun a a' => by
        ext n
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_smul,
          TensorProduct.add_tmul]
        abel
    refine ⟨TensorProduct.liftAddHom f fun r a n => ?_, fun a n => rfl, fun n => ?_⟩
    · show (r • a) • δ n + D.d (r • a) ⊗ₜ n = a • δ (r • n) + D.d a ⊗ₜ (r • n)
      rw [hδ, smul_smul, ← TensorProduct.smul_tmul, hA, hA, D.d_mul, hε, mul_zero, add_zero]
    · obtain ⟨s, rfl, -⟩ := hb n
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      have h (z) : ∑ y, P.δ x y * P.δ y z + D.d (P.δ x z) = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun P.relation x) z
      calc _ = ∑ y, ((∑ z, (P.δ x y * P.δ y z) ⊗ₜ b z) + D.d (P.δ x y) ⊗ₜ b y) := by
            rw [hδb, map_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            show P.δ x y • δ (b y) + D.d (P.δ x y) ⊗ₜ b y = _
            rw [hδb, Finset.smul_sum]
            rfl
        _ = ∑ z, (∑ y, P.δ x y * P.δ y z + D.d (P.δ x z)) ⊗ₜ b z := by
            simp_rw [TensorProduct.add_tmul, TensorProduct.sum_tmul, Finset.sum_add_distrib]
            rw [Finset.sum_comm]
        _ = 0 := by simp [h]

end BorderedFloer
