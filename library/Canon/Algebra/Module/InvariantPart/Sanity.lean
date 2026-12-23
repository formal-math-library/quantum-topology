import Canon.Algebra.Module.InvariantPart
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.Hadic.PowerSeries
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the invariant part of a module

* General properties: the invariant part is the part killed by the kernel of the counit, it is
  stable under the algebra, and module homomorphisms respect it.
* Polynomial algebras and group algebras: the invariant part is an eigenspace, the kernel or
  the fixed vectors of the acting operators.
* The `h`-adic quantized enveloping algebra `U_h`: an element of a separated module is invariant
  exactly when the generators `E_i`, `F_i`, `H_i` kill it; all of the trivial module is
  invariant, the two-dimensional representation in rank one has no invariant but zero, and
  the unit of `U_h` is not invariant under left multiplication.
-/

namespace AlgHom

section General

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (ε : A →ₐ[R] R)
  {W : Type*} [AddCommMonoid W] [Module R W] [Module A W] [IsScalarTower R A W]

/-- An element is invariant when every element of the algebra acts on it as its counit. -/
theorem mem_invariantPart {w : W} : w ∈ ε.invariantPart W ↔ ∀ x : A, x • w = ε x • w :=
  Iff.rfl

/-- The invariant part is stable under the algebra. -/
theorem smul_mem_invariantPart {w : W} (hw : w ∈ ε.invariantPart W) (x : A) :
    x • w ∈ ε.invariantPart W := by
  rw [hw x]
  exact (ε.invariantPart W).smul_mem _ hw

/-- The kernel of the counit kills the invariant part. -/
theorem smul_eq_zero_of_mem_invariantPart {w : W} (hw : w ∈ ε.invariantPart W) {x : A}
    (hx : ε x = 0) : x • w = 0 := by
  rw [hw x, hx, zero_smul]

/-- A homomorphism of modules maps invariant elements to invariant elements. -/
theorem map_mem_invariantPart {W' : Type*} [AddCommMonoid W'] [Module R W'] [Module A W']
    [IsScalarTower R A W'] (f : W →ₗ[A] W') {w : W} (hw : w ∈ ε.invariantPart W) :
    f w ∈ ε.invariantPart W' := fun x => by
  rw [← map_smul, hw x, ← algebraMap_smul A (ε x) w, map_smul, algebraMap_smul]

/-- Over the ground ring, with the identity as counit, every element is invariant. -/
theorem invariantPart_id (W : Type*) [AddCommMonoid W] [Module R W] :
    (AlgHom.id R R).invariantPart W = ⊤ :=
  eq_top_iff.2 fun _ _ _ => rfl

end General

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (ε : A →ₐ[R] R)
  {W : Type*} [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

/-- The invariant part consists of the elements killed by the kernel of the counit, the
augmentation ideal. -/
theorem mem_invariantPart_iff_forall_ker {w : W} :
    w ∈ ε.invariantPart W ↔ ∀ x : A, ε x = 0 → x • w = 0 := by
  refine ⟨fun hw x hx => smul_eq_zero_of_mem_invariantPart ε hw hx, fun h x => ?_⟩
  have h1 := h (x - algebraMap R A (ε x)) (by rw [map_sub, AlgHom.commutes]; exact sub_self _)
  rw [sub_smul, algebraMap_smul, sub_eq_zero] at h1
  exact h1

end Ring

section Polynomial

open Polynomial Module

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (φ : Module.End R M)

/-- For the polynomial algebra with the evaluation at `c` as counit, acting through an
endomorphism `φ`, the invariant part is the eigenspace of `φ` for `c`. -/
theorem of_mem_invariantPart_aeval_iff (c : R) (m : M) :
    AEval'.of φ m ∈ (aeval c : R[X] →ₐ[R] R).invariantPart (AEval' φ) ↔ φ m = c • m := by
  constructor
  · intro h
    have h1 := h X
    rw [AEval'.X_smul_of, aeval_X, ← map_smul] at h1
    exact (AEval'.of φ).injective h1
  · intro h f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul, hp, hq, map_add, add_smul]
    | monomial n a =>
      have hpow : ∀ n : ℕ, (φ ^ n) m = c ^ n • m := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']
      rw [← C_mul_X_pow_eq_monomial, mul_smul, AEval'.X_pow_smul_of, Module.End.smul_def, hpow,
        AEval.C_smul, ← map_smul, ← map_smul, map_mul, aeval_C, map_pow, aeval_X, smul_smul]
      rfl

/-- With the evaluation at `0` as counit, the invariant part is the kernel of `φ`. -/
theorem of_mem_invariantPart_aeval_zero_iff (m : M) :
    AEval'.of φ m ∈ (aeval (0 : R) : R[X] →ₐ[R] R).invariantPart (AEval' φ) ↔ φ m = 0 := by
  rw [of_mem_invariantPart_aeval_iff, zero_smul]

/-- With the evaluation at `1` as counit, the invariant part consists of the fixed vectors. -/
theorem of_mem_invariantPart_aeval_one_iff (m : M) :
    AEval'.of φ m ∈ (aeval (1 : R) : R[X] →ₐ[R] R).invariantPart (AEval' φ) ↔ φ m = m := by
  rw [of_mem_invariantPart_aeval_iff, one_smul]

/-- For the exchange of the two coordinates of `ℤ × ℤ`, the vector `(1, 1)` is invariant. -/
theorem of_swap_mem_invariantPart :
    AEval'.of (LinearEquiv.prodComm ℤ ℤ ℤ : Module.End ℤ (ℤ × ℤ)) (1, 1) ∈
      (aeval (1 : ℤ) : ℤ[X] →ₐ[ℤ] ℤ).invariantPart
        (AEval' (LinearEquiv.prodComm ℤ ℤ ℤ : Module.End ℤ (ℤ × ℤ))) :=
  (of_mem_invariantPart_aeval_one_iff _ _).2 rfl

/-- For the exchange of the two coordinates of `ℤ × ℤ`, the vector `(1, 0)` is not invariant. -/
theorem of_swap_notMem_invariantPart :
    AEval'.of (LinearEquiv.prodComm ℤ ℤ ℤ : Module.End ℤ (ℤ × ℤ)) (1, 0) ∉
      (aeval (1 : ℤ) : ℤ[X] →ₐ[ℤ] ℤ).invariantPart
        (AEval' (LinearEquiv.prodComm ℤ ℤ ℤ : Module.End ℤ (ℤ × ℤ))) := fun h =>
  absurd (congrArg Prod.fst ((of_mem_invariantPart_aeval_one_iff _ _).1 h)) (by decide)

end Polynomial

section MonoidAlgebra

variable {k G W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid W] [Module k W]
  [Module (MonoidAlgebra k G) W] [IsScalarTower k (MonoidAlgebra k G) W]

/-- For a group algebra with its counit, the invariant part consists of the vectors fixed by
every group element. -/
theorem mem_invariantPart_counitAlgHom_monoidAlgebra_iff {w : W} :
    w ∈ (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).invariantPart W ↔
      ∀ g : G, MonoidAlgebra.of k G g • w = w := by
  constructor
  · intro h g
    have h1 := h (MonoidAlgebra.of k G g)
    rwa [Bialgebra.counitAlgHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.counit_single,
      CommSemiring.counit_apply, one_smul] at h1
  · intro h x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [h g, Bialgebra.counitAlgHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.counit_single,
        CommSemiring.counit_apply, one_smul]
    | add x y hx hy => rw [add_smul, hx, hy, map_add, add_smul]
    | smul r x hx => rw [smul_assoc, hx, map_smul, smul_assoc]

end MonoidAlgebra

section Pullback

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- A module `M` over an `R`-algebra `B`, with an `R`-algebra `A` acting through a homomorphism
`ρ : A → B`. -/
def Pullback (_ρ : A →ₐ[R] B) (M : Type*) : Type _ := M

variable (ρ : A →ₐ[R] B) (M : Type*) [AddCommMonoid M] [Module B M]

instance : AddCommMonoid (Pullback ρ M) := inferInstanceAs (AddCommMonoid M)

instance : Module A (Pullback ρ M) := Module.compHom M (ρ : A →+* B)

/-- An element of `A` acts on the pulled back module as its image in `B` acts on `M`. -/
theorem Pullback.smul_def (x : A) (m : Pullback ρ M) :
    x • m = (show Pullback ρ M from (ρ x • (show M from m) : M)) :=
  rfl

variable [Module R M] [IsScalarTower R B M]

instance : Module R (Pullback ρ M) := inferInstanceAs (Module R M)

instance : IsScalarTower R A (Pullback ρ M) :=
  ⟨fun r x m => by
    rw [Pullback.smul_def, Pullback.smul_def, map_smul]
    exact smul_assoc r (ρ x) (show M from m)⟩

end Pullback

end AlgHom

namespace QuantumGroup.UhB

open PowerSeries AlgHom

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

section Module

variable {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] [Module (UhB k C t) W]
  [IsScalarTower k⟦X⟧ (UhB k C t) W]

/-- The generators `E_i`, `F_i`, `H_i` of `U_h` kill the invariant part of a `U_h`-module. -/
theorem smul_eq_zero_of_mem_invariantPart_counit {w : W}
    (hw : w ∈ (counit k C t).invariantPart W) (i : I) :
    E k C t i • w = 0 ∧ F k C t i • w = 0 ∧ H k C t i • w = 0 :=
  ⟨smul_eq_zero_of_mem_invariantPart _ hw (counit_E k C t i),
    smul_eq_zero_of_mem_invariantPart _ hw (counit_F k C t i),
    smul_eq_zero_of_mem_invariantPart _ hw (counit_H k C t i)⟩

/-- The elements `K_i` of `U_h` fix the invariant part of a `U_h`-module. -/
theorem K_smul_of_mem_invariantPart_counit {w : W} (hw : w ∈ (counit k C t).invariantPart W)
    (i : I) : (K k C t i : UhB k C t) • w = w := by
  rw [hw, counit_K, one_smul]

/-- An element of a separated `U_h`-module is invariant exactly when the generators `E_i`,
`F_i`, `H_i` kill it. -/
theorem mem_invariantPart_counit_iff [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W] {w : W} :
    w ∈ (counit k C t).invariantPart W ↔
      ∀ i, E k C t i • w = 0 ∧ F k C t i • w = 0 ∧ H k C t i • w = 0 := by
  refine ⟨fun hw i => smul_eq_zero_of_mem_invariantPart_counit k C t hw i, fun hgen => ?_⟩
  -- the elements that act on `w` through the counit form a subalgebra
  let S : Subalgebra k⟦X⟧ (UhB k C t) :=
    { carrier := {x | x • w = counit k C t x • w}
      mul_mem' := fun {x y} hx hy => by
        change (x * y) • w = counit k C t (x * y) • w
        rw [mul_smul, show y • w = counit k C t y • w from hy, smul_comm x,
          show x • w = counit k C t x • w from hx, map_mul, smul_smul, mul_comm]
      add_mem' := fun {x y} hx hy => by
        change (x + y) • w = counit k C t (x + y) • w
        rw [add_smul, show x • w = counit k C t x • w from hx,
          show y • w = counit k C t y • w from hy, map_add, add_smul]
      algebraMap_mem' := fun r => by
        change algebraMap k⟦X⟧ (UhB k C t) r • w = counit k C t (algebraMap k⟦X⟧ _ r) • w
        rw [algebraMap_smul, AlgHom.commutes]
        rfl }
  have hS : ∀ x, x ∈ S ↔ x • w = counit k C t x • w := fun _ => Iff.rfl
  have hconst : ∀ a : FreeAlgebra k (I ⊕ I ⊕ I), mk k C t (PowerSeries.C a) ∈ S := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      have h1 : mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
          algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
        change _ = mk k C t (preScalar k (PowerSeries.C c))
        rw [preScalar, PowerSeries.map_C]
      rw [h1]
      exact S.algebraMap_mem _
    | grade1 x =>
      rcases x with i | i | i
      · rw [hS]
        change E k C t i • w = counit k C t (E k C t i) • w
        rw [(hgen i).1, counit_E, zero_smul]
      · rw [hS]
        change F k C t i • w = counit k C t (F k C t i) • w
        rw [(hgen i).2.1, counit_F, zero_smul]
      · rw [hS]
        change H k C t i • w = counit k C t (H k C t i) • w
        rw [(hgen i).2.2, counit_H, zero_smul]
    | mul a b ha hb =>
      rw [map_mul, map_mul]
      exact S.mul_mem ha hb
    | add a b ha hb =>
      rw [map_add, map_add]
      exact S.add_mem ha hb
  intro x
  obtain ⟨p, rfl⟩ := mk_surjective k C t x
  have hdiff : ∀ n : ℕ, ∃ z : W,
      mk k C t p • w - counit k C t (mk k C t p) • w = (X : k⟦X⟧) ^ n • z := by
    intro n
    obtain ⟨p', hp'⟩ := Hadic.exists_sub_trunc_eq p n
    have hp : p = ∑ i ∈ Finset.range n, X ^ i * PowerSeries.C (PowerSeries.coeff i p) +
        X ^ n * p' := by
      rw [← hp']
      abel
    have htr : mk k C t (∑ i ∈ Finset.range n, X ^ i * PowerSeries.C (PowerSeries.coeff i p)) ∈
        S := by
      rw [map_sum]
      refine S.sum_mem fun i _ => ?_
      rw [map_mul, map_pow, mk_X]
      exact S.mul_mem (S.pow_mem (S.smul_mem S.one_mem _) i) (hconst _)
    refine ⟨mk k C t p' • w - counit k C t (mk k C t p') • w, ?_⟩
    have hXn : mk k C t (X ^ n * p') = (X : k⟦X⟧) ^ n • mk k C t p' := by
      rw [map_mul, map_pow, mk_X, smul_pow, one_pow, smul_mul_assoc, one_mul]
    conv_lhs => rw [hp]
    rw [map_add, add_smul, map_add, add_smul, (hS _).1 htr, hXn, smul_assoc, map_smul,
      smul_assoc, smul_sub]
    abel
  have h0 : mk k C t p • w - counit k C t (mk k C t p) • w = 0 := by
    refine IsHausdorff.haus (I := Ideal.span {(X : k⟦X⟧)}) ‹_› _ fun n => ?_
    obtain ⟨z, hz⟩ := hdiff n
    rw [SModEq.zero, hz]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
      Submodule.mem_top
  exact sub_eq_zero.1 h0

end Module

/-- The trivial module of `U_h`, the ground ring with `U_h` acting through the counit, is
invariant as a whole. -/
theorem invariantPart_counit_pullback_counit :
    (counit k C t).invariantPart (Pullback (counit k C t) k⟦X⟧) = ⊤ :=
  eq_top_iff.2 fun w _ x => Pullback.smul_def (counit k C t) k⟦X⟧ x w

/-- The two-dimensional representation of `U_h` in rank one, on which `H` acts by
`diag(1, -1)`, has no invariant element but zero. -/
theorem invariantPart_counit_pullback_rankOneRep [Subsingleton I] [Nonempty I] :
    (counit k C t).invariantPart
      (Pullback ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k⟦X⟧ ≃ₐ[k⟦X⟧] _).toAlgHom.comp
        (rankOneRep k C t)) (Fin 2 → k⟦X⟧)) = ⊥ := by
  refine eq_bot_iff.2 fun w hw => ?_
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := hw (H k C t i)
  rw [counit_H, zero_smul, Pullback.smul_def, AlgHom.comp_apply, rankOneRep_H] at h1
  have h2 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k⟦X⟧).mulVec (show Fin 2 → k⟦X⟧ from w) =
      0 := h1
  have h3 := congrFun h2 0
  have h4 := congrFun h2 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h3 h4
  rw [Submodule.mem_bot]
  funext j
  fin_cases j
  · exact h3
  · exact h4

/-- Under left multiplication on `U_h` itself, the unit is not invariant. -/
theorem one_notMem_invariantPart_counit [Nontrivial k] [Subsingleton I] (i : I) :
    (1 : UhB k C t) ∉ (counit k C t).invariantPart (UhB k C t) := by
  intro h
  have h1 := (smul_eq_zero_of_mem_invariantPart_counit k C t h i).2.2
  rw [smul_eq_mul, mul_one] at h1
  have h2 := rankOneRep_H k C t i
  rw [h1, map_zero] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp at h3

end QuantumGroup.UhB
