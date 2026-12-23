import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Classical
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Highest vectors of Serre families over any field of characteristic zero

The older theorem on highest vectors is for an algebraically closed field and an index set in
the lowest universe. A family with Serre's relations for a Cartan datum of finite type, acting on
a finite-dimensional space over any field of characteristic zero, is carried to an algebraic
closure and renumbered; the vector found there descends, as the equations of a highest vector are
linear with coefficients in the field.

## Main results

* `Export.SerreFamily.exists_highest`: highest vectors over any field of characteristic zero.
* `Export.SerreFamily.exists_highest_toLieAlgebra`: the same for an action of Serre's Lie algebra.
-/

noncomputable section

open scoped TensorProduct
open Canon.SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Export.SerreFamily

/-- A homomorphism of Lie rings carries Serre's relations to the images. -/
theorem map {I : Type*} {A : Matrix I I ℤ} {L L' F : Type*} [LieRing L] [LieRing L']
    [FunLike F L L'] [AddMonoidHomClass F L L'] (φ : F)
    (hφ : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆) {H E G : I → L} (h : IsSerreFamily A L H E G) :
    IsSerreFamily A L' (fun i => φ (H i)) (fun i => φ (E i)) (fun i => φ (G i)) := by
  have hit : ∀ (a b : L) (n : ℕ),
      φ ((fun z => ⁅a, z⁆)^[n] b) = (fun z => ⁅φ a, z⁆)^[n] (φ b) := fun a b n =>
    Function.Semiconj.iterate_right (fun z => hφ a z) n b
  exact
  { lie_H_H := fun i j => by rw [← hφ, h.lie_H_H, map_zero]
    lie_E_F_self := fun i => by rw [← hφ, h.lie_E_F_self]
    lie_E_F_ne := fun i j hij => by rw [← hφ, h.lie_E_F_ne i j hij, map_zero]
    lie_H_E := fun i j => by rw [← hφ, h.lie_H_E, map_zsmul]
    lie_H_F := fun i j => by rw [← hφ, h.lie_H_F, map_neg, map_zsmul]
    serre_E := fun i j => by rw [← hφ, ← hit, h.serre_E, map_zero]
    serre_F := fun i j => by rw [← hφ, ← hit, h.serre_F, map_zero] }

/-- Renumbering keeps Serre's relations. -/
theorem comp {I J : Type*} {A : Matrix I I ℤ} {L : Type*} [LieRing L] {H E G : I → L}
    (h : IsSerreFamily A L H E G) (e : J → I) (he : Function.Injective e) :
    IsSerreFamily (A.submatrix e e) L (H ∘ e) (E ∘ e) (G ∘ e) where
  lie_H_H _ _ := h.lie_H_H _ _
  lie_E_F_self _ := h.lie_E_F_self _
  lie_E_F_ne _ _ hij := h.lie_E_F_ne _ _ (he.ne hij)
  lie_H_E _ _ := h.lie_H_E _ _
  lie_H_F _ _ := h.lie_H_F _ _
  serre_E _ _ := h.serre_E _ _
  serre_F _ _ := h.serre_F _ _

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Operators with no common non-zero root on a subspace have none on its extension of
scalars. -/
theorem descent {L : Type*} [Field L] [Algebra K L] {ι : Type*} [Finite ι]
    (T : ι → Module.End K M) (N : Submodule K M) {x : L ⊗[K] M} (hx : x ∈ N.baseChange L)
    (hT : ∀ a, (T a).baseChange L x = 0) (h : ∀ n ∈ N, (∀ a, T a n = 0) → n = 0) : x = 0 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨w, rfl⟩ := hx
  let Φ : N →ₗ[K] ι → M := LinearMap.pi fun a => (T a).comp N.subtype
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun n hn =>
    Subtype.ext (h n n.2 fun a => congrFun hn a)
  have key : ∀ u : L ⊗[K] N, TensorProduct.piRight K L L (fun _ : ι => M) (Φ.lTensor L u) =
      fun a => (T a).baseChange L (N.subtype.baseChange L u) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => funext a; simp
    | tmul l n => funext a; simp [Φ]
    | add u v hu hv => rw [map_add, map_add, hu, hv]; funext a; simp
  have h0 : Φ.lTensor L w = 0 :=
    (TensorProduct.piRight K L L (fun _ : ι => M)).injective <| by
      rw [key, map_zero]
      exact funext hT
  have hw : w = 0 := Module.Flat.lTensor_preserves_injective_linearMap (M := L) Φ hΦ
    (by rw [h0, map_zero])
  rw [hw, map_zero]

variable [CharZero K] [FiniteDimensional K M]

/-- In finite type a Serre family on a finite-dimensional space has, in every non-zero subspace
stable under the raising and lowering operators, a highest vector of integral weight. -/
theorem exists_highest {I : Type*} [Fintype I] {C : QuantumGroup.CartanDatum I}
    (hC : C.IsFiniteType) {H E G : I → Module.End K M}
    (h : IsSerreFamily C.cartan (Module.End K M) H E G) {N : Submodule K M}
    (hE : ∀ i, ∀ n ∈ N, E i n ∈ N) (hG : ∀ i, ∀ n ∈ N, G i n ∈ N) (hN0 : N ≠ ⊥) :
    ∃ v ∈ N, v ≠ 0 ∧ (∀ i, E i v = 0) ∧ ∃ μ : I → ℤ, ∀ i, H i v = (μ i : K) • v := by
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let C' : QuantumGroup.CartanDatum (Fin (Fintype.card I)) :=
    { cartan := C.cartan.submatrix e e
      d := fun i => C.d (e i)
      cartan_diag := fun i => C.cartan_diag (e i)
      cartan_nonpos := fun _ _ hij => C.cartan_nonpos _ _ (e.injective.ne hij)
      d_pos := fun i => C.d_pos (e i)
      symm := fun i j => C.symm (e i) (e j) }
  have hC' : C'.IsFiniteType := fun β hβ => by
    have := hC (β ∘ e.symm) fun h0 => hβ (funext fun i => by simpa using congrFun h0 (e i))
    refine lt_of_lt_of_eq this ?_
    rw [QuantumGroup.CartanDatum.rootNorm_eq_sum, QuantumGroup.CartanDatum.rootNorm_eq_sum,
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]
    simp [C']
  let L := AlgebraicClosure K
  let φ : Module.End K M →ₐ[K] Module.End L (L ⊗[K] M) := Module.End.baseChangeHom K L M
  have hs : IsSerreFamily (Matrix.of C'.toOther.a) (Module.End L (L ⊗[K] M))
      (fun i => φ (H (e i))) (fun i => φ (E (e i))) (fun i => φ (G (e i))) :=
    map φ (fun x y => by
      simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]) (comp h e e.injective)
  let π := lift (k := L) hs
  let N' := N.baseChange L
  have hstab : ∀ (T : Module.End K M), (∀ n ∈ N, T n ∈ N) → ∀ x ∈ N', φ T x ∈ N' :=
    fun T hT x hx => by
      have hle : N' ≤ N'.comap (φ T) := by
        refine (Submodule.baseChange_eq_span L N).le.trans (Submodule.span_le.2 ?_)
        rintro _ ⟨n, hn, rfl⟩
        exact Submodule.tmul_mem_baseChange_of_mem 1 (hT n hn)
      exact hle hx
  let S : LieSubalgebra L (Matrix.ToLieAlgebra L (Matrix.of C'.toOther.a)) :=
    { carrier := {x | ∀ n ∈ N', π x n ∈ N'}
      zero_mem' := fun n _ => by simp
      add_mem' := fun {x y} hx hy n hn => by
        simpa using add_mem (hx n hn) (hy n hn)
      smul_mem' := fun c x hx n hn => by simpa using N'.smul_mem c (hx n hn)
      lie_mem' := fun {x y} hx hy n hn => by
        rw [π.map_lie, LieRing.of_associative_ring_bracket]
        exact sub_mem (hx _ (hy n hn)) (hy _ (hx n hn)) }
  have hN' : ∀ x, ∀ n ∈ N', π x n ∈ N' := fun x => eq_top_of_genE_genF_mem _ S
    (fun i n hn => by rw [(lift_gen hs i).2.1]; exact hstab _ (hE (e i)) n hn)
    (fun i n hn => by rw [(lift_gen hs i).2.2]; exact hstab _ (hG (e i)) n hn) x
  have hN'0 : N' ≠ ⊥ := fun h0 =>
    hN0 (Submodule.baseChange_injective (A := L) (by simpa using h0))
  obtain ⟨x, hx, hx0, hxE, μ, hxH⟩ :=
    Canon.SerreAlgebra.exists_highest (C'.isFiniteType_toOther hC') π hN' hN'0
  by_contra hcon
  refine hx0 (descent (ι := I ⊕ I) (Sum.elim E fun i => H i - (μ (e.symm i) : K) • 1) N hx
    (fun a => ?_) fun n hn h0 => ?_)
  · rcases a with i | i
    · have := hxE (e.symm i)
      rw [(lift_gen hs _).2.1, e.apply_symm_apply] at this
      exact this
    · have := hxH (e.symm i)
      rw [(lift_gen hs _).1, e.apply_symm_apply] at this
      simp only [Sum.elim_inr, LinearMap.baseChange_sub, LinearMap.sub_apply, sub_eq_zero,
        LinearMap.baseChange_smul, LinearMap.smul_apply, LinearMap.baseChange_one,
        Module.End.one_apply]
      exact this.trans (Int.cast_smul_eq_zsmul _ _ _) |>.trans (Int.cast_smul_eq_zsmul _ _ _).symm
  · by_contra hn0
    exact hcon ⟨n, hn, hn0, fun i => h0 (Sum.inl i), fun i => μ (e.symm i), fun i => by
      simpa [sub_eq_zero] using h0 (Sum.inr i)⟩

/-- Every non-zero invariant subspace of a finite-dimensional action of Serre's Lie algebra of a
Cartan datum of finite type has a highest vector of integral weight. -/
theorem exists_highest_toLieAlgebra {I : Type*} [Fintype I] [DecidableEq I]
    {C : QuantumGroup.CartanDatum I} (hC : C.IsFiniteType)
    (π : Matrix.ToLieAlgebra K C.cartan →ₗ⁅K⁆ Module.End K M) {N : Submodule K M}
    (hN : ∀ x, ∀ n ∈ N, π x n ∈ N) (hN0 : N ≠ ⊥) :
    ∃ v ∈ N, v ≠ 0 ∧ (∀ i, π (genE K C.cartan i) v = 0) ∧
      ∃ μ : I → ℤ, ∀ i, π (genH K C.cartan i) v = (μ i : K) • v :=
  exists_highest hC (map π π.map_lie isSerreFamily_gen)
    (fun _ => hN _) (fun _ => hN _) hN0

end Export.SerreFamily

end
