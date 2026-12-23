/-
Diagonalisation and inertia of hermitian forms.
-/
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Complex.Basic

/-!
# Hermitian forms over a field with involution

A hermitian form over a field with a nontrivial involution has an orthogonal basis, which can be
chosen to start with any given anisotropic vector.  For diagonal real forms on complex coordinate
spaces an injective map into a subspace where the form is not positive has small dimension; this
is the inertia count.

## Main definitions

* `AlgConc.diagValue σ c x y`: the value `∑ i, c i * x i * σ (y i)` of a diagonal form.

## Main results

* `AlgConc.exists_orthogonalBasis`: an orthogonal basis.
* `AlgConc.exists_congr_cons`: a diagonal form contains `⟨b⟩` for each value `b ≠ 0` it takes.
* `AlgConc.finrank_le_card_nonpos`: the inertia count.

This file contains lemmas and auxiliary definitions only.
-/

open Module ComplexConjugate

namespace AlgConc

variable {E : Type*} [Field E]

/-- The value of a diagonal hermitian form. -/
def diagValue (σ : E ≃+* E) {ι : Type*} [Fintype ι] (c : ι → E) (x y : ι → E) : E :=
  ∑ i, c i * x i * σ (y i)

/-- The diagonal form as a linear functional in the first variable. -/
def diagFunctional (σ : E ≃+* E) {ι : Type*} [Fintype ι] (c : ι → E) (y : ι → E) :
    (ι → E) →ₗ[E] E where
  toFun x := diagValue σ c x y
  map_add' x x' := by
    simp only [diagValue, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [diagValue, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The diagonal form is hermitian. -/
theorem map_diagValue {σ : E ≃+* E} (hσ : ∀ a, σ (σ a) = a) {ι : Type*} [Fintype ι] {c : ι → E}
    (hc : ∀ i, σ (c i) = c i) (x y : ι → E) : σ (diagValue σ c x y) = diagValue σ c y x := by
  simp only [diagValue, map_sum, map_mul, hc, hσ]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The diagonal form on a standard basis vector. -/
theorem diagValue_single {σ : E ≃+* E} {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → E)
    (x : ι → E) (i : ι) : diagValue σ c x (Pi.single i 1) = c i * x i := by
  rw [diagValue, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

section Basis

variable {σ : E ≃+* E} (hσ : ∀ a, σ (σ a) = a) {s : E} (hs : σ s = -s) (hs0 : s ≠ 0)
  (h2 : (2 : E) ≠ 0)

include hs hs0 h2

/-- A hermitian form that vanishes on the diagonal vanishes. -/
theorem eq_zero_of_forall_self_eq_zero {W : Type*} [AddCommGroup W] [Module E W]
    (H : W → W →ₗ[E] E) (hH : ∀ x y, σ (H y x) = H x y) (h0 : ∀ x, H x x = 0) (x y : W) :
    H y x = 0 := by
  have lin : ∀ x y z, H (x + y) z = H x z + H y z := fun x y z => by
    rw [← hH, map_add, map_add, hH, hH]
  have smul : ∀ (a : E) x z, H (a • x) z = σ a * H x z := fun a x z => by
    rw [← hH, map_smul, smul_eq_mul, map_mul, hH]
  have e1 : H y x + H x y = 0 := by
    have := h0 (x + y)
    rw [lin, map_add, map_add, h0, h0, zero_add, add_zero] at this
    rwa [add_comm] at this
  have e2 : H y (s • x) + H (s • x) y = 0 := by
    have := h0 (s • x + y)
    rw [lin, map_add, map_add, h0, h0, zero_add, add_zero] at this
    rwa [add_comm] at this
  rw [map_smul, smul, smul_eq_mul, hs] at e2
  have : (2 * s) * H y x = 0 := by linear_combination e2 + s * e1
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 hs0)

/-- **Orthogonal bases.**  A nondegenerate hermitian form has an orthogonal basis, with values
that are invariant and not zero. -/
theorem exists_orthogonalBasis {W : Type*} [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (H : W → W →ₗ[E] E) (hH : ∀ x y, σ (H y x) = H x y)
    (hnd : ∀ x, (∀ y, H y x = 0) → x = 0) :
    ∃ b : Basis (Fin (finrank E W)) E W,
      (∀ i j, i ≠ j → H (b j) (b i) = 0) ∧ ∀ i, H (b i) (b i) ≠ 0 := by
  generalize hn : finrank E W = n
  induction n generalizing W with
  | zero =>
    have : Subsingleton W := finrank_zero_iff.1 hn
    exact ⟨Basis.empty W, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ : ∃ v, H v v ≠ 0 := by
      by_contra! h0
      have : Nontrivial W := nontrivial_of_finrank_eq_succ hn
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      exact hw (hnd w fun y => eq_zero_of_forall_self_eq_zero hs hs0 h2 H hH h0 w y)
    let K : Submodule E W := LinearMap.ker (H v)
    have hK : finrank E K = n := by
      have h := LinearMap.finrank_range_add_finrank_ker (H v)
      have hr : finrank E (LinearMap.range (H v)) = 1 := by
        rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h => hv (by simp [h])),
          finrank_top, finrank_self]
      rw [hn, hr] at h
      show finrank E (LinearMap.ker (H v)) = n
      omega
    let H' : K → K →ₗ[E] E := fun y => (H y).comp K.subtype
    have hnd' : ∀ x : K, (∀ y, H' y x = 0) → x = 0 := by
      intro x hx
      refine Subtype.ext (hnd x fun y => ?_)
      have hy : y - (H v y / H v v) • v ∈ K := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
      have h1 : H (y - (H v y / H v v) • v) x = 0 := hx ⟨_, hy⟩
      have h2 : H v (x : W) = 0 := x.2
      rw [← hH, map_sub, map_smul, smul_eq_mul, map_sub, map_mul, hH, hH, h2, mul_zero,
        sub_zero] at h1
      exact h1
    obtain ⟨b, hb, hb0⟩ := ih H' (fun x y => hH x y) hnd' hK
    have hli : ∀ (c : E), ∀ x ∈ K, c • v + x = 0 → c = 0 := by
      intro c x hx h
      have := congrArg (H v) h
      rw [map_add, map_smul, map_zero, LinearMap.mem_ker.1 hx, add_zero, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hv
    have hsp : ∀ z : W, ∃ c : E, z + c • v ∈ K := fun z => ⟨-(H v z / H v v), by
      rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hv,
        add_neg_cancel]⟩
    refine ⟨Basis.mkFinCons v b hli hsp, ?_, ?_⟩
    · have hcons : ∀ i, Basis.mkFinCons v b hli hsp i =
          (Fin.cons v (fun i => (b i : W)) : Fin (n + 1) → W) i :=
        fun i => by rw [Basis.coe_mkFinCons]; rfl
      intro i j hij
      rw [hcons, hcons]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          rw [Fin.cons_zero, Fin.cons_succ, ← hH, LinearMap.mem_ker.1 (b j).2, map_zero]
      | succ i =>
        induction j using Fin.cases with
        | zero => rw [Fin.cons_zero, Fin.cons_succ]; exact (b i).2
        | succ j =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hb i j fun h => hij (congrArg Fin.succ h)
    · have hcons : ∀ i, Basis.mkFinCons v b hli hsp i =
          (Fin.cons v (fun i => (b i : W)) : Fin (n + 1) → W) i :=
        fun i => by rw [Basis.coe_mkFinCons]; rfl
      intro i
      rw [hcons]
      induction i using Fin.cases with
      | zero => rwa [Fin.cons_zero]
      | succ i => rw [Fin.cons_succ]; exact hb0 i

include hσ in
/-- **Splitting off a value.**  If the diagonal form of `c` takes the value `b ≠ 0` it is
isometric to the diagonal form of `b` followed by some others. -/
theorem exists_congr_cons {n : ℕ} (c : Fin (n + 1) → E) (hc : ∀ i, σ (c i) = c i)
    (hc0 : ∀ i, c i ≠ 0) (x : Fin (n + 1) → E) (hx : diagValue σ c x x ≠ 0) :
    ∃ (c' : Fin n → E) (P : (Fin (n + 1) → E) ≃ₗ[E] (Fin (n + 1) → E)),
      (∀ i, σ (c' i) = c' i) ∧ (∀ i, c' i ≠ 0) ∧
        ∀ u v, diagValue σ c (P u) (P v) =
          diagValue σ (Fin.cons (diagValue σ c x x) c') u v := by
  classical
  let H := diagFunctional σ c
  have hH : ∀ u v, σ (H v u) = H u v := fun u v => map_diagValue hσ hc u v
  let K : Submodule E (Fin (n + 1) → E) := LinearMap.ker (H x)
  have hKn : finrank E K = n := by
    have h := LinearMap.finrank_range_add_finrank_ker (H x)
    have hr : finrank E (LinearMap.range (H x)) = 1 := by
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h => hx
        (show H x x = 0 by simp [h])), finrank_top, finrank_self]
    rw [hr, finrank_fin_fun] at h
    show finrank E (LinearMap.ker (H x)) = n
    omega
  have hx' : ∀ y, diagValue σ c y x = H x y := fun y => rfl
  have hnd : ∀ u : K, (∀ v : K, H v u = 0) → u = 0 := by
    intro u hu
    refine Subtype.ext (funext fun i => ?_)
    have hy : Pi.single i 1 - (H x (Pi.single i 1) / H x x) • x ∈ K := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ (show H x x ≠ 0 from hx), sub_self]
    have h1 : H (Pi.single i 1 - (H x (Pi.single i 1) / H x x) • x) (u : Fin (n + 1) → E) = 0 :=
      hu ⟨_, hy⟩
    have h2 : H x (u : Fin (n + 1) → E) = 0 := u.2
    rw [← hH, map_sub, map_smul, smul_eq_mul, map_sub, map_mul, hH, hH, h2, mul_zero,
      sub_zero] at h1
    have h3 : diagValue σ c u (Pi.single i 1) = 0 := h1
    rw [diagValue_single] at h3
    exact (mul_eq_zero.1 h3).resolve_left (hc0 i)
  obtain ⟨b, hb, hb0⟩ := exists_orthogonalBasis hs hs0 h2 (W := K)
    (fun y => (H y).comp K.subtype) (fun u v => hH u v) hnd
  let e : Fin (finrank E K) ≃ Fin n := finCongr hKn
  let w : Fin (n + 1) → (Fin (n + 1) → E) := Fin.cons x fun i => (b (e.symm i) : Fin (n + 1) → E)
  let c' : Fin n → E := fun i => diagValue σ c (b (e.symm i)) (b (e.symm i))
  have horth : ∀ i j, diagValue σ c (w i) (w j) =
      if i = j then (Fin.cons (diagValue σ c x x) c' : Fin (n + 1) → E) i else 0 := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [w]
      | succ j =>
        simp only [w, Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j).symm]
        rw [← map_diagValue hσ hc, hx', LinearMap.mem_ker.1 (b (e.symm j)).2, map_zero]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [w, Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero i)]
        exact (b (e.symm i)).2
      | succ j =>
        simp only [w, Fin.cons_succ, Fin.succ_inj]
        split
        · next h => subst h; rfl
        · next h => exact hb _ _ fun h' => h (e.symm.injective h')
  let T : (Fin (n + 1) → E) →ₗ[E] (Fin (n + 1) → E) := Fintype.linearCombination E w
  have hT : ∀ u v, diagValue σ c (T u) (T v) =
      diagValue σ (Fin.cons (diagValue σ c x x) c') u v := by
    intro u v
    have e1 : ∀ y, diagValue σ c (T u) y = ∑ i, u i * diagValue σ c (w i) y := fun y => by
      show H y (T u) = _
      rw [Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl
    have e2 : ∀ y, diagValue σ c y (T v) = ∑ j, σ (v j) * diagValue σ c y (w j) := fun y => by
      rw [← map_diagValue hσ hc]
      show σ (H y (T v)) = _
      rw [Fintype.linearCombination_apply, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, smul_eq_mul, map_mul]
        exact congrArg _ (map_diagValue hσ hc _ _)
    rw [e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2, Finset.sum_eq_single i (fun j _ hj => by simp [horth, Ne.symm hj])
      (fun h => absurd (Finset.mem_univ i) h), horth, if_pos rfl]
    ring
  have hc'0 : ∀ i, (Fin.cons (diagValue σ c x x) c' : Fin (n + 1) → E) i ≠ 0 := by
    intro i
    induction i using Fin.cases with
    | zero => exact hx
    | succ i => rw [Fin.cons_succ]; exact hb0 _
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    funext i
    have h := hT u (Pi.single i 1)
    rw [diagValue_single, hu] at h
    simp only [diagValue, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (hc'0 i)
  exact ⟨c', LinearEquiv.ofInjectiveEndo T hTinj, fun i => map_diagValue hσ hc _ _,
    fun i => by simpa using hc'0 i.succ, hT⟩

end Basis

/-- **The inertia count.**  If a diagonal real form on complex coordinates is not positive on the
image of an injective map, the source has dimension at most the number of nonpositive entries. -/
theorem finrank_le_card_nonpos {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι → ℝ)
    (f : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f)
    (h : ∀ u, ∑ i, r i * Complex.normSq (f u i) ≤ 0) :
    Fintype.card κ ≤ Fintype.card {i // r i ≤ 0} := by
  let g : (κ → ℂ) →ₗ[ℂ] ({i // r i ≤ 0} → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Subtype.val)).comp f
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    refine hf ?_
    rw [map_zero]
    funext i
    by_cases hi : r i ≤ 0
    · exact congrFun hu ⟨i, hi⟩
    · have hall : ∀ j ∈ Finset.univ, 0 ≤ r j * Complex.normSq (f u j) := by
        intro j _
        by_cases hj : r j ≤ 0
        · rw [show f u j = 0 from congrFun hu ⟨j, hj⟩]
          simp
        · exact mul_nonneg (le_of_lt (not_le.1 hj)) (Complex.normSq_nonneg _)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hall).1
        (le_antisymm (h u) (Finset.sum_nonneg hall)) i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (ne_of_gt (not_le.1 hi)))
  have := LinearMap.finrank_le_finrank_of_injective hg
  simpa using this

end AlgConc
