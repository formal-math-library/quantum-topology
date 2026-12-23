import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Koszul differentials from contraction operators

Let `c₁, …, cₙ` and `w₁, …, wₙ` be endomorphisms of a module with `cᵢ cⱼ + cⱼ cᵢ = 0`, `cᵢ² = 0`
and `cᵢ wⱼ + wⱼ cᵢ = D δᵢⱼ` for a scalar `D`.  For a weakly regular sequence `x` the differential
`d = ∑ xᵢ cᵢ` has homology spanned, up to powers of `D`, by the vectors killed by all `cᵢ`.  With a
change of variables this computes the Koszul complex of `fᵢ = ∑ⱼ Pᵢⱼ xⱼ` up to powers of
`det P`, for any commutative ring.

## Main results

* `KoszulOperators.exists_pow_smul_eq`: cycles are boundaries plus vectors killed by contractions.
* `KoszulOperators.changeVariables`: contractions and wedges for a change of variables.
-/

namespace DerivedGeometry

variable {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E] {n : ℕ}

/-- Contraction and wedge operators anticommuting up to the scalar `D`. -/
structure KoszulOperators (E : Type*) [AddCommGroup E] [Module S E] (n : ℕ) (D : S) where
  /-- The contractions. -/
  c : Fin n → Module.End S E
  /-- The wedges. -/
  w : Fin n → Module.End S E
  c_c : ∀ i j v, c i (c j v) + c j (c i v) = 0
  c_self : ∀ i v, c i (c i v) = 0
  c_w : ∀ i j v, c i (w j v) + w j (c i v) = if i = j then D • v else 0

namespace KoszulOperators

variable {D : S} (K : KoszulOperators E n D) (x : Fin n → S)

/-- The Koszul differential of the first `m` elements. -/
def d (m : ℕ) : Module.End S E :=
  ∑ i : Fin n with i.val < m, x i • K.c i

theorem d_apply (m : ℕ) (v : E) :
    K.d x m v = ∑ i : Fin n with i.val < m, x i • K.c i v := by
  simp [d]

theorem d_eq_zero {m : ℕ} {v : E} (h : ∀ i : Fin n, i.val < m → K.c i v = 0) :
    K.d x m v = 0 := by
  rw [d_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_filter.1 hi).2, smul_zero]

/-- One more element adds one term to the differential. -/
theorem d_succ {m : ℕ} (hm : m < n) (v : E) :
    K.d x (m + 1) v = x ⟨m, hm⟩ • K.c ⟨m, hm⟩ v + K.d x m v := by
  rw [d_apply, d_apply]
  have : (Finset.univ.filter fun i : Fin n => i.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun i : Fin n => i.val < m) := by
    ext i
    simp [Fin.ext_iff]
    omega
  rw [this, Finset.sum_insert (by simp)]

/-- The differential anticommutes with the contractions. -/
theorem c_d (m : ℕ) (i : Fin n) (v : E) : K.c i (K.d x m v) = -K.d x m (K.c i v) := by
  rw [eq_neg_iff_add_eq_zero, d_apply, d_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, ← smul_add, K.c_c, smul_zero]

/-- The differential anticommutes with a later wedge. -/
theorem d_w_of_le {m : ℕ} {j : Fin n} (hj : m ≤ j.val) (v : E) :
    K.d x m (K.w j v) = -K.w j (K.d x m v) := by
  rw [eq_neg_iff_add_eq_zero, d_apply, d_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have : i ≠ j := fun h => by have := (Finset.mem_filter.1 hi).2; omega
  rw [map_smul, ← smul_add, K.c_w, if_neg this, smul_zero]

/-- The anticommutator of the differential with an earlier wedge is multiplication by `D xⱼ`. -/
theorem d_w_of_lt {m : ℕ} {j : Fin n} (hj : j.val < m) (v : E) :
    K.d x m (K.w j v) + K.w j (K.d x m v) = (x j * D) • v := by
  rw [d_apply, d_apply, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem j (by simp [hj]) fun i _ hij => by
      rw [map_smul, ← smul_add, K.c_w, if_neg hij, smul_zero],
    map_smul, ← smul_add, K.c_w, if_pos rfl, smul_smul]

/-- The image of the differential lies in the ideal of the elements times the module. -/
theorem d_mem (m : ℕ) (v : E) :
    K.d x m v ∈ Ideal.span (x '' {i : Fin n | i.val < m}) • (⊤ : Submodule S E) := by
  rw [d_apply]
  refine sum_mem fun i hi => Submodule.smul_mem_smul (Ideal.subset_span ?_) trivial
  exact ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩

/-- The contraction by `cᵢ` and then a product `cⱼ wⱼ` is that product and then `cᵢ`. -/
theorem c_c_w {i j : Fin n} (h : i ≠ j) (v : E) :
    K.c i (K.c j (K.w j v)) = K.c j (K.w j (K.c i v)) := by
  have h₁ := K.c_c i j (K.w j v)
  have h₂ := K.c_w i j v
  rw [if_neg h, add_eq_zero_iff_eq_neg] at h₂
  rw [add_eq_zero_iff_eq_neg] at h₁
  rw [h₁, h₂, map_neg, neg_neg]

/-- A map onto the vectors killed by the first `l` contractions that multiplies those killed by all
contractions by a power of `D`. -/
theorem exists_projection (l : ℕ) : ∃ (e : ℕ) (p : Module.End S E),
    (∀ (i : Fin n) (v : E), i.val < l → K.c i (p v) = 0) ∧
      ∀ v, (∀ i, K.c i v = 0) → p v = D ^ e • v := by
  induction l with
  | zero => exact ⟨0, 1, fun i _ h => absurd h (by omega), fun v _ => by simp⟩
  | succ l ih =>
    obtain ⟨e, p, hp, hv⟩ := ih
    by_cases hl : l < n
    · refine ⟨e + 1, K.c ⟨l, hl⟩ * K.w ⟨l, hl⟩ * p, fun i v hi => ?_, fun v h => ?_⟩
      · simp only [Module.End.mul_apply]
        by_cases hil : i = ⟨l, hl⟩
        · rw [hil, K.c_self]
        · have : i.val < l := by
            have : i.val ≠ l := fun e => hil (Fin.ext e)
            omega
          rw [K.c_c_w hil, hp i v this, map_zero, map_zero]
      · have h2 := K.c_w ⟨l, hl⟩ ⟨l, hl⟩ v
        rw [h ⟨l, hl⟩, map_zero, add_zero, if_pos rfl] at h2
        simp only [Module.End.mul_apply, hv v h, map_smul, h2, smul_smul, pow_succ]
    · exact ⟨e, p, fun i v _ => hp i v (by omega), hv⟩

/-- A vector killed by all contractions that lies in the ideal times the module is, up to a power
of `D`, a boundary. -/
theorem exists_vacuum_boundary {m : ℕ} {v : E} (hv : ∀ i, K.c i v = 0)
    (h : v ∈ Ideal.span (x '' {i : Fin n | i.val < m}) • (⊤ : Submodule S E)) :
    ∃ (e : ℕ) (ξ : E), (∀ i : Fin n, m ≤ i.val → K.c i ξ = 0) ∧ D ^ e • v = K.d x m ξ := by
  obtain ⟨e, p, hp, hpv⟩ := K.exists_projection n
  have key : ∀ u ∈ Ideal.span (x '' {i : Fin n | i.val < m}) • (⊤ : Submodule S E),
      ∃ ξ, (∀ i : Fin n, m ≤ i.val → K.c i ξ = 0) ∧ D • p u = K.d x m ξ := by
    intro u hu
    induction hu using Submodule.smul_induction_on' with
    | smul r hr y _ =>
      induction hr using Submodule.span_induction generalizing y with
      | mem r hr =>
        obtain ⟨j, hj, rfl⟩ := hr
        refine ⟨K.w j (p y), fun i hi => ?_, ?_⟩
        · have h := K.c_w i j (p y)
          rw [hp i y i.2, map_zero, add_zero,
            if_neg (fun e => by subst e; exact absurd hi (not_le.2 hj))] at h
          exact h
        · have h := K.d_w_of_lt x (m := m) hj (p y)
          rw [K.d_eq_zero x (fun i _ => hp i y i.2), map_zero, add_zero] at h
          rw [h, map_smul, smul_smul, mul_comm]
      | zero => exact ⟨0, fun i _ => map_zero _, by simp⟩
      | add r r' _ _ ihr ihr' =>
        obtain ⟨ξ, h₁, h₂⟩ := ihr y trivial
        obtain ⟨ξ', h₁', h₂'⟩ := ihr' y trivial
        exact ⟨ξ + ξ', fun i hi => by rw [map_add, h₁ i hi, h₁' i hi, add_zero],
          by rw [add_smul, map_add, smul_add, h₂, h₂', map_add]⟩
      | smul a r _ ihr =>
        obtain ⟨ξ, h₁, h₂⟩ := ihr y trivial
        exact ⟨a • ξ, fun i hi => by rw [map_smul, h₁ i hi, smul_zero],
          by rw [smul_assoc, map_smul, smul_comm, h₂, map_smul]⟩
    | add u u' _ _ ih ih' =>
      obtain ⟨ξ, h₁, h₂⟩ := ih
      obtain ⟨ξ', h₁', h₂'⟩ := ih'
      exact ⟨ξ + ξ', fun i hi => by rw [map_add, h₁ i hi, h₁' i hi, add_zero],
        by rw [map_add, smul_add, h₂, h₂', map_add]⟩
  obtain ⟨ξ, h₁, h₂⟩ := key v h
  rw [hpv v hv, smul_smul, ← pow_succ'] at h₂
  exact ⟨e + 1, ξ, h₁, h₂⟩

/-- For a weakly regular sequence a cycle of the Koszul differential is, up to a power of `D`, a
boundary plus a vector killed by all contractions. -/
theorem exists_pow_smul_eq (hreg : ∀ (i : Fin n) (v : E),
      x i • v ∈ Ideal.span (x '' {j : Fin n | j.val < i.val}) • (⊤ : Submodule S E) →
        v ∈ Ideal.span (x '' {j : Fin n | j.val < i.val}) • (⊤ : Submodule S E))
    (m : ℕ) (hm : m ≤ n) (η : E) (hη : ∀ i : Fin n, m ≤ i.val → K.c i η = 0)
    (hd : K.d x m η = 0) :
    ∃ (e : ℕ) (ξ v : E), (∀ i : Fin n, m ≤ i.val → K.c i ξ = 0) ∧ (∀ i, K.c i v = 0) ∧
      D ^ e • η = K.d x m ξ + v := by
  induction m generalizing η with
  | zero => exact ⟨0, 0, η, fun i _ => map_zero _, fun i => hη i (Nat.zero_le _), by simp⟩
  | succ m ih =>
    have hmn : m < n := hm
    set k : Fin n := ⟨m, hmn⟩
    have split : ∀ i : Fin n, m ≤ i.val → i = k ∨ m + 1 ≤ i.val := fun i hi => by
      rcases eq_or_lt_of_le hi with h | h
      · exact Or.inl (Fin.ext h.symm)
      · exact Or.inr h
    -- The two components of `η` along the last contraction.
    set b := K.c k η with hb
    set a := K.c k (K.w k η) with ha
    have hcb : ∀ i : Fin n, m ≤ i.val → K.c i b = 0 := fun i hi => by
      rcases split i hi with rfl | hi
      · exact K.c_self _ _
      · have h := K.c_c i k η
        rwa [hη i hi, map_zero, add_zero] at h
    have hca : ∀ i : Fin n, m ≤ i.val → K.c i a = 0 := fun i hi => by
      rcases split i hi with rfl | hi
      · exact K.c_self _ _
      · rw [ha, K.c_c_w (fun e => by subst e; simp [k] at hi), hη i hi, map_zero, map_zero]
    have hdsucc : ∀ v : E, K.c k v = 0 → K.d x (m + 1) v = K.d x m v := fun v hv => by
      rw [K.d_succ x hmn, hv, smul_zero, zero_add]
    have hdb : K.d x m b = 0 := by
      rw [← hdsucc b (hcb k le_rfl), hb, ← neg_eq_zero, ← K.c_d, hd, map_zero]
    have hda : K.d x m a + (x k * D) • b = 0 := by
      have h := K.d_w_of_lt x (m := m + 1) (j := k) (Nat.lt_succ_self m) η
      rw [hd, map_zero, add_zero] at h
      have h' := K.c_d x (m + 1) k (K.w k η)
      rw [h, map_smul, ← ha, ← hb, hdsucc a (hca k le_rfl)] at h'
      rw [h', add_neg_cancel]
    -- The component along the wedge is a boundary, up to a power of `D`.
    obtain ⟨e₁, ξ₁, v, hξ₁, hv, hbv⟩ := ih hmn.le b hcb hdb
    have hmem : D • v ∈ Ideal.span (x '' {j : Fin n | j.val < m}) • (⊤ : Submodule S E) := by
      refine hreg k _ ?_
      have : x k • D • v =
          K.d x m (-(D ^ e₁ • a) - (x k * D) • ξ₁) := by
        rw [map_sub, map_neg, map_smul, map_smul, eq_neg_of_add_eq_zero_left hda, smul_neg,
          neg_neg, smul_comm (D ^ e₁), hbv, smul_add, add_sub_cancel_left, smul_smul]
      rw [this]
      exact K.d_mem x m _
    obtain ⟨e₂, ζ, hζ, hvζ⟩ :=
      K.exists_vacuum_boundary x (fun i => by rw [map_smul, hv i, smul_zero]) hmem
    set e₃ := e₁ + (e₂ + 1) with he₃
    set ξ₂ := D ^ (e₂ + 1) • ξ₁ + ζ with hξ₂
    have hcξ₂ : ∀ i : Fin n, m ≤ i.val → K.c i ξ₂ = 0 := fun i hi => by
      rw [hξ₂, map_add, map_smul, hξ₁ i hi, hζ i hi, smul_zero, add_zero]
    have hb₂ : D ^ e₃ • b = K.d x m ξ₂ := by
      rw [he₃, pow_add, mul_comm, ← smul_smul, hbv, smul_add, hξ₂, map_add, map_smul, ← hvζ,
        smul_smul, ← pow_succ]
    -- The other component, corrected, is a cycle of the shorter differential.
    have hdc : K.d x m (D ^ e₃ • a + (x k * D) • ξ₂) = 0 := by
      rw [map_add, map_smul, map_smul, ← hb₂, smul_comm (x k * D), ← smul_add, hda, smul_zero]
    obtain ⟨q, ξ₃, u, hξ₃, hu, hq⟩ := ih hmn.le (D ^ e₃ • a + (x k * D) • ξ₂)
      (fun i hi => by rw [map_add, map_smul, map_smul, hca i hi, hcξ₂ i hi, smul_zero, smul_zero,
        add_zero]) hdc
    refine ⟨q + e₃ + 1, ξ₃ - D ^ q • K.w k ξ₂, u, fun i hi => ?_, hu, ?_⟩
    · have h := K.c_w i k ξ₂
      rw [hcξ₂ i (by omega), map_zero, add_zero,
        if_neg (fun e => by subst e; simp [k] at hi)] at h
      rw [map_sub, map_smul, hξ₃ i (by omega), h, smul_zero, sub_zero]
    · have hη₂ : D • η = a + K.w k b := by
        have h := K.c_w k k η
        rw [if_pos rfl] at h
        rw [ha, hb, h]
      have hwd : K.w k (K.d x m ξ₂) = -K.d x (m + 1) (K.w k ξ₂) + (x k * D) • ξ₂ := by
        have h := K.c_w k k ξ₂
        rw [hcξ₂ k le_rfl, map_zero, add_zero, if_pos rfl] at h
        rw [K.d_succ x hmn, h, K.d_w_of_le x (j := k) le_rfl, smul_smul]
        abel
      rw [smul_add, smul_comm (D ^ q) (x k * D)] at hq
      rw [pow_succ, ← smul_smul, hη₂, pow_add, ← smul_smul, smul_add, ← map_smul (K.w k), hb₂,
        hwd, smul_add, smul_add, smul_neg, map_sub, map_smul, hdsucc ξ₃ (hξ₃ k le_rfl)]
      rw [smul_comm (D ^ q) (x k * D) ξ₂]
      rw [eq_comm, ← sub_eq_zero]
      rw [eq_comm, ← sub_eq_zero] at hq
      rw [← hq]
      abel

/-- Contractions `c'ⱼ = ∑ᵢ Pᵢⱼ cᵢ` and wedges from the adjugate, for a change of variables. -/
noncomputable def changeVariables (K : KoszulOperators E n (1 : S)) (P : Matrix (Fin n) (Fin n) S) :
    KoszulOperators E n P.det where
  c j := ∑ i, P i j • K.c i
  w j := ∑ i, P.adjugate j i • K.w i
  c_c i j v := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [smul_smul, smul_smul, mul_comm (P b i), ← smul_add, K.c_c, smul_zero]
  c_self j v := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_ninvolution (fun a => (a.2, a.1)) (fun a => ?_) (fun a ha he => ha ?_)
      (fun a => Finset.mem_univ _) (fun a => rfl)
    · rw [mul_comm (P a.2 j), ← smul_add, K.c_c, smul_zero]
    · obtain ⟨a, b⟩ := a
      obtain rfl : b = a := congrArg Prod.fst he
      rw [K.c_self, smul_zero]
  c_w i j v := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have : ∀ a, ((∑ b, P.adjugate j a • P b i • K.c b (K.w a v)) +
        ∑ b, P.adjugate j a • P b i • K.w a (K.c b v)) = (P.adjugate j a * P a i) • v := by
      intro a
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
      · rw [← smul_add, ← smul_add, K.c_w, if_pos rfl, one_smul, smul_smul]
      · rw [← smul_add, ← smul_add, K.c_w, if_neg hb, smul_zero, smul_zero]
    simp only [smul_comm (P _ i)] at this ⊢
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_smul,
      show (∑ a, P.adjugate j a * P a i) = (P.adjugate * P) j i from rfl, Matrix.adjugate_mul,
      Matrix.smul_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h, Ne.symm]

/-- The differential of the new variables is that of the old ones. -/
theorem d_changeVariables (K : KoszulOperators E n (1 : S)) (P : Matrix (Fin n) (Fin n) S)
    (x : Fin n → S) (v : E) :
    (K.changeVariables P).d x n v = K.d (fun i => ∑ j, P i j * x j) n v := by
  simp only [d_apply, changeVariables, Fin.is_lt, Finset.filter_true, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- A vector killed by the new contractions is killed by `det P` times the old ones. -/
theorem det_smul_c_eq_zero (K : KoszulOperators E n (1 : S)) (P : Matrix (Fin n) (Fin n) S)
    {v : E} (hv : ∀ j, (K.changeVariables P).c j v = 0) (i : Fin n) :
    P.det • K.c i v = 0 := by
  have h : ∑ j, P.adjugate j i • (∑ a, P a j • K.c a v) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have := hv j
      simp only [changeVariables, LinearMap.sum_apply, LinearMap.smul_apply] at this
      rw [this, smul_zero]
  simp only [Finset.smul_sum, smul_smul, mul_comm (P.adjugate _ i)] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_adjugate] at h
  simpa [Matrix.one_apply, Finset.sum_eq_single i] using h

end KoszulOperators

end DerivedGeometry
