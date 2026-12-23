import Canon.Analysis.VonNeumannAlgebra.Subfactor.PimsnerPopa
import Canon.Lemmas.VonNeumann.FactorTypes
import Canon.Lemmas.VonNeumann.Separability
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module


open scoped ENNReal InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra.JonesTower.IndexTwoExample

local notation "L2Z" => lp (fun _ : Finset ℤ => ℂ) 2

section Abstract

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def symmAlg (R U : ℤ → H →L[ℂ] H) (k : ℕ) : VonNeumannAlgebra H :=
  { toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range R ∪ U '' {n | (k : ℤ) < n})
    centralizer_centralizer' := Set.centralizer_centralizer_centralizer _ }

noncomputable def symmProj (U : ℤ → H →L[ℂ] H) (n : ℤ) : H →L[ℂ] H :=
  (1 / 2 : ℂ) • (1 + U n)

def SymmHyps (Ω : H) (U R : ℤ → H →L[ℂ] H) : Prop :=
  ‖Ω‖ = 1 ∧
  (∀ n, U n * U n = 1) ∧ (∀ n, R n * R n = 1) ∧
  (∀ n, star (U n) = U n) ∧ (∀ n, star (R n) = R n) ∧
  (∀ n m, n ≠ m + 1 → m ≠ n + 1 → U n * U m = U m * U n) ∧
  (∀ n, U (n + 1) * U n = -(U n * U (n + 1))) ∧
  (∀ n m, U n * R m = R m * U n) ∧ (∀ n, U n Ω = R n Ω) ∧
  Orthonormal ℂ (fun n => U n Ω) ∧
  (∀ x : H →L[ℂ] H, (∀ n, R n * x = x * R n) → x Ω = 0 → x = 0) ∧
  (∀ x y : H →L[ℂ] H, (∀ n, R n * x = x * R n) → (∀ n, R n * y = y * R n) →
    ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ) ∧
  (∀ (k : ℤ) (x : H →L[ℂ] H), (∀ n, R n * x = x * R n) →
    (∀ n, n ≠ k → U n * x = x * U n) → x Ω ∈ Set.range (fun c : ℂ => c • Ω)) ∧
  (∀ n, ⟪Ω, U n Ω⟫_ℂ = 0)

theorem symmAlg_laws [TopologicalSpace.SeparableSpace H] (Ω : H) (U R : ℤ → H →L[ℂ] H)
    (h : SymmHyps Ω U R) :
    symmAlg R U 0 ≤ symmAlg R U 1 ∧
    (∀ k, (symmAlg R U k).IsTypeIIOne) ∧
    (∀ k, (symmAlg R U k).IsTraceVector Ω) ∧
    (∀ k : ℕ, IsStarProjection (symmProj U ((k : ℤ) + 1))) ∧
    (∀ k : ℕ, symmProj U ((k : ℤ) + 1) ≠ 0) ∧
    (∀ k : ℕ, ∀ x ∈ symmAlg R U k,
      x * symmProj U ((k : ℤ) + 1) = symmProj U ((k : ℤ) + 1) * x) ∧
    (∀ k : ℕ, ∀ x ∈ symmAlg R U (k + 1), ∃ y ∈ symmAlg R U k,
      y Ω = (Submodule.span ℂ ((fun z : H →L[ℂ] H => z Ω) '' (symmAlg R U k : Set _))
        ).topologicalClosure.starProjection (x Ω) ∧
      symmProj U ((k : ℤ) + 1) * x * symmProj U ((k : ℤ) + 1) =
        y * symmProj U ((k : ℤ) + 1)) ∧
    (∀ k : ℕ, (symmAlg R U (k + 2) : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
      (insert (symmProj U ((k : ℤ) + 1)) (symmAlg R U (k + 1) : Set (H →L[ℂ] H))))) ∧
    (∀ k : ℕ, ¬ symmAlg R U (k + 1) ≤ symmAlg R U k) := by
  unfold SymmHyps at h
  obtain ⟨hΩ1, hUU, hRR, hUs, hRs, hUc, hUa, hUR, hUΩ, hON, hsep, htr, hfac, -⟩ := h
  have hUrel : ∀ n m, U m * U n = U n * U m ∨ U m * U n = -(U n * U m) := by
    intro n m
    by_cases h1 : m = n + 1
    · subst h1; exact Or.inr (hUa n)
    · by_cases h2 : n = m + 1
      · subst h2
        refine Or.inr ?_
        rw [hUa m, neg_neg]
      · exact Or.inl (hUc m n h1 h2)
  have conj_comm : ∀ a V W : H →L[ℂ] H, (W * V = V * W ∨ W * V = -(V * W)) →
      W * a = a * W → W * (V * a * V) = V * a * V * W := by
    intro a V W hVW hWa
    rcases hVW with h | h
    · rw [← mul_assoc, ← mul_assoc, h, mul_assoc V W a, hWa, ← mul_assoc,
        mul_assoc (V * a) W V, h, ← mul_assoc]
    · rw [← mul_assoc, ← mul_assoc, h, neg_mul, neg_mul, mul_assoc V W a, hWa, ← mul_assoc,
        mul_assoc (V * a) W V, h, mul_neg, neg_neg, ← mul_assoc]
  have comm_lin : ∀ (W a b : H →L[ℂ] H) (c d : ℂ), W * a = a * W → W * b = b * W →
      W * (c • a + d • b) = (c • a + d • b) * W := by
    intro W a b c d ha hb
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ha, hb]
  have comm_mul : ∀ (W a b : H →L[ℂ] H), W * a = a * W → W * b = b * W →
      W * (a * b) = a * b * W := by
    intro W a b ha hb
    rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  have one_ne_neg : (1 : H →L[ℂ] H) ≠ -1 := by
    intro h1
    have h2 := congrArg (fun T : H →L[ℂ] H => ⟪Ω, T Ω⟫_ℂ) h1
    simp only [one_apply_eq_self, neg_apply, inner_neg_right, inner_self_eq_norm_sq_to_K,
      hΩ1] at h2
    norm_num at h2
  have anti_ne : ∀ n, U (n + 1) * U n ≠ U n * U (n + 1) := by
    intro n h
    have h3 : U n * U (n + 1) = -(U n * U (n + 1)) := h.symm.trans (hUa n)
    apply one_ne_neg
    calc (1 : H →L[ℂ] H) = U n * U (n + 1) * (U (n + 1) * U n) := by
          rw [mul_assoc, ← mul_assoc (U (n + 1)), hUU, one_mul, hUU]
      _ = -(U n * U (n + 1)) * (U (n + 1) * U n) := by rw [← h3]
      _ = -1 := by rw [neg_mul, mul_assoc, ← mul_assoc (U (n + 1)), hUU, one_mul, hUU]
  let A : ℕ → VonNeumannAlgebra H := fun k =>
    { toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range R ∪ U '' {n | (k : ℤ) < n})
      centralizer_centralizer' := Set.centralizer_centralizer_centralizer _ }
  have mem_A : ∀ k x, x ∈ A k ↔
      (∀ n, R n * x = x * R n) ∧ (∀ n : ℤ, (k : ℤ) < n → U n * x = x * U n) := by
    intro k x
    change x ∈ StarSubalgebra.centralizer ℂ _ ↔ _
    rw [StarSubalgebra.mem_centralizer_iff]
    constructor
    · intro h
      exact ⟨fun n => (h _ (Or.inl ⟨n, rfl⟩)).1, fun n hn => (h _ (Or.inr ⟨n, hn, rfl⟩)).1⟩
    · rintro ⟨h1, h2⟩ g (⟨n, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact ⟨h1 n, by rw [hRs]; exact h1 n⟩
      · exact ⟨h2 n hn, by rw [hUs]; exact h2 n hn⟩
  have U_mem : ∀ (k : ℕ) (n : ℤ), n < k → U n ∈ A k := fun k n hn =>
    (mem_A k _).2 ⟨fun m => (hUR n m).symm, fun m hm => hUc m n (by omega) (by omega)⟩
  have not_le : ∀ k : ℕ, ¬ A (k + 1) ≤ A k := by
    intro k h
    have hm := ((mem_A k _).1 (h (U_mem (k + 1) k (by omega)))).2 (k + 1) (by omega)
    exact anti_ne k hm
  have isFactor : ∀ k, (A k).IsFactor := fun k =>
    { inter_commutant := by
        refine Set.eq_of_subset_of_subset (fun x ⟨hx, hx'⟩ => ?_) ?_
        · have hxA := (mem_A k x).1 hx
          obtain ⟨c, hc⟩ := hfac k x hxA.1 (fun n hn => by
            rcases lt_or_gt_of_ne hn with h | h
            · exact mem_commutant_iff.1 hx' (U n) (U_mem k n h)
            · exact hxA.2 n h)
          refine ⟨c, (sub_eq_zero.1 (hsep (x - algebraMap ℂ _ c) (fun n => ?_) ?_)).symm⟩
          · rw [mul_sub, sub_mul, hxA.1 n, Algebra.commutes]
          · rw [sub_apply, ← hc, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
              sub_self]
        · rintro _ ⟨c, rfl⟩
          exact ⟨StarSubalgebra.algebraMap_mem (A k).toStarSubalgebra c,
            mem_commutant_iff.mpr fun y _ => (Algebra.commutes c y).symm⟩ }
  have notFin : ∀ k, ¬ FiniteDimensional ℂ (A k).toStarSubalgebra := by
    intro k hfin
    have hmem : ∀ j : ℕ, U ((k : ℤ) - 1 - j) ∈ A k := fun j => U_mem k _ (by omega)
    let Φ : (A k).toStarSubalgebra →ₗ[ℂ] H :=
      { toFun := fun T => (T : H →L[ℂ] H) Ω
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hli : LinearIndependent ℂ
        (fun j : ℕ => (⟨U ((k : ℤ) - 1 - j), hmem j⟩ : (A k).toStarSubalgebra)) := by
      refine LinearIndependent.of_comp Φ ?_
      have he : Φ ∘ (fun j : ℕ => (⟨U ((k : ℤ) - 1 - j), hmem j⟩ : (A k).toStarSubalgebra)) =
          (fun n => U n Ω) ∘ (fun j : ℕ => (k : ℤ) - 1 - j) := rfl
      rw [he]
      exact (hON.comp _ fun i j hij => by
        have h : (k : ℤ) - 1 - i = (k : ℤ) - 1 - j := hij
        omega).linearIndependent
    have := hli.finite_of_isNoetherian
    exact not_finite ℕ
  have typeIIOne : ∀ k, (A k).IsTypeIIOne := fun k => by
    obtain ⟨τ, hτ, -⟩ := exists_isTracialState_of_traceVector (M := A k) Ω hΩ1
      (fun x hx y hy => htr x y ((mem_A k x).1 hx).1 ((mem_A k y).1 hy).1)
      (fun x hx h0 => hsep x ((mem_A k x).1 hx).1 h0)
    exact isTypeIIOne_iff.2 ⟨inferInstance, isFactor k, notFin k, τ, hτ⟩
  have traceVector : ∀ k, (A k).IsTraceVector Ω := fun k =>
    { norm_eq_one := hΩ1
      inner_mul_comm := fun x hx y hy => htr x y ((mem_A k x).1 hx).1 ((mem_A k y).1 hy).1
      eq_zero_of_apply_eq_zero := fun x hx h0 => hsep x ((mem_A k x).1 hx).1 h0 }
  let E : ℤ → H →L[ℂ] H := fun n => (1 / 2 : ℂ) • (1 + U n)
  have E_comm : ∀ n (W : H →L[ℂ] H), W * U n = U n * W → W * E n = E n * W := by
    intro n W h
    simp only [E]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, h]
  have E_proj : ∀ n, IsStarProjection (E n) := by
    intro n
    refine ⟨?_, ?_⟩
    · show E n * E n = E n
      simp only [E]
      rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, hUU]
      module
    · show star (E n) = E n
      simp only [E]
      rw [star_smul, star_add, star_one, hUs]
      congr 1
      simp
  have E_ne : ∀ n, E (n - 1) ≠ 0 := by
    intro n h
    have h1 : 1 + U (n - 1) = 0 := by
      have h2 := congrArg (fun T : H →L[ℂ] H => (2 : ℂ) • T) h
      simp only [E, smul_smul, smul_zero] at h2
      rwa [show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at h2
    have hU : U (n - 1) = -1 := eq_neg_of_add_eq_zero_right h1
    apply anti_ne (n - 1)
    rw [hU, mul_neg, mul_one, neg_mul, one_mul]
  have conj_trace : ∀ n (t : H →L[ℂ] H), (∀ m, R m * t = t * R m) →
      ⟪Ω, (U n * t * U n) Ω⟫_ℂ = ⟪Ω, t Ω⟫_ℂ := by
    intro n t ht
    have h1 : ∀ (B : H →L[ℂ] H) (v w : H), star B = B → ⟪v, B w⟫_ℂ = ⟪B v, w⟫_ℂ := by
      intro B v w hB
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hB]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h1 _ _ _ (hUs n), hUΩ, ← mul_apply_eq_comp t,
      ← ht, mul_apply_eq_comp, h1 _ _ _ (hRs n), ← mul_apply_eq_comp (R n), hRR,
      one_apply_eq_self]
  have tower_mul : ∀ (k : ℕ), ∀ x ∈ A (k + 1), ∃ y ∈ A k,
      y Ω = (Submodule.span ℂ ((fun z : H →L[ℂ] H => z Ω) '' (A k : Set _))
        ).topologicalClosure.starProjection (x Ω) ∧
      E ((k : ℤ) + 1) * x * E ((k : ℤ) + 1) = y * E ((k : ℤ) + 1) := by
    intro k x hx
    have hxA := (mem_A (k + 1) x).1 hx
    set V := U ((k : ℤ) + 1) with hV
    have hVV : V * V = 1 := hUU _
    have hVx : V * x = V * x * V * V := by rw [mul_assoc _ V V, hVV, mul_one]
    have hxV : x * V = V * (V * x * V) := by
      rw [← mul_assoc, ← mul_assoc, hVV, one_mul]
    let y := (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • (V * x * V)
    have hyA : y ∈ A k := by
      rw [mem_A]
      refine ⟨fun n => comm_lin _ _ _ _ _ (hxA.1 n)
        (conj_comm _ _ _ (Or.inl (hUR _ _).symm) (hxA.1 n)), fun n hn => ?_⟩
      rcases eq_or_lt_of_le (show ((k : ℤ) + 1) ≤ n by omega) with h | h
      · subst h
        show V * y = y * V
        simp only [y]
        rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          ← hxV, ← hVx, add_comm]
      · exact comm_lin _ _ _ _ _ (hxA.2 n (by push_cast; omega))
          (conj_comm _ _ _ (hUrel _ _) (hxA.2 n (by push_cast; omega)))
    have hw : ∀ z ∈ A k, ⟪x Ω - y Ω, z Ω⟫_ℂ = 0 := by
      intro z hz
      have hzA := (mem_A k z).1 hz
      set w := (1 / 2 : ℂ) • x - (1 / 2 : ℂ) • (V * x * V) with hw_def
      have hxy : x Ω - y Ω = w Ω := by
        rw [← sub_apply]
        congr 1
        simp only [y, w]
        module
      have hVw : V * w * V = -w := by
        simp only [w]
        rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
        rw [show V * (V * x * V) * V = x by
          rw [← mul_assoc, ← mul_assoc, hVV, one_mul, mul_assoc, hVV, mul_one]]
        module
      have hVsw : V * star w * V = -star w := by
        have := congrArg star hVw
        rwa [star_mul, star_mul, hV, hUs, ← hV, star_neg, ← mul_assoc] at this
      have hVz : V * z = z * V := hzA.2 _ (by omega)
      have hVt : V * (star w * z) * V = -(star w * z) := by
        calc V * (star w * z) * V = (V * star w * V) * (V * z * V) := by
              rw [show (V * star w * V) * (V * z * V) = V * star w * (V * V) * z * V by
                simp only [mul_assoc], hVV, mul_one]
              simp only [mul_assoc]
          _ = -(star w * z) := by
              rw [hVsw, show V * z * V = z by rw [hVz, mul_assoc, hVV, mul_one], neg_mul]
      have htR : ∀ m, R m * (star w * z) = star w * z * R m := by
        intro m
        refine comm_mul _ _ _ ?_ (hzA.1 m)
        have hwR : R m * w = w * R m := by
          simp only [w]
          rw [sub_eq_add_neg, ← neg_smul]
          exact comm_lin _ _ _ _ _ (hxA.1 m)
            (conj_comm _ _ _ (Or.inl (hUR _ _).symm) (hxA.1 m))
        have := congrArg star hwR
        rw [star_mul, star_mul, hRs] at this
        exact this.symm
      have h0 := conj_trace ((k : ℤ) + 1) _ htR
      rw [← hV, hVt, neg_apply, inner_neg_right] at h0
      rw [hxy, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp]
      linear_combination -h0 / 2
    refine ⟨y, hyA, ?_, ?_⟩
    · symm
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, hyA, rfl⟩)
      · intro v hv
        have hle : Submodule.span ℂ ((fun z : H →L[ℂ] H => z Ω) '' (A k : Set (H →L[ℂ] H))) ≤
            (ℂ ∙ (x Ω - y Ω))ᗮ := by
          rw [Submodule.span_le]
          rintro _ ⟨z, hz, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact hw z hz
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
          (Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _) hv)
    · have hE : E ((k : ℤ) + 1) = (1 / 2 : ℂ) • (1 + V) := rfl
      have h1 : (1 + V) * x * (1 + V) = x + V * x + x * V + V * x * V := by
        simp only [add_mul, mul_add, one_mul, mul_one, add_assoc]
      have h2 : (x + V * x * V) * (1 + V) = x + V * x + x * V + V * x * V := by
        rw [mul_add, mul_one, add_mul, mul_assoc (V * x) V V, hVV, mul_one]
        abel
      rw [hE, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, h1]
      simp only [y]
      rw [← smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h2]
  have comm_add_two : ∀ k : ℕ, (A (k + 2) : Set (H →L[ℂ] H)) = Set.centralizer
      (Set.centralizer (insert (E ((k : ℤ) + 1)) (A (k + 1) : Set (H →L[ℂ] H)))) := by
    intro k
    ext x
    constructor
    · intro hx
      have hxA := (mem_A (k + 2) x).1 hx
      rw [Set.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_centralizer_iff] at hz
      set V := U ((k : ℤ) + 1) with hV
      set W := U ((k : ℤ) + 2) with hW
      have hVV : V * V = 1 := hUU _
      have hWW : W * W = 1 := hUU _
      have hWV : W * V = -(V * W) := by
        rw [hV, hW, show (k : ℤ) + 2 = (k : ℤ) + 1 + 1 by ring]; exact hUa _
      have hzV : V * z = z * V := by
        have h := hz _ (Set.mem_insert _ _)
        have hVE : V = (2 : ℂ) • E ((k : ℤ) + 1) - 1 := by
          show V = (2 : ℂ) • ((1 / 2 : ℂ) • (1 + V)) - 1
          module
        rw [hVE, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h, one_mul, mul_one]
      let x0 := (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • (W * x * W)
      let x1 := ((1 / 2 : ℂ) • x + (-(1 / 2) : ℂ) • (W * x * W)) * V
      have hdec : x = x0 + x1 * V := by
        simp only [x0, x1]
        rw [mul_assoc _ V V, hVV, mul_one]
        module
      have hWx : W * x = W * x * W * W := by rw [mul_assoc _ W W, hWW, mul_one]
      have hxW : x * W = W * (W * x * W) := by rw [← mul_assoc, ← mul_assoc, hWW, one_mul]
      have hx0 : x0 ∈ A (k + 1) := by
        rw [mem_A]
        refine ⟨fun n => comm_lin _ _ _ _ _ (hxA.1 n)
          (conj_comm _ _ _ (Or.inl (hUR _ _).symm) (hxA.1 n)), fun n hn => ?_⟩
        rcases eq_or_lt_of_le (show ((k : ℤ) + 2) ≤ n by push_cast at hn; omega) with h | h
        · subst h
          show W * x0 = x0 * W
          simp only [x0]
          rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
            ← hxW, ← hWx, add_comm]
        · exact comm_lin _ _ _ _ _ (hxA.2 n (by push_cast; omega))
            (conj_comm _ _ _ (hUrel _ _) (hxA.2 n (by push_cast; omega)))
      have hx1 : x1 ∈ A (k + 1) := by
        rw [mem_A]
        refine ⟨fun n => comm_mul _ _ _ (comm_lin _ _ _ _ _ (hxA.1 n)
          (conj_comm _ _ _ (Or.inl (hUR _ _).symm) (hxA.1 n))) (hUR _ _).symm, fun n hn => ?_⟩
        rcases eq_or_lt_of_le (show ((k : ℤ) + 2) ≤ n by push_cast at hn; omega) with h | h
        · subst h
          show W * x1 = x1 * W
          set a := (1 / 2 : ℂ) • x + (-(1 / 2) : ℂ) • (W * x * W) with ha_def
          have ha : W * a = -(a * W) := by
            rw [ha_def, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
              smul_mul_assoc, ← hxW, ← hWx]
            module
          show W * (a * V) = a * V * W
          rw [← mul_assoc, ha, neg_mul, mul_assoc a W V, hWV, mul_neg, neg_neg]
          exact (mul_assoc a V W).symm
        · exact comm_mul _ _ _ (comm_lin _ _ _ _ _ (hxA.2 n (by push_cast; omega))
            (conj_comm _ _ _ (hUrel _ _) (hxA.2 n (by push_cast; omega))))
            (hUc _ _ (by omega) (by omega))
      have hz0 := hz x0 (Set.mem_insert_of_mem _ hx0)
      have hz1 := hz x1 (Set.mem_insert_of_mem _ hx1)
      rw [hdec, mul_add, add_mul, ← hz0, ← mul_assoc, ← hz1, mul_assoc x1 z V, ← hzV,
        ← mul_assoc]
    · intro hx
      rw [Set.mem_centralizer_iff] at hx
      rw [SetLike.mem_coe, mem_A]
      refine ⟨fun n => hx _ ?_, fun n hn => hx _ ?_⟩
      · rw [Set.mem_centralizer_iff]
        rintro m (rfl | hm)
        · exact (E_comm _ _ (hUR _ _).symm).symm
        · exact (((mem_A _ m).1 hm).1 n).symm
      · rw [Set.mem_centralizer_iff]
        rintro m (rfl | hm)
        · exact (E_comm _ _
            (hUc _ _ (by push_cast at hn; omega) (by push_cast at hn; omega))).symm
        · exact (((mem_A _ m).1 hm).2 n (by push_cast at hn ⊢; omega)).symm
  refine ⟨fun x hx => (mem_A 1 x).2 ⟨((mem_A 0 x).1 hx).1,
      fun n hn => ((mem_A 0 x).1 hx).2 n (by push_cast at hn ⊢; omega)⟩,
    typeIIOne, traceVector, fun k => E_proj _, fun k => ?_,
    fun k x hx => E_comm _ x (((mem_A k x).1 hx).2 ((k : ℤ) + 1) (by omega)).symm,
    tower_mul, comm_add_two, not_le⟩
  have := E_ne ((k : ℤ) + 2)
  rwa [show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring] at this

end Abstract


def flipAt (n : ℤ) : Equiv.Perm (Finset ℤ) :=
  { toFun := fun g => symmDiff g {n}
    invFun := fun g => symmDiff g {n}
    left_inv := fun _ => symmDiff_symmDiff_cancel_right _ _
    right_inv := fun _ => symmDiff_symmDiff_cancel_right _ _ }

theorem memℓp_signedShift (σ : Equiv.Perm (Finset ℤ)) (b : ℤ) (f : L2Z) :
    Memℓp (fun g => (if b ∈ g then (-1 : ℂ) else 1) * f (σ g)) 2 := by
  have hn : ∀ g, ‖(if b ∈ g then (-1 : ℂ) else 1) * f (σ g)‖ = ‖f (σ g)‖ := fun g => by
    split_ifs <;> simp
  refine (memℓp_gen_iff (by norm_num)).2 ?_
  simp only [hn]
  exact (σ.summable_iff (f := fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)).2
    ((memℓp_gen_iff (by norm_num)).1 f.2)

noncomputable def signedShift (σ : Equiv.Perm (Finset ℤ)) (b : ℤ) : L2Z →L[ℂ] L2Z :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun g => (if b ∈ g then (-1 : ℂ) else 1) * f (σ g),
        memℓp_signedShift σ b f⟩
      map_add' := fun f f' => lp.ext (funext fun g => mul_add _ _ _)
      map_smul' := fun c f => lp.ext (funext fun g => mul_left_comm _ _ _) }
    1 fun f => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
      rw [lp.norm_rpow_eq_tsum (by norm_num)]
      refine le_of_eq ((tsum_congr fun g => ?_).trans
        (σ.tsum_eq (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)))
      show ‖(if b ∈ g then (-1 : ℂ) else 1) * f (σ g)‖ ^ _ = ‖f (σ g)‖ ^ _
      split_ifs <;> simp

noncomputable def symmU (n : ℤ) : L2Z →L[ℂ] L2Z :=
  signedShift (flipAt n) (n - 1)

noncomputable def symmR (n : ℤ) : L2Z →L[ℂ] L2Z :=
  signedShift (flipAt n) (n + 1)

noncomputable def vacuum : L2Z :=
  lp.single 2 ∅ 1

theorem symmHyps_vacuum : SymmHyps vacuum symmU symmR := by
  have hinv : ∀ (n : ℤ) (g : Finset ℤ), symmDiff (symmDiff g {n}) {n} = g :=
    fun _ _ => symmDiff_symmDiff_cancel_right _ _
  let τ : ℤ → Equiv.Perm (Finset ℤ) := flipAt
  have τ_apply : ∀ n g, τ n g = symmDiff g {n} := fun _ _ => rfl
  have mem_τ : ∀ n g a, a ∈ τ n g ↔ (a ∈ g ↔ a ≠ n) := by
    intro n g a
    rw [τ_apply, Finset.mem_symmDiff, Finset.mem_singleton]
    tauto
  have τ_τ : ∀ n g, τ n (τ n g) = g := hinv
  have hcomm : ∀ (n m : ℤ) (g : Finset ℤ),
      symmDiff (symmDiff g {m}) {n} = symmDiff (symmDiff g {n}) {m} :=
    fun _ _ _ => symmDiff_right_comm _ _ _
  have τ_comm : ∀ n m g, τ n (τ m g) = τ m (τ n g) := hcomm
  have sgn_flip : ∀ a n g, (if a ∈ τ n g then (-1 : ℂ) else 1) =
      if a = n then -(if a ∈ g then (-1 : ℂ) else 1) else (if a ∈ g then (-1 : ℂ) else 1) := by
    intro a n g
    by_cases h : a = n
    · subst h
      by_cases hg : a ∈ g <;> simp [mem_τ, hg]
    · simp [mem_τ, h]
  let op : Equiv.Perm (Finset ℤ) → ℤ → (L2Z →L[ℂ] L2Z) := signedShift
  have op_apply : ∀ σ b (f : L2Z) g, op σ b f g = (if b ∈ g then (-1 : ℂ) else 1) * f (σ g) :=
    fun _ _ _ _ => rfl
  have star_op : ∀ (σ : Equiv.Perm (Finset ℤ)) (b : ℤ), (∀ g, σ (σ g) = g) →
      (∀ g, b ∈ σ g ↔ b ∈ g) → star (op σ b) = op σ b := by
    intro σ b hσ hp
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro f h
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine Eq.trans ?_ (σ.tsum_eq (fun g => ⟪f g, op σ b h g⟫_ℂ))
    refine tsum_congr fun g => ?_
    rw [op_apply, op_apply, hσ]
    simp only [hp]
    split_ifs <;> simp
  let U : ℤ → (L2Z →L[ℂ] L2Z) := fun n => op (τ n) (n - 1)
  let R : ℤ → (L2Z →L[ℂ] L2Z) := fun n => op (τ n) (n + 1)
  have U_apply : ∀ n (f : L2Z) g,
      U n f g = (if n - 1 ∈ g then (-1 : ℂ) else 1) * f (τ n g) :=
    fun _ _ _ => rfl
  have R_apply : ∀ n (f : L2Z) g,
      R n f g = (if n + 1 ∈ g then (-1 : ℂ) else 1) * f (τ n g) :=
    fun _ _ _ => rfl
  have hUU : ∀ n, U n * U n = 1 := by
    intro n
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun g => ?_)
    rw [mul_apply_eq_comp, U_apply, U_apply, sgn_flip, if_neg (show ¬ (n - 1 = n) by omega),
      τ_τ, one_apply_eq_self]
    split_ifs <;> ring
  have hRR : ∀ n, R n * R n = 1 := by
    intro n
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun g => ?_)
    rw [mul_apply_eq_comp, R_apply, R_apply, sgn_flip, if_neg (show ¬ (n + 1 = n) by omega),
      τ_τ, one_apply_eq_self]
    split_ifs <;> ring
  have hUs : ∀ n, star (U n) = U n := fun n => star_op _ _ (τ_τ n) fun g => by
    rw [mem_τ]; have : n - 1 ≠ n := by omega
    tauto
  have hRs : ∀ n, star (R n) = R n := fun n => star_op _ _ (τ_τ n) fun g => by
    rw [mem_τ]; have : n + 1 ≠ n := by omega
    tauto
  have hUc : ∀ n m, n ≠ m + 1 → m ≠ n + 1 → U n * U m = U m * U n := by
    intro n m h1 h2
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun g => ?_)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, U_apply, U_apply, U_apply, U_apply, sgn_flip,
      sgn_flip, if_neg (show ¬ (m - 1 = n) by omega), if_neg (show ¬ (n - 1 = m) by omega),
      τ_comm]
    ring
  have hUa : ∀ n, U (n + 1) * U n = -(U n * U (n + 1)) := by
    intro n
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun g => ?_)
    rw [neg_apply, lp.coeFn_neg, Pi.neg_apply, mul_apply_eq_comp, mul_apply_eq_comp, U_apply,
      U_apply, U_apply, U_apply, sgn_flip, sgn_flip, if_neg (show ¬ (n - 1 = n + 1) by omega),
      if_pos (show n + 1 - 1 = n by omega), τ_comm]
    ring
  have hUR : ∀ n m, U n * R m = R m * U n := by
    intro n m
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun g => ?_)
    simp only [mul_apply_eq_comp, U_apply, R_apply]
    rw [sgn_flip, sgn_flip, τ_comm]
    by_cases h : m + 1 = n
    · rw [if_pos h, if_pos (show n - 1 = m by omega)]
      ring
    · rw [if_neg h, if_neg (show ¬ (n - 1 = m) by omega)]
      ring
  let δ : Finset ℤ → L2Z := fun a => lp.single 2 a 1
  have δ_apply : ∀ a g, δ a g = if g = a then 1 else 0 := by
    intro a g
    simp [δ, lp.single_apply, Pi.single_apply]
  have inner_δ : ∀ a (f : L2Z), ⟪δ a, f⟫_ℂ = f a := by
    intro a f
    refine (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : Finset ℤ => ℂ) a (1 : ℂ) f).trans ?_
    simp
  have Uδ : ∀ n h, U n (δ h) = (if n - 1 ∈ τ n h then (-1 : ℂ) else 1) • δ (τ n h) := by
    intro n h
    refine lp.ext (funext fun g => ?_)
    rw [U_apply, lp.coeFn_smul, Pi.smul_apply, δ_apply, δ_apply, smul_eq_mul]
    by_cases hg : g = τ n h
    · subst hg
      rw [τ_τ, if_pos rfl, if_pos rfl]
    · rw [if_neg hg, if_neg (show ¬ (τ n g = h) from fun h' => hg (by rw [← h', τ_τ])),
        mul_zero, mul_zero]
  have Rδ : ∀ n h, R n (δ h) = (if n + 1 ∈ τ n h then (-1 : ℂ) else 1) • δ (τ n h) := by
    intro n h
    refine lp.ext (funext fun g => ?_)
    rw [R_apply, lp.coeFn_smul, Pi.smul_apply, δ_apply, δ_apply, smul_eq_mul]
    by_cases hg : g = τ n h
    · subst hg
      rw [τ_τ, if_pos rfl, if_pos rfl]
    · rw [if_neg hg, if_neg (show ¬ (τ n g = h) from fun h' => hg (by rw [← h', τ_τ])),
        mul_zero, mul_zero]
  have τ_empty : ∀ n, τ n ∅ = {n} := fun n => Finset.ext fun a => by
    rw [mem_τ, Finset.mem_singleton]
    simp
  have UΩ : ∀ n, U n (δ ∅) = δ {n} := by
    intro n
    rw [Uδ, τ_empty, if_neg (by rw [Finset.mem_singleton]; omega), one_smul]
  have RΩ : ∀ n, R n (δ ∅) = δ {n} := by
    intro n
    rw [Rδ, τ_empty, if_neg (by rw [Finset.mem_singleton]; omega), one_smul]
  have hUΩ : ∀ n, U n (δ ∅) = R n (δ ∅) := fun n => (UΩ n).trans (RΩ n).symm
  have hON : Orthonormal ℂ (fun n => U n (δ ∅)) := by
    rw [show (fun n => U n (δ ∅)) = fun n => δ {n} from funext UΩ]
    refine orthonormal_iff_ite.2 fun a b => ?_
    rw [inner_δ, δ_apply]
    simp only [Finset.singleton_inj]
  have hnorm : ‖δ ∅‖ = 1 := by simp [δ, lp.norm_single]
  have hΩU : ∀ n, ⟪δ ∅, U n (δ ∅)⟫_ℂ = 0 := by
    intro n
    rw [UΩ, inner_δ, δ_apply, if_neg (Finset.singleton_ne_empty n).symm]
  have trans : ∀ s : Finset ℤ, ∃ W : L2Z →L[ℂ] L2Z,
      (∀ x : L2Z →L[ℂ] L2Z, (∀ n, R n * x = x * R n) → W * x = x * W) ∧
      (∀ h, ∃ c : ℂ, c ≠ 0 ∧ W (δ h) = c • δ (symmDiff h s)) ∧
      (∀ h, ∃ c : ℂ, c ≠ 0 ∧ star W (δ h) = c • δ (symmDiff h s)) := by
    intro s
    refine Finset.induction_on s ?_ (fun a s ha ih => ?_)
    · refine ⟨1, fun x _ => by rw [one_mul, mul_one], fun h => ⟨1, one_ne_zero, ?_⟩,
        fun h => ⟨1, one_ne_zero, ?_⟩⟩
      · rw [one_apply_eq_self, one_smul, ← Finset.bot_eq_empty, symmDiff_bot]
      · rw [star_one, one_apply_eq_self, one_smul, ← Finset.bot_eq_empty, symmDiff_bot]
    · obtain ⟨W, hW1, hW2, hW3⟩ := ih
      have hins : insert a s = τ a s := Finset.ext fun b => by
        rw [Finset.mem_insert, mem_τ]
        by_cases hb : b = a
        · subst hb; simp [ha]
        · simp [hb]
      have hR : ∀ h, ∃ c : ℂ, c ≠ 0 ∧ R a (δ h) = c • δ (τ a h) :=
        fun h => ⟨_, by split_ifs <;> norm_num, Rδ a h⟩
      refine ⟨R a * W, fun x hx => by rw [mul_assoc, hW1 x hx, ← mul_assoc, hx a, mul_assoc],
        fun h => ?_, fun h => ?_⟩
      · obtain ⟨c, hc, hWh⟩ := hW2 h
        obtain ⟨c', hc', hRh⟩ := hR (symmDiff h s)
        refine ⟨c' * c, mul_ne_zero hc' hc, ?_⟩
        have hX : τ a (symmDiff h s) = symmDiff h (insert a s) := by
          rw [hins, τ_apply, τ_apply, symmDiff_assoc]
        rw [mul_apply_eq_comp, hWh, map_smul, hRh, smul_smul, hX, mul_comm]
      · rw [star_mul, hRs a]
        obtain ⟨c', hc', hRh⟩ := hR h
        obtain ⟨c, hc, hWh⟩ := hW3 (τ a h)
        refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
        have hY : symmDiff (τ a h) s = symmDiff h (insert a s) := by
          rw [hins, τ_apply, τ_apply, symmDiff_assoc, symmDiff_comm {a} s]
        rw [mul_apply_eq_comp, hRh, map_smul, hWh, smul_smul, hY, mul_comm]
  have empty_symmDiff : ∀ g : Finset ℤ, symmDiff ∅ g = g := fun g => by
    rw [← Finset.bot_eq_empty, bot_symmDiff]
  have eq_of_apply_delta : ∀ x y : L2Z →L[ℂ] L2Z, (∀ a, x (δ a) = y (δ a)) → x = y := by
    intro x y h
    refine ContinuousLinearMap.ext fun f => ?_
    have hf := lp.hasSum_single (E := fun _ : Finset ℤ => ℂ) (p := 2) (by norm_num) f
    refine (x.hasSum hf).unique ?_
    convert y.hasSum hf using 1
    funext a
    have hs : lp.single 2 a (f a) = f a • δ a := by
      simp only [δ]
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    simp only [hs, map_smul, h a]
  have hsep : ∀ x : L2Z →L[ℂ] L2Z, (∀ n, R n * x = x * R n) → x (δ ∅) = 0 → x = 0 := by
    intro x hx h0
    refine eq_of_apply_delta x 0 fun g => ?_
    obtain ⟨W, hW1, hW2, -⟩ := trans g
    obtain ⟨c, hc, hWc⟩ := hW2 ∅
    rw [empty_symmDiff] at hWc
    have hδ : δ g = c⁻¹ • W (δ ∅) := by rw [hWc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [zero_apply]
    calc x (δ g) = c⁻¹ • (x * W) (δ ∅) := by rw [hδ, map_smul]; rfl
      _ = c⁻¹ • (W * x) (δ ∅) := by rw [hW1 x hx]
      _ = 0 := by
        show c⁻¹ • W (x (δ ∅)) = 0
        rw [h0, map_zero, smul_zero]
  have hκ : ∀ g, ∃ κ : ℂ, ∀ x : L2Z →L[ℂ] L2Z, (∀ n, R n * x = x * R n) →
      ⟪δ ∅, x (δ g)⟫_ℂ = κ * x (δ ∅) g := by
    intro g
    obtain ⟨W, hW1, hW2, hW3⟩ := trans g
    obtain ⟨c, hc, hWc⟩ := hW2 ∅
    obtain ⟨c', -, hWc'⟩ := hW3 ∅
    rw [empty_symmDiff] at hWc hWc'
    refine ⟨c⁻¹ * (starRingEnd ℂ) c', fun x hx => ?_⟩
    have hδ : δ g = c⁻¹ • W (δ ∅) := by rw [hWc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hxW : x (W (δ ∅)) = W (x (δ ∅)) := by
      show (x * W) (δ ∅) = (W * x) (δ ∅)
      rw [hW1 x hx]
    rw [hδ, map_smul, inner_smul_right, hxW, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hWc', inner_smul_left, inner_δ]
    ring
  choose κ hκ using hκ
  have hsum : ∀ x y : L2Z →L[ℂ] L2Z, (∀ n, R n * x = x * R n) →
      HasSum (fun g => y (δ ∅) g * (κ g * x (δ ∅) g)) ⟪δ ∅, (x * y) (δ ∅)⟫_ℂ := by
    intro x y hx
    have hf := lp.hasSum_single (E := fun _ : Finset ℤ => ℂ) (p := 2) (by norm_num) (y (δ ∅))
    have h2 := ((innerSL ℂ (δ ∅)).comp x).hasSum hf
    have e : (fun g => y (δ ∅) g * (κ g * x (δ ∅) g)) =
        fun g => ((innerSL ℂ (δ ∅)).comp x) (lp.single 2 g (y (δ ∅) g)) := by
      funext g
      have hs : lp.single 2 g (y (δ ∅) g) = y (δ ∅) g • δ g := by
        simp only [δ]
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hs, map_smul, inner_smul_right,
        hκ g x hx]
    rw [e]
    exact h2
  have htr : ∀ x y : L2Z →L[ℂ] L2Z, (∀ n, R n * x = x * R n) → (∀ n, R n * y = y * R n) →
      ⟪δ ∅, (x * y) (δ ∅)⟫_ℂ = ⟪δ ∅, (y * x) (δ ∅)⟫_ℂ := by
    intro x y hx hy
    refine (hsum x y hx).unique ?_
    convert hsum y x hy using 1
    funext g
    ring
  have hD : ∀ n (f : L2Z) g, (U n * R n) f g =
      (if n - 1 ∈ g then (-1 : ℂ) else 1) * ((if n + 1 ∈ g then (-1 : ℂ) else 1) * f g) := by
    intro n f g
    rw [mul_apply_eq_comp, U_apply, R_apply, sgn_flip, if_neg (show ¬ (n + 1 = n) by omega),
      τ_τ]
  have hfac : ∀ (k : ℤ) (x : L2Z →L[ℂ] L2Z), (∀ n, R n * x = x * R n) →
      (∀ n, n ≠ k → U n * x = x * U n) → x (δ ∅) ∈ Set.range (fun c : ℂ => c • δ ∅) := by
    intro k x hxR hxU
    have hinv : ∀ n, n ≠ k → ∀ g, (n - 1 ∈ g ↔ n + 1 ∉ g) → x (δ ∅) g = 0 := by
      intro n hn g hg
      have h1 : x (δ ∅) = (U n * R n) (x (δ ∅)) := by
        calc x (δ ∅) = (U n * U n * x) (δ ∅) := by rw [hUU, one_mul]
          _ = U n (x (U n (δ ∅))) := by rw [mul_assoc, hxU n hn]; rfl
          _ = U n ((x * R n) (δ ∅)) := by rw [hUΩ]; rfl
          _ = (U n * R n) (x (δ ∅)) := by rw [← hxR n]; rfl
      have h2 := congrArg (fun v : L2Z => v g) h1
      simp only at h2
      rw [hD] at h2
      by_cases h3 : n - 1 ∈ g
      · rw [if_pos h3, if_neg (hg.1 h3)] at h2
        linear_combination h2 / 2
      · rw [if_neg h3, if_pos (not_not.1 (mt hg.2 h3))] at h2
        linear_combination h2 / 2
    refine ⟨x (δ ∅) ∅, lp.ext (funext fun g => ?_)⟩
    rw [lp.coeFn_smul, Pi.smul_apply, δ_apply, smul_eq_mul]
    by_cases hg : g = ∅
    · subst hg
      rw [if_pos rfl, mul_one]
    · rw [if_neg hg, mul_zero]
      symm
      have hne : g.Nonempty := Finset.nonempty_iff_ne_empty.2 hg
      have hmm : g.min' hne ≤ g.max' hne := Finset.min'_le g _ (Finset.max'_mem g hne)
      by_cases hk : g.min' hne - 1 = k
      · refine hinv (g.max' hne + 1) (by omega) g ?_
        rw [show g.max' hne + 1 - 1 = g.max' hne by ring]
        exact iff_of_true (Finset.max'_mem _ _) (fun h => by
          have := Finset.le_max' g _ h
          omega)
      · refine hinv (g.min' hne - 1) hk g ?_
        rw [show g.min' hne - 1 + 1 = g.min' hne by ring]
        exact iff_of_false (fun h => by
          have := Finset.min'_le g _ h
          omega) (fun h => h (Finset.min'_mem _ _))
  unfold SymmHyps
  exact ⟨hnorm, hUU, hRR, hUs, hRs, hUc, hUa, hUR, hUΩ, hON, hsep, htr, hfac, hΩU⟩


noncomputable def indexTwoTower :
    JonesTower (symmAlg symmR symmU 0) (symmAlg symmR symmU 1) :=
  have h := symmAlg_laws vacuum symmU symmR symmHyps_vacuum
  { alg := symmAlg symmR symmU
    jonesProj := fun k => symmProj symmU ((k : ℤ) + 1)
    traceVec := vacuum
    alg_zero := rfl
    alg_one := rfl
    le := h.1
    isTypeIIOne_alg := h.2.1
    isTraceVector := h.2.2.1
    isStarProjection_jonesProj := h.2.2.2.1
    jonesProj_ne_zero := h.2.2.2.2.1
    jonesProj_comm := h.2.2.2.2.2.1
    jonesProj_mul_jonesProj := h.2.2.2.2.2.2.1
    coe_alg_add_two := h.2.2.2.2.2.2.2.1 }

theorem alg_indexTwoTower (k : ℕ) : indexTwoTower.alg k = symmAlg symmR symmU k :=
  rfl

theorem alg_succ_not_le (k : ℕ) : ¬ indexTwoTower.alg (k + 1) ≤ indexTwoTower.alg k :=
  (symmAlg_laws vacuum symmU symmR symmHyps_vacuum).2.2.2.2.2.2.2.2 k

theorem alg_zero_ne_alg_one : symmAlg symmR symmU 0 ≠ symmAlg symmR symmU 1 := fun h =>
  (symmAlg_laws vacuum symmU symmR symmHyps_vacuum).2.2.2.2.2.2.2.2 0 (le_of_eq h.symm)

end VonNeumannAlgebra.JonesTower.IndexTwoExample
