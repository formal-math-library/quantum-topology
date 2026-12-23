import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Vacuum representations of the Virasoro algebra

Operators `L n` with the Virasoro relations and a vacuum, killed by `L n` for `n ≥ -1`, that
generates the space. The space is spanned by the descendants of the vacuum, and graded by their
weights.
-/

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Vacuum representations of the Virasoro algebra.** The operators `L n` satisfy the Virasoro
relations with central charge `c`, and the vacuum `Ω`, which is killed by `L n` for `n ≥ -1`,
generates the space. -/
structure IsVacuum (L : ℤ → Module.End ℂ V) (c : ℂ) (Ω : V) : Prop where
  commutator : ∀ m n v, L m (L n v) = L n (L m v) + ((m - n : ℤ) : ℂ) • L (m + n) v +
    (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) * (c / 12) else 0) • v
  apply_vacuum : ∀ n, -1 ≤ n → L n Ω = 0
  ne_zero : Ω ≠ 0
  eq_top : ∀ W : Submodule ℂ V, Ω ∈ W → (∀ n, ∀ v ∈ W, L n v ∈ W) → W = ⊤

/-- The descendant `L (-n₁-1) ⋯ L (-nₖ-1) Ω`. -/
def descendant (L : ℤ → Module.End ℂ V) (Ω : V) (l : List ℕ) : V :=
  l.foldr (fun (n : ℕ) v => L (-n - 1) v) Ω

theorem descendant_nil (L : ℤ → Module.End ℂ V) (Ω : V) : descendant L Ω [] = Ω := rfl

theorem descendant_cons (L : ℤ → Module.End ℂ V) (Ω : V) (n : ℕ) (l : List ℕ) :
    descendant L Ω (n :: l) = L (-n - 1) (descendant L Ω l) := rfl

/-- The weight of a descendant. -/
def weight (l : List ℕ) : ℕ := l.sum + l.length

theorem weight_nil : weight [] = 0 := rfl

theorem weight_cons (n : ℕ) (l : List ℕ) : weight (n :: l) = weight l + n + 1 := by
  rw [weight, weight, List.sum_cons, List.length_cons]
  ring

theorem finite_weight_eq (k : ℕ) : {l | weight l = k}.Finite := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine ((Set.finite_singleton []).union ((Set.finite_lt_nat k).biUnion fun n hn =>
      (ih (k - n - 1) (by simp at hn; omega)).image (List.cons n))).subset fun l hl => ?_
    cases l with
    | nil => exact Or.inl rfl
    | cons n l =>
      rw [Set.mem_ofPred_eq, weight_cons] at hl
      exact Or.inr (Set.mem_biUnion (x := n) (by simp; omega) ⟨l, by simp; omega, rfl⟩)

namespace IsVacuum

variable {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V} (H : IsVacuum L c Ω)

section Span

variable {K : Type*} [Field K] [Algebra K ℂ] [Module K V] [IsScalarTower K ℂ V]

theorem apply_mem_span_of_forall {n : ℤ} {S : Submodule K V}
    (h : ∀ l, L n (descendant L Ω l) ∈ S) {v : V}
    (hv : v ∈ Submodule.span K (Set.range (descendant L Ω))) : L n v ∈ S := by
  have h' : Submodule.span K (Set.range (descendant L Ω)) ≤
      S.comap ((L n).restrictScalars K) :=
    Submodule.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      exact h l)
  exact h' hv

include H

/-- The modes keep the span of the descendants, also over the real numbers if the central charge is
real. -/
theorem apply_mem_span (hc : c ∈ Set.range (algebraMap K ℂ)) (n : ℤ) {v : V}
    (hv : v ∈ Submodule.span K (Set.range (descendant L Ω))) :
    L n v ∈ Submodule.span K (Set.range (descendant L Ω)) := by
  have hsmul {z : ℂ} (hz : z ∈ Set.range (algebraMap K ℂ)) {x : V}
      (hx : x ∈ Submodule.span K (Set.range (descendant L Ω))) :
      z • x ∈ Submodule.span K (Set.range (descendant L Ω)) := by
    obtain ⟨z, rfl⟩ := hz
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ z hx
  have hneg (k : ℕ) (l : List ℕ) : L (-k - 1) (descendant L Ω l) ∈
      Submodule.span K (Set.range (descendant L Ω)) := Submodule.subset_span ⟨k :: l, rfl⟩
  refine apply_mem_span_of_forall (fun l => ?_) hv
  induction l generalizing n with
  | nil =>
    rcases le_or_gt 0 n with hn | hn
    · rw [descendant_nil, H.apply_vacuum n (by omega)]
      exact Submodule.zero_mem _
    · have h := hneg (-n - 1).toNat []
      rwa [show -((-n - 1).toNat : ℤ) - 1 = n by omega] at h
  | cons k l ih =>
    rcases le_or_gt 0 n with hn | hn
    · rw [descendant_cons, H.commutator]
      refine Submodule.add_mem _ (Submodule.add_mem _
        (apply_mem_span_of_forall (hneg k) (ih n)) (hsmul ⟨_, map_intCast _ _⟩ (ih _)))
        (hsmul ?_ (Submodule.subset_span ⟨l, rfl⟩))
      obtain ⟨c, rfl⟩ := hc
      split_ifs
      · exact ⟨((n ^ 3 - n : ℤ) : K) * (c / 12), by
          rw [map_mul, map_div₀, map_intCast, map_ofNat]⟩
      · exact ⟨0, map_zero _⟩
    · have h := hneg (-n - 1).toNat (k :: l)
      rwa [show -((-n - 1).toNat : ℤ) - 1 = n by omega] at h

end Span

include H

/-- The descendants of the vacuum span the space. -/
theorem span_descendant : Submodule.span ℂ (Set.range (descendant L Ω)) = ⊤ :=
  H.eq_top _ (Submodule.subset_span ⟨[], rfl⟩) fun n _ hv => H.apply_mem_span ⟨c, rfl⟩ n hv

/-- The weight of a descendant is its energy. -/
theorem apply_zero_descendant (l : List ℕ) :
    L 0 (descendant L Ω l) = (weight l : ℂ) • descendant L Ω l := by
  induction l with
  | nil => rw [descendant_nil, H.apply_vacuum 0 (by norm_num), weight_nil,
      Nat.cast_zero, zero_smul]
  | cons k l ih =>
    rw [descendant_cons, H.commutator, ih, map_smul, zero_add, weight_cons,
      if_neg (by omega), zero_smul, add_zero, ← add_smul]
    push_cast
    ring_nf

theorem iSup_eigenspace : ⨆ k : ℕ, Module.End.eigenspace (L 0) (k : ℂ) = ⊤ := by
  rw [eq_top_iff, ← H.span_descendant, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  exact Submodule.mem_iSup_of_mem (weight l)
    (Module.End.mem_eigenspace_iff.2 (H.apply_zero_descendant l))

/-- The vectors of given energy are the combinations of the descendants of this weight. -/
theorem eigenspace_eq (μ : ℂ) : Module.End.eigenspace (L 0) μ =
    Submodule.span ℂ (descendant L Ω '' {l | (weight l : ℂ) = μ}) := by
  have hle (μ : ℂ) : Submodule.span ℂ (descendant L Ω '' {l | (weight l : ℂ) = μ}) ≤
      Module.End.eigenspace (L 0) μ := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl, rfl⟩
    exact Module.End.mem_eigenspace_iff.2 (H.apply_zero_descendant l)
  have htop : ⨆ μ : ℂ, Submodule.span ℂ (descendant L Ω '' {l | (weight l : ℂ) = μ}) = ⊤ := by
    rw [eq_top_iff, ← H.span_descendant, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨l, rfl, rfl⟩)
  exact (congrFun (((L 0).eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).1 hle) μ).symm

theorem finiteDimensional_eigenspace (μ : ℂ) :
    FiniteDimensional ℂ (Module.End.eigenspace (L 0) μ) := by
  have hfin : {l : List ℕ | (weight l : ℂ) = μ}.Finite := by
    by_cases h : ∃ k : ℕ, (k : ℂ) = μ
    · obtain ⟨k, rfl⟩ := h
      exact (finite_weight_eq k).subset fun l hl => Nat.cast_injective hl
    · rw [Set.eq_empty_of_forall_notMem fun l hl => h ⟨_, hl⟩]
      exact Set.finite_empty
  rw [H.eigenspace_eq]
  exact FiniteDimensional.span_of_finite ℂ (hfin.image _)

/-- The vacuum is the only vector of energy zero, up to factors. -/
theorem eigenspace_zero : Module.End.eigenspace (L 0) 0 = Submodule.span ℂ {Ω} := by
  have h : {l : List ℕ | (weight l : ℂ) = 0} = {[]} := Set.ext fun l => by
    rw [Set.mem_ofPred_eq, Nat.cast_eq_zero, Set.mem_singleton_iff]
    cases l with
    | nil => exact iff_of_true weight_nil rfl
    | cons n l => exact iff_of_false (by rw [weight_cons]; omega) (List.cons_ne_nil n l)
  rw [H.eigenspace_eq, h, Set.image_singleton, descendant_nil]

/-- The coefficient of the vacuum. -/
theorem exists_coefficient : ∃ ε : V →ₗ[ℂ] ℂ, ε Ω = 1 ∧ ∀ n ≤ 0, ∀ v, ε (L n v) = 0 := by
  have hΩ : Ω ∈ Module.End.eigenspace (L 0) 0 :=
    Module.End.mem_eigenspace_iff.2 (by rw [H.apply_vacuum 0 (by norm_num), zero_smul])
  have hv : Ω ∉ ⨆ (μ : ℂ) (_ : μ ≠ 0), Module.End.eigenspace (L 0) μ := fun h =>
    H.ne_zero (Submodule.disjoint_def.1 ((L 0).eigenspaces_iSupIndep 0) Ω hΩ h)
  obtain ⟨ε, hε, hΩ⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[ℂ] ℂ) hv 1
  have hε' {μ : ℂ} (hμ : μ ≠ 0) {v : V} (hv : L 0 v = μ • v) : ε v = 0 :=
    LinearMap.congr_fun hε ⟨v, Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ
      (Module.End.mem_eigenspace_iff.2 hv))⟩
  refine ⟨ε, hΩ, fun n hn v => ?_⟩
  have h : Submodule.span ℂ (Set.range (descendant L Ω)) ≤ LinearMap.ker (ε ∘ₗ L n) :=
    Submodule.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      change ε (L n (descendant L Ω l)) = 0
      rcases hn.eq_or_lt with rfl | hn
      · rw [H.apply_zero_descendant, map_smul]
        by_cases hl : (weight l : ℂ) = 0
        · rw [hl, zero_smul]
        · rw [hε' hl (H.apply_zero_descendant l), smul_zero]
      · have h := H.apply_zero_descendant ((-n - 1).toNat :: l)
        rw [descendant_cons, show -((-n - 1).toNat : ℤ) - 1 = n by omega] at h
        exact hε' (Nat.cast_ne_zero.2 (by rw [weight_cons]; omega)) h)
  exact h (H.span_descendant ▸ Submodule.mem_top)

/-- Almost all positive modes kill a given vector. -/
theorem exists_eq_zero (v : V) : ∃ K : ℤ, ∀ n, K ≤ n → L n v = 0 := by
  let W : Submodule ℂ V :=
    { carrier := {v | ∃ K : ℤ, ∀ n, K ≤ n → L n v = 0}
      add_mem' := by
        rintro v w ⟨K, hK⟩ ⟨M, hM⟩
        exact ⟨max K M, fun n hn => by
          rw [map_add, hK n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), add_zero]⟩
      zero_mem' := ⟨0, fun n _ => map_zero _⟩
      smul_mem' := by
        rintro a v ⟨K, hK⟩
        exact ⟨K, fun n hn => by rw [map_smul, hK n hn, smul_zero]⟩ }
  have hW : W = ⊤ := by
    refine H.eq_top W ⟨-1, H.apply_vacuum⟩ ?_
    rintro m v ⟨K, hK⟩
    refine ⟨max (max K (K - m)) (1 - m), fun n hn => ?_⟩
    rw [H.commutator, hK n (by omega), hK (n + m) (by omega), if_neg (by omega), map_zero,
      smul_zero, zero_smul, add_zero, add_zero]
  have hv : v ∈ W := hW ▸ Submodule.mem_top
  exact hv

end IsVacuum

end ComplementaryLemmas.VirasoroVacuum
