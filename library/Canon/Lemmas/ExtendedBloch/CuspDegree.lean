/-
Chains of the completed space with the same local class have the same relative class.
-/
import Canon.Lemmas.ExtendedBloch.CuspClass
import Canon.Lemmas.SingularHomology.ExcisionPoint

/-!
# The relative class is detected at a point

Two chains of the completed space with boundary zero in the coinvariants whose images in the
completed quotient have the same class at a point outside the ends have projected relative chains
that differ by a boundary and a chain in the ends, provided that relative cycles of the quotient
are detected at that point.

## Main results

* `CuspChains.BallSystem.support_sbdry_project_toRelative`.
* `CuspChains.BallSystem.eq_value_of_local`, `CuspChains.BallSystem.value_eq_of_local`.
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology EquivariantChain

namespace CuspChains.BallSystem

variable {G H P M : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] (S : BallSystem G H P) (π : C(H, M))

/-- The chains in the ends. -/
def endsChains (n : ℕ) : Submodule ℤ (SChain M n) :=
  supported ℤ ℤ {τ | range τ ⊆ S.ends π}

omit [ContinuousConstSMul G H] in
/-- The chains in the ends are those supported there. -/
theorem mem_endsChains {n : ℕ} {e : SChain M n} :
    e ∈ S.endsChains π n ↔ ∀ τ ∈ e.support, range τ ⊆ S.ends π :=
  Iff.rfl

omit [ContinuousConstSMul G H] in
/-- Projection commutes with the boundaries up to chains in the ends. -/
theorem sbdry_project_sub_mem {n : ℕ} (z : S.Simplex (n + 2) →₀ ℤ) :
    sbdry M (n + 1) (S.project π (n + 2) z) -
      S.project π (n + 1) (linearCombination ℤ (S.boundary (n + 1)) z) ∈
        S.endsChains π (n + 1) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    convert add_mem ha hb using 1
    simp only [map_add]
    abel
  | single s m =>
    rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    refine Submodule.smul_mem _ m ?_
    rcases s with σ | p
    · have e1 : S.project π (n + 2) (single (.inl σ) 1) = push π (n + 2) (single σ.1 1) := by
        rw [project, linearCombination_single, one_smul, push_single]
      rw [e1, linearCombination_single, one_smul, ← push_sbdry]
      show push π (n + 1) (sbdry H (n + 1) (single σ.1 1)) -
        S.project π (n + 1) (S.reduceChain (n + 1) (sbdry H (n + 1) (single σ.1 1))) ∈ _
      induction sbdry H (n + 1) (single σ.1 1) using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        convert add_mem ha hb using 1
        simp only [map_add]
        abel
      | single τ m =>
        rw [← smul_single_one, map_smul, map_smul, map_smul, ← smul_sub]
        refine Submodule.smul_mem _ m ?_
        rw [push_single, reduceChain, linearCombination_single, one_smul]
        by_cases h : ∀ p, ¬ range τ ⊆ S.ball p
        · rw [S.reduce_of_forall h, project, linearCombination_single, one_smul, sub_self]
          exact zero_mem _
        · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 h
          rw [S.reduce_succ_of_subset hp, map_zero, sub_zero]
          refine single_mem_supported ℤ 1 ?_
          rintro _ ⟨t, rfl⟩
          exact ⟨τ t, mem_iUnion.2 ⟨p, hp ⟨t, rfl⟩⟩, rfl⟩
    · exact absurd p.2 (Nat.succ_ne_zero _)

/-- Projection forgets the action. -/
theorem project_smul (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) {n : ℕ} (g : G)
    (z : S.Simplex n →₀ ℤ) : S.project π n (mapDomain (g • ·) z) = S.project π n z := by
  rw [project, linearCombination_mapDomain]
  congr 2
  funext s
  rcases s with σ | p
  · exact congrArg (single · (1 : ℤ))
      (ContinuousMap.ext fun t => ((hfib _ _).2 ⟨g, rfl⟩).symm)
  · rfl

/-- A chain of the completed space with boundary zero in the coinvariants gives a relative cycle
of the quotient. -/
theorem support_sbdry_project_toRelative (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) {n : ℕ}
    (c : SChain S.Hat (n + 2))
    (hc : mapDomain (Quotient.mk'' : C(Splx (n + 1), S.Hat) →
      MulAction.orbitRel.Quotient G C(Splx (n + 1), S.Hat)) (sbdry S.Hat (n + 1) c) = 0) :
    ∀ τ ∈ (sbdry M (n + 1) (S.project π (n + 2) (S.toRelative (n + 2) c))).support,
      range τ ⊆ S.ends π := by
  have h := S.sbdry_project_sub_mem π (S.toRelative (n + 2) c)
  have hz : S.project π (n + 1) (S.toRelative (n + 1) (sbdry S.Hat (n + 1) c)) = 0 := by
    rw [show S.project π (n + 1) (S.toRelative (n + 1) (sbdry S.Hat (n + 1) c)) =
      linearCombination ℤ (fun σ => S.project π (n + 1) (S.toRelative (n + 1) (single σ 1)))
        (sbdry S.Hat (n + 1) c) from LinearMap.congr_fun
          (f := S.project π (n + 1) ∘ₗ S.toRelative (n + 1))
          (schain_hom_ext fun σ => by simp [linearCombination_single]) _]
    refine linearCombination_eq_zero_of_mapDomain_eq_zero _ (fun g σ => ?_) hc
    rw [show single (g • σ) 1 = push (S.translate g) (n + 1) (single σ 1) from
      (push_single (S.translate g) σ 1).symm, S.toRelative_smul, S.project_smul π hfib]
  rw [S.boundary_toRelative, hz, sub_zero] at h
  exact (S.mem_endsChains π).1 h

variable {N : Type*} [TopologicalSpace N] [T1Space N] (π' : C(S.Hat, N)) {j : C(M, N)}

/-- **An invariant of relative classes is detected at a point.** A chain of the quotient with
boundary in the ends and a chain of the completed space with boundary zero in the coinvariants
that have the same image in the completed quotient near a point outside the ends have the same
value. -/
theorem eq_value_of_local {A : Type*} [AddCommGroup A] {n : ℕ} {W : SChain M (n + 2) →ₗ[ℤ] A}
    (hWe : ∀ e : SChain M (n + 2), (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W e = 0)
    (hWb : ∀ b : SChain M (n + 3), W (sbdry M (n + 2) b) = 0)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (hinv : ∀ (g : G) x, π' (g • x) = π' x)
    (hje : IsOpenEmbedding j) (hj : ∀ x, π' (S.incl x) = j (π x))
    (hideal : ∀ p, π' (S.ideal p) ∉ range j) {x : M} (hx : x ∉ S.ends π)
    (hdetect : ∀ z : SChain M (n + 2),
      (∀ τ ∈ (sbdry M (n + 1) z).support, range τ ⊆ S.ends π) →
      (∃ (b : SChain M (n + 3)) (e : SChain M (n + 2)),
        z = sbdry M (n + 2) b + e ∧ ∀ τ ∈ e.support, x ∉ range τ) →
      ∃ (b : SChain M (n + 3)) (e : SChain M (n + 2)),
        z = sbdry M (n + 2) b + e ∧ ∀ τ ∈ e.support, range τ ⊆ S.ends π)
    (c : SChain S.Hat (n + 2)) (z : SChain M (n + 2))
    (hc : mapDomain (Quotient.mk'' : C(Splx (n + 1), S.Hat) →
      MulAction.orbitRel.Quotient G C(Splx (n + 1), S.Hat)) (sbdry S.Hat (n + 1) c) = 0)
    (hz : ∀ τ ∈ (sbdry M (n + 1) z).support, range τ ⊆ S.ends π)
    (b : SChain N (n + 3)) (e : SChain N (n + 2)) (he : ∀ τ ∈ e.support, j x ∉ range τ)
    (h : push j (n + 2) z - push π' (n + 2) c = sbdry N (n + 2) b + e) :
    W z = W (S.project π (n + 2) (S.toRelative (n + 2) c)) := by
  classical
  obtain ⟨b₁, e₁, h₁, he₁⟩ := S.exists_push_sub_eq π π' j hinv hj c hc
  have hend : j x ∉ π' '' ⋃ p, S.hatBall p := by
    rintro ⟨y, hy, hyx⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hy
    rcases y with y | q
    · rw [show π' (Sum.inl y) = j (π y) from hj y] at hyx
      exact hx ⟨y, mem_iUnion.2 ⟨p, S.incl_mem_hatBall.1 hp⟩, hje.injective hyx⟩
    · exact hideal q ⟨x, hyx.symm⟩
  set z' := z - S.project π (n + 2) (S.toRelative (n + 2) c)
  have hz' : push j (n + 2) z' = sbdry N (n + 2) (b + b₁) + (e + e₁) := by
    simp only [z', map_sub, map_add]
    linear_combination (norm := abel) h + h₁
  obtain ⟨b₀, e₀, hz₀, he₀⟩ := exists_eq_sbdry_add_of_push hje x z' _ _ (fun τ hτ => by
    rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h' | h'
    · exact he τ h'
    · exact fun hjx => hend (he₁ τ h' hjx)) hz'
  obtain ⟨b₃, e₃, hz₃, he₃⟩ := hdetect z' (fun τ hτ => by
    simp only [z', map_sub] at hτ
    rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h' | h'
    · exact hz τ h'
    · exact S.support_sbdry_project_toRelative π hfib c hc τ h') ⟨b₀, e₀, hz₀, he₀⟩
  rw [← sub_eq_zero, ← map_sub]
  change W z' = 0
  rw [hz₃, map_add, hWb, hWe e₃ he₃, add_zero]

/-- **Invariants of the relative class are determined by the local class at a point.** -/
theorem value_eq_of_local {A : Type*} [AddCommGroup A] {n : ℕ} {W : SChain M (n + 2) →ₗ[ℤ] A}
    (hWe : ∀ e : SChain M (n + 2), (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W e = 0)
    (hWb : ∀ b : SChain M (n + 3), W (sbdry M (n + 2) b) = 0)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (hinv : ∀ (g : G) x, π' (g • x) = π' x)
    (hje : IsOpenEmbedding j) (hj : ∀ x, π' (S.incl x) = j (π x))
    (hideal : ∀ p, π' (S.ideal p) ∉ range j) {x : M} (hx : x ∉ S.ends π)
    (hdetect : ∀ z : SChain M (n + 2),
      (∀ τ ∈ (sbdry M (n + 1) z).support, range τ ⊆ S.ends π) →
      (∃ (b : SChain M (n + 3)) (e : SChain M (n + 2)),
        z = sbdry M (n + 2) b + e ∧ ∀ τ ∈ e.support, x ∉ range τ) →
      ∃ (b : SChain M (n + 3)) (e : SChain M (n + 2)),
        z = sbdry M (n + 2) b + e ∧ ∀ τ ∈ e.support, range τ ⊆ S.ends π)
    (c c' : SChain S.Hat (n + 2))
    (hc : mapDomain (Quotient.mk'' : C(Splx (n + 1), S.Hat) →
      MulAction.orbitRel.Quotient G C(Splx (n + 1), S.Hat)) (sbdry S.Hat (n + 1) c) = 0)
    (hc' : mapDomain (Quotient.mk'' : C(Splx (n + 1), S.Hat) →
      MulAction.orbitRel.Quotient G C(Splx (n + 1), S.Hat)) (sbdry S.Hat (n + 1) c') = 0)
    (b : SChain N (n + 3)) (e : SChain N (n + 2)) (he : ∀ τ ∈ e.support, j x ∉ range τ)
    (h : push π' (n + 2) c - push π' (n + 2) c' = sbdry N (n + 2) b + e) :
    W (S.project π (n + 2) (S.toRelative (n + 2) c)) =
      W (S.project π (n + 2) (S.toRelative (n + 2) c')) := by
  classical
  obtain ⟨b₁, e₁, h₁, he₁⟩ := S.exists_push_sub_eq π π' j hinv hj c hc
  have hend : j x ∉ π' '' ⋃ p, S.hatBall p := by
    rintro ⟨y, hy, hyx⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hy
    rcases y with y | q
    · rw [show π' (Sum.inl y) = j (π y) from hj y] at hyx
      exact hx ⟨y, mem_iUnion.2 ⟨p, S.incl_mem_hatBall.1 hp⟩, hje.injective hyx⟩
    · exact hideal q ⟨x, hyx.symm⟩
  refine S.eq_value_of_local π π' hWe hWb hfib hinv hje hj hideal hx hdetect c'
    (S.project π (n + 2) (S.toRelative (n + 2) c)) hc'
    (S.support_sbdry_project_toRelative π hfib c hc) (b - b₁) (e - e₁) (fun τ hτ => ?_) ?_
  · rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h' | h'
    · exact he τ h'
    · exact fun hjx => hend (he₁ τ h' hjx)
  · rw [map_sub]
    linear_combination (norm := abel) h - h₁

end CuspChains.BallSystem
