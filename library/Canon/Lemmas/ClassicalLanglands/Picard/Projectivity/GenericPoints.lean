import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.GoodPartition

/-!
# Generic points and the sections vanishing at them

Each further point outside a given finite set can be chosen to lower by one the dimension of the
sections vanishing at the points chosen so far. A split evaluation is bijective exactly when no
non-zero section vanishes on either half.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_finrank_vanishingSections`.
* `bijective_splitSections_iff`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K] (L : C.Bundle K)

/-- The sections vanishing at the points of a set. -/
noncomputable def vanishingSections (t : Finset (C.A →ₐ[k] k)) : Submodule K L.M :=
  L.sections ⊓ ⨅ e ∈ t, L.vanishingAt e

omit [IsAlgClosed k] in
theorem mem_vanishingSections {t : Finset (C.A →ₐ[k] k)} {y : L.M} :
    y ∈ L.vanishingSections t ↔ y ∈ L.sections ∧ ∀ e ∈ t, y ∈ L.vanishingAt e := by
  simp [vanishingSections]

omit [IsAlgClosed k] in
theorem finite_vanishingSections (t : Finset (C.A →ₐ[k] k)) :
    Module.Finite K (L.vanishingSections t) :=
  haveI := L.finite_sections
  Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)

omit [IsAlgClosed k] in
/-- Every section is the overlap part of a unique pair on the charts. -/
theorem exists_eq_of_mem_sections {y : L.M} (hy : y ∈ L.sections) :
    ∃ p : LinearMap.ker L.cech, L.ι₀ p.1.1 = y := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hy
  exact ⟨⟨(a, -b), by simp [cech, ha, hb]⟩, ha⟩

omit [IsAlgClosed k] in
theorem eq_zero_of_ι₀_fst_eq_zero {p : LinearMap.ker L.cech} (h : L.ι₀ p.1.1 = 0) : p = 0 := by
  refine Subtype.ext (Prod.ext (L.injective₀ (h.trans (map_zero _).symm)) (L.injective₁ ?_))
  have h2 : L.ι₀ p.1.1 + L.ι₁ p.1.2 = 0 := p.2
  rw [h, zero_add] at h2
  exact h2.trans (map_zero L.ι₁).symm

/-- A non-zero section vanishes at finitely many points of the overlap. -/
theorem finite_setOf_mem_vanishingAt {y : L.M} (hy : y ∈ L.sections) (hy0 : y ≠ 0) :
    {e : C.A →ₐ[k] k | y ∈ L.vanishingAt e}.Finite := by
  obtain ⟨p, rfl⟩ := L.exists_eq_of_mem_sections hy
  have hp : p ≠ 0 := fun h ↦ hy0 (by simp [h])
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq
    ((L.euler - (trivial C K).euler).toNat + 1)
  have h := L.card_add_le_of_forall_evalSection_eq_zero hp t fun e he ↦
    (L.evalSection_eq_zero_iff e p).2 (ht he)
  omega

/-- A further generic point lowers the dimension by one. -/
theorem exists_finrank_vanishingSections_insert [DecidableEq (C.A →ₐ[k] k)]
    {t : Finset (C.A →ₐ[k] k)} (hne : L.vanishingSections t ≠ ⊥) {S : Set (C.A →ₐ[k] k)}
    (hS : S.Finite) :
    ∃ e ∉ t, e ∉ S ∧ Module.finrank K (L.vanishingSections (insert e t)) + 1 =
      Module.finrank K (L.vanishingSections t) := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have := C.infinite_point
  obtain ⟨e, he⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff
    ((hS.union t.finite_toSet).union (L.finite_setOf_mem_vanishingAt (mem_vanishingSections L
      |>.1 hy).1 hy0)))
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, Finset.mem_coe,
    Set.mem_ofPred_eq, not_or] at he
  refine ⟨e, he.1.2, he.1.1, ?_⟩
  have := L.finite_vanishingSections t
  set φ := (L.vanishingAt e).mkQ ∘ₗ (L.vanishingSections t).subtype
  have hker : Module.finrank K (LinearMap.ker φ) =
      Module.finrank K (L.vanishingSections (insert e t)) := by
    have h : L.vanishingSections (insert e t) ≤ L.vanishingSections t := fun z hz ↦ by
      rw [mem_vanishingSections] at hz ⊢
      exact ⟨hz.1, fun e' he' ↦ hz.2 e' (Finset.mem_insert_of_mem he')⟩
    rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
    refine (LinearEquiv.ofEq _ _ (Submodule.ext fun z ↦ ?_)).finrank_eq
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      mem_vanishingSections, Finset.mem_insert, forall_eq_or_imp]
    exact ⟨fun h ↦ ⟨(mem_vanishingSections L |>.1 z.2).1, h,
      (mem_vanishingSections L |>.1 z.2).2⟩, fun h ↦ h.2.1⟩
  have hrange : Module.finrank K (LinearMap.range φ) = 1 := by
    refine le_antisymm ((Submodule.finrank_le _).trans (L.finrank_fibreAt e).le)
      (Nat.one_le_iff_ne_zero.2 fun h ↦ he.2 ?_)
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    have := LinearMap.congr_fun h ⟨y, hy⟩
    simpa [φ] using this
  rw [← φ.finrank_range_add_finrank_ker, hrange, hker, add_comm]

/-- Generic points outside a finite set impose independent conditions. -/
theorem exists_finrank_vanishingSections {n : ℕ} (hn : L.euler = n)
    (hgn : (trivial C K).h1 + 1 ≤ n) {S : Set (C.A →ₐ[k] k)} (hS : S.Finite) (m : ℕ) (hm : m ≤ n) :
    ∃ t : Finset (C.A →ₐ[k] k), t.card = m ∧ (∀ e ∈ t, e ∉ S) ∧
      Module.finrank K (L.vanishingSections t) = n - m := by
  classical
  induction m with
  | zero =>
    refine ⟨∅, rfl, by simp, ?_⟩
    rw [show L.vanishingSections ∅ = L.sections by simp [vanishingSections], ← h0_eq]
    have h := L.euler_eq
    rw [h1_eq_zero_of_lt_euler (L := L) (by omega), hn] at h
    omega
  | succ m ih =>
    obtain ⟨t, ht, htS, hdim⟩ := ih (by omega)
    have hne : L.vanishingSections t ≠ ⊥ := fun h ↦ by
      rw [h, finrank_bot] at hdim
      omega
    obtain ⟨e, het, heS, he⟩ := L.exists_finrank_vanishingSections_insert hne hS
    exact ⟨insert e t, by rw [Finset.card_insert_of_notMem het, ht],
      fun e' he' ↦ (Finset.mem_insert.1 he').elim (fun h ↦ h ▸ heS) (htS e'), by omega⟩

/-- The split evaluation is bijective exactly when no non-zero section vanishes on either half. -/
theorem bijective_splitSections_iff [DecidableEq (C.A →ₐ[k] k)] {P : Finset (C.A →ₐ[k] k)}
    (hP : P.card = 2 * L.h0) (s : Finset P) :
    Function.Bijective (L.splitSections P s) ↔
      L.vanishingSections (s.map (Function.Embedding.subtype _)) = ⊥ ∧
        L.vanishingSections (sᶜ.map (Function.Embedding.subtype _)) = ⊥ := by
  have := L.finite_ker
  have key : ∀ t : Finset P, L.vanishingSections (t.map (Function.Embedding.subtype _)) = ⊥ ↔
      ∀ p, (∀ c ∈ t, L.evalSection c.1 p = 0) → p = 0 := by
    intro t
    refine ⟨fun h p hp ↦ L.eq_zero_of_ι₀_fst_eq_zero ?_, fun h ↦ ?_⟩
    · rw [← Submodule.mem_bot K, ← h, mem_vanishingSections]
      refine ⟨L.ι₀_fst_mem_sections p, fun e he ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 he
      exact (L.evalSection_eq_zero_iff _ p).1 (hp c hc)
    · refine eq_bot_iff.2 fun y hy ↦ ?_
      rw [mem_vanishingSections] at hy
      obtain ⟨p, rfl⟩ := L.exists_eq_of_mem_sections hy.1
      rw [h p fun c hc ↦ (L.evalSection_eq_zero_iff _ p).2
        (hy.2 _ (Finset.mem_map.2 ⟨c, hc, rfl⟩))]
      simp
  rw [key, key]
  refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun h ↦ bijective_splitEval_of_forall_eq_zero
    (fun c : P ↦ L.finrank_fibreAt c.1) _ (by rw [Fintype.card_coe]; exact hP) h.1
    fun p hp ↦ h.2 p fun c hc ↦ hp c (Finset.mem_compl.1 hc)⟩
  · refine congrArg Prod.fst (h.1 (a₁ := (p, 0)) (a₂ := 0) ?_)
    funext c
    rw [map_zero, splitEval_apply]
    by_cases hc : c ∈ s <;> simp [hc, hp]
  · refine congrArg Prod.snd (h.1 (a₁ := (0, p)) (a₂ := 0) ?_)
    funext c
    rw [map_zero, splitEval_apply]
    by_cases hc : c ∈ s
    · simp [hc]
    · simp [hc, hp c (Finset.mem_compl.2 hc)]

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
