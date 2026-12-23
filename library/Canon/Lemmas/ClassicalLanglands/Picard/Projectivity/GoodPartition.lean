import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.SectionBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.VanishingSubbundle

/-!
# Every bundle of large degree has a good partition of `2n` points

For a bundle of degree at least `3g` with `n` sections every set of `2n` points of the overlap has
a half whose values determine the sections, with the other half as well. So the products of two complementary evaluation
determinants have no common zero.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_bijective_splitSections`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K] (L : C.Bundle K)

omit [IsAlgClosed k] in
/-- A section vanishes at a point when its part on the overlap does. -/
theorem evalSection_eq_zero_iff (e : C.A →ₐ[k] k) (p : LinearMap.ker L.cech) :
    L.evalSection e p = 0 ↔ L.ι₀ p.1.1 ∈ L.vanishingAt e := by
  rw [evalSection_apply, Submodule.Quotient.mk_eq_zero]

omit [IsAlgClosed k] in
theorem ι₀_fst_mem_sections (p : LinearMap.ker L.cech) : L.ι₀ p.1.1 ∈ L.sections :=
  ⟨⟨p.1.1, rfl⟩, -p.1.2, by
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_left p.2⟩

/-- The joint evaluation at the points of a set whose subbundle has no first cohomology is
surjective. -/
theorem surjective_pi_evalSection {n : ℕ} (hn : L.euler = n)
    (t : Finset (C.A →ₐ[k] k)) (ht : (trivial C K).h1 + 1 + t.card ≤ n) :
    Function.Surjective (LinearMap.pi fun c : t ↦ L.evalSection c.1) := by
  classical
  obtain ⟨N, f, hf, heul, hsec, -⟩ := exists_subbundle_vanishing L t
  have h0L : L.h0 = n := by
    have h := L.euler_eq
    rw [h1_eq_zero_of_lt_euler (L := L) (by omega), hn] at h
    omega
  have h0N : N.h0 + t.card = n := by
    have h := N.euler_eq
    rw [h1_eq_zero_of_lt_euler (L := N) (by omega)] at h
    omega
  have := L.finite_ker
  set φ := LinearMap.pi fun c : t ↦ L.evalSection c.1
  have hker : Module.finrank K (LinearMap.ker φ) ≤ N.h0 := by
    have := N.finite_sections
    have : Module.Finite K (L.sections ⊓ ⨅ e ∈ t, L.vanishingAt e : Submodule K L.M) :=
      hsec ▸ Module.Finite.map _ _
    rw [Bundle.h0_eq, (Submodule.equivMapOfInjective (f.map.restrictScalars K) hf N.sections
      ).finrank_eq, hsec]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((L.ι₀ ∘ₗ LinearMap.fst K L.M₀ L.M₁) ∘ₗ (LinearMap.ker L.cech).subtype ∘ₗ
        (LinearMap.ker φ).subtype).codRestrict _ fun p ↦ ?_) fun p q h ↦ ?_
    · refine Submodule.mem_inf.2 ⟨L.ι₀_fst_mem_sections p.1, ?_⟩
      simp only [Submodule.mem_iInf]
      exact fun e he ↦ (L.evalSection_eq_zero_iff e p.1).1 (congrFun p.2 ⟨e, he⟩)
    · have h0 : L.ι₀ p.1.1.1 = L.ι₀ q.1.1.1 := congrArg Subtype.val h
      have h1 : L.ι₁ p.1.1.2 = L.ι₁ q.1.1.2 :=
        add_left_cancel (a := L.ι₀ p.1.1.1) <| by
          have hp' : L.ι₀ p.1.1.1 + L.ι₁ p.1.1.2 = 0 := p.1.2
          have hq' : L.ι₀ q.1.1.1 + L.ι₁ q.1.1.2 = 0 := q.1.2
          rw [hp', h0, hq']
      exact Subtype.ext (Subtype.ext (Prod.ext (L.injective₀ h0) (L.injective₁ h1)))
  have : ∀ c : t, FiniteDimensional K (L.fibreAt c.1) := fun c ↦ inferInstance
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [show Module.finrank K (LinearMap.ker L.cech) = n from h0L] at hrn
  have hcod : Module.finrank K (∀ c : t, L.fibreAt c.1) = t.card := by
    rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun c _ ↦ L.finrank_fibreAt c.1,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [hcod]
  omega

/-- A non-zero section vanishes at at most as many points as the degree. -/
theorem card_add_le_of_forall_evalSection_eq_zero {p : LinearMap.ker L.cech} (hp : p ≠ 0)
    (t : Finset (C.A →ₐ[k] k)) (ht : ∀ e ∈ t, L.evalSection e p = 0) :
    (trivial C K).euler + t.card ≤ L.euler := by
  obtain ⟨N, f, hf, heul, hsec, -⟩ := exists_subbundle_vanishing L t
  have hmem : L.ι₀ p.1.1 ∈ N.sections.map (f.map.restrictScalars K) := by
    rw [hsec]
    refine Submodule.mem_inf.2 ⟨L.ι₀_fst_mem_sections p, ?_⟩
    simp only [Submodule.mem_iInf]
    exact fun e he ↦ (L.evalSection_eq_zero_iff e p).1 (ht e he)
  obtain ⟨x, hx, hfx⟩ := hmem
  have hN : N.h0 ≠ 0 := fun h ↦ hp (by
    rw [sections_eq_bot_iff.2 h, SetLike.mem_coe, Submodule.mem_bot] at hx
    rw [hx, map_zero] at hfx
    have h0 : p.1.1 = 0 := L.injective₀ (hfx.symm.trans (map_zero _).symm)
    have h1 : p.1.2 = 0 := L.injective₁ (by
      have h2 : L.ι₀ p.1.1 + L.ι₁ p.1.2 = 0 := p.2
      rwa [h0, map_zero, zero_add, ← map_zero L.ι₁] at h2)
    exact Subtype.ext (Prod.ext h0 h1))
  have := euler_trivial_le hN
  omega

/-- Every set of `2n` points has a half that together with its complement splits the values
bijectively. -/
theorem exists_bijective_splitSections [DecidableEq (C.A →ₐ[k] k)] {n : ℕ} (hn : L.euler = n)
    (hbig : 2 * (trivial C K).h1 + 1 ≤ n) (P : Finset (C.A →ₐ[k] k)) (hP : P.card = 2 * n) :
    ∃ s : Finset P, s.card = n ∧ Function.Bijective (L.splitSections P s) := by
  have h0L : L.h0 = n := by
    have h := L.euler_eq
    rw [h1_eq_zero_of_lt_euler (L := L) (by omega), hn] at h
    omega
  have := L.finite_ker
  refine exists_bijective_splitEval (fun c : P ↦ L.finrank_fibreAt c.1)
    (fun c : P ↦ L.evalSection c.1) (g := (trivial C K).h1) h0L (by rw [Fintype.card_coe, hP]) (by omega)
    (fun t ht ↦ ?_) (fun p hp t ht ↦ ?_)
  · intro y
    let t' : Finset (C.A →ₐ[k] k) := t.map (Function.Embedding.subtype _)
    have hmem : ∀ c : t', ∃ h : c.1 ∈ P, (⟨c.1, h⟩ : P) ∈ t := fun c ↦ by
      obtain ⟨c', hc', h⟩ := Finset.mem_map.1 c.2
      simp only [Function.Embedding.coe_subtype] at h
      exact ⟨h ▸ c'.2, by simpa [← h] using hc'⟩
    obtain ⟨p, hp⟩ := L.surjective_pi_evalSection hn t' (by rw [Finset.card_map]; omega)
      fun c ↦ y ⟨⟨c.1, (hmem c).1⟩, (hmem c).2⟩
    refine ⟨p, funext fun c ↦ ?_⟩
    exact congrFun hp ⟨c.1.1, Finset.mem_map.2 ⟨c.1, c.2, rfl⟩⟩
  · have h := L.card_add_le_of_forall_evalSection_eq_zero hp (t.map (Function.Embedding.subtype _))
      fun e he ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 he
        exact ht c hc
    have := (trivial C K).euler_eq
    have := h0_trivial_ne_zero (C := C) (K := K)
    rw [hn, Finset.card_map] at h
    omega

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
