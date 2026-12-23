import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Sections

/-!
# Vanishing of the first cohomology in high degree

A form on the first cohomology of a bundle and a section give, by multiplication, a form on the
first cohomology of the structure bundle. Multiplication by a non-zero section is onto on first
cohomology, so a bundle with non-zero first cohomology has at most as many independent sections as
the genus.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.h0_le_h1_trivial`,
  `h1_eq_zero_of_lt_euler`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K] {L : C.Bundle K}

omit [IsAlgClosed k] in
/-- Multiplication by a section carries the coboundaries of the structure bundle to those of the
bundle. -/
theorem smul_mem_range_cech {y : L.M} (hy : y ∈ L.sections) {x : K ⊗[k] C.A}
    (hx : x ∈ LinearMap.range (trivial C K).cech) : x • y ∈ LinearMap.range L.cech := by
  obtain ⟨⟨p, rfl⟩, q, hq⟩ := hy
  obtain ⟨⟨(a : K ⊗[k] C.A₀), (b : K ⊗[k] C.A₁)⟩, rfl⟩ := hx
  refine ⟨(a • p, b • q), ?_⟩
  change L.ι₀ (a • p) + L.ι₁ (b • q) = (C.res₀ K a + C.res₁ K b) • L.ι₀ p
  rw [L.map_smul₀, L.map_smul₁, hq, add_smul]

/-- A bundle with non-zero first cohomology has no more independent sections than the first
cohomology of the structure bundle has dimensions. -/
theorem h0_le_h1_trivial (h : L.h1 ≠ 0) : L.h0 ≤ (trivial C K).h1 := by
  have := C.isDomain (K := K)
  have := L.finite_coker
  have hH : Module.Finite K ((K ⊗[k] C.A) ⧸ LinearMap.range (trivial C K).cech) :=
    (trivial C K).finite_coker
  obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual K (L.M ⧸ LinearMap.range L.cech), lam ≠ 0 := by
    by_contra! hall
    have : Subsingleton (Module.Dual K (L.M ⧸ LinearMap.range L.cech)) :=
      ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    exact h (by rw [h1, ← Subspace.dual_finrank_eq, Module.finrank_zero_of_subsingleton])
  let μ : Module.Dual K L.M := lam.comp (LinearMap.range L.cech).mkQ
  have hμ : ∀ y ∈ L.sections, LinearMap.range (trivial C K).cech ≤
      LinearMap.ker (μ.comp ((LinearMap.toSpanSingleton (K ⊗[k] C.A) L.M y).restrictScalars K)) :=
    fun y hy (x : K ⊗[k] C.A) hx ↦ by
      change lam (Submodule.Quotient.mk (x • y)) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).2 (smul_mem_range_cech hy hx), map_zero]
  let Φ : L.sections →ₗ[K] Module.Dual K ((K ⊗[k] C.A) ⧸ LinearMap.range (trivial C K).cech) :=
    { toFun := fun y ↦ (LinearMap.range (trivial C K).cech).liftQ _ (hμ y y.2)
      map_add' := fun y z ↦ Submodule.linearMap_qext _ (LinearMap.ext fun (x : K ⊗[k] C.A) ↦ by
        change μ (x • (y.1 + z.1)) = μ (x • y.1) + μ (x • z.1)
        rw [smul_add, map_add])
      map_smul' := fun r y ↦ Submodule.linearMap_qext _ (LinearMap.ext fun (x : K ⊗[k] C.A) ↦ by
        change μ (x • (r • y.1)) = r * μ (x • y.1)
        rw [smul_comm x r, map_smul, smul_eq_mul]) }
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 ?_
    rintro ⟨y, hy⟩ hy0
    refine Subtype.ext ?_
    by_contra hne
    replace hne : y ≠ 0 := hne
    obtain ⟨f, hf⟩ := exists_hom_trivial hy
    have hmap : ∀ b : K ⊗[k] C.A, f.map b = b • y := fun b ↦ by
      rw [← hf]
      exact (congrArg f.map (mul_one b).symm).trans (f.map.map_smul b (1 : K ⊗[k] C.A))
    have hinj : Function.Injective f.map := (injective_iff_map_eq_zero f.map).2 fun b hb ↦ by
      by_contra hb0
      exact hne (eq_zero_of_smul_eq_zero hb0 ((hmap b).symm.trans hb))
    refine hlam (Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_))
    obtain ⟨p, (x : K ⊗[k] C.A), hx⟩ := f.exists_sub_ι₀_mem_range hinj z
    have h₁ : μ (x • y) = 0 := LinearMap.congr_fun hy0 (Submodule.Quotient.mk x)
    have h₂ : μ (L.ι₀ p) = 0 := by
      change lam (Submodule.Quotient.mk (L.ι₀ p)) = 0
      rw [(Submodule.Quotient.mk_eq_zero (LinearMap.range L.cech)).2 ⟨(p, 0), by simp [cech]⟩,
        map_zero]
    change μ z = 0
    rw [← sub_add_cancel z (L.ι₀ p), map_add, h₂, ← hx, hmap, h₁, add_zero]
  rw [h0_eq]
  exact (LinearMap.finrank_le_finrank_of_injective hΦ).trans_eq Subspace.dual_finrank_eq

/-- The first cohomology vanishes once the Euler characteristic exceeds the genus. -/
theorem h1_eq_zero_of_lt_euler (h : (trivial C K).h1 < L.euler) : L.h1 = 0 := by
  by_contra h1ne
  have := h0_le_h1_trivial h1ne
  have := L.euler_eq
  omega

/-- The structure bundle has a non-zero section. -/
theorem h0_trivial_ne_zero : (trivial C K).h0 ≠ 0 := fun h ↦ by
  have := C.isDomain (K := K)
  have h1 : (1 : K ⊗[k] C.A) ∈ (trivial C K).sections :=
    ⟨⟨(1 : K ⊗[k] C.A₀), map_one (C.res₀ K)⟩, (1 : K ⊗[k] C.A₁), map_one (C.res₁ K)⟩
  exact one_ne_zero (α := K ⊗[k] C.A) ((Submodule.mem_bot K).1 (sections_eq_bot_iff.2 h ▸ h1))

/-- The first cohomology vanishes in degree at least twice the genus. -/
theorem h1_eq_zero_of_le_euler
    (h : (trivial C K).euler + 2 * (trivial C K).h1 ≤ L.euler) : L.h1 = 0 := by
  refine h1_eq_zero_of_lt_euler ?_
  have := (trivial C K).euler_eq
  have := h0_trivial_ne_zero (C := C) (K := K)
  omega

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
