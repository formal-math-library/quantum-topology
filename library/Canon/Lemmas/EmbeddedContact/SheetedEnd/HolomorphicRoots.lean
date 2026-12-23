/-
The roots of a holomorphic family of polynomials.
-/
import Canon.Lemmas.Analysis.SimpleRoot
import Canon.Lemmas.EmbeddedContact.Ends.RootProducts
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GlobalSheets
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Roots of holomorphic families of polynomials

The simple roots of a polynomial whose coefficients are holomorphic functions of a parameter are
holomorphic functions as well.

## Main results

* `EmbeddedContact.Ends.exists_holomorphic_roots`: all roots over a convex set.
-/

open Filter Function Polynomial Topology

noncomputable section

namespace EmbeddedContact.Ends

/-- **Holomorphic roots**: over a convex set, the roots of polynomials with simple roots and
holomorphic coefficients are holomorphic functions. -/
theorem exists_holomorphic_roots {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {n : ℕ}
    {P : ℂ → ℂ[X]} (hP : ∀ j, DifferentiableOn ℂ (fun b => (P b).coeff j) U)
    (h : ∀ b ∈ U, ∃ A : Finset ℂ, A.card = n ∧ P b = ∏ a ∈ A, (X - C a)) :
    ∃ a : Fin n → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (a i) U) ∧
      ∀ b ∈ U, Injective (a · b) ∧ P b = ∏ i, (X - C (a i b)) := by
  obtain rfl | ⟨b₀, hb₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨fun _ _ => 0, by simp⟩
  have := hc.contractibleSpace ⟨b₀, hb₀⟩
  have := hU.locallyPathConnectedSpace
  have h1 (b : ℂ) : ∃ y : Fin n → ℂ, b ∈ U → Injective y ∧ P b = ∏ i, (X - C (y i)) := by
    by_cases hb : b ∈ U
    · obtain ⟨A, hA, hPA⟩ := h b hb
      let e := A.equivFinOfCardEq hA
      refine ⟨fun i => e.symm i, fun _ => ⟨Subtype.val_injective.comp e.symm.injective, ?_⟩⟩
      rw [hPA, ← Finset.prod_coe_sort, ← e.symm.prod_comp]
    · exact ⟨0, fun h => absurd h hb⟩
  choose y hy using h1
  have hy0 (b) (hb : b ∈ U) (w : ℂ) : (P b).eval w = 0 ↔ ∃ i, y b i = w := by
    rw [(hy b hb).2, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  have hdeg (b) (hb : b ∈ U) : (P b).natDegree ≤ n := by
    rw [(hy b hb).2]
    simp
  have hroot (b) (hb : b ∈ U) (i : Fin n) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g b ∧ g b = y b i ∧
      ∀ᶠ q in 𝓝 (b, y b i), (P q.1).eval q.2 = 0 ↔ g q.1 = q.2 := by
    refine exists_analyticAt_root (fun j => (hP j).analyticAt (hU.mem_nhds hb))
      ((hU.eventually_mem hb).mono hdeg) ((hy0 b hb _).2 ⟨i, rfl⟩) ?_
    have h1 := eval_derivative_prod_ne_zero (S := Finset.univ) (r := y b) (k := 0)
      (Finset.mem_univ i) (fun j _ hj => (hy b hb).1 hj) (by simp)
    rwa [pow_zero, one_mul, ← (hy b hb).2] at h1
  choose! g hg hgb hg0 using hroot
  have hgt (b) (hb : b ∈ U) (i : Fin n) : Tendsto (fun b' => (b', g b i b')) (𝓝 b) (𝓝 (b, y b i)) :=
    tendsto_id.prodMk_nhds (hgb b hb i ▸ (hg b hb i).continuousAt)
  obtain ⟨F, hF, hσ⟩ := exists_continuous_sheets (y := fun b : U => y b) (fun b => (hy b b.2).1)
    fun b => by
      have h1 : ∀ᶠ b' in 𝓝 (b : ℂ), ∀ i, ContinuousAt (g b i) b' ∧ (P b').eval (g b i b') = 0 ∧
          ∀ j, i ≠ j → g b i b' ≠ g b j b' := by
        refine eventually_all.2 fun i => (hg b b.2 i).eventually_continuousAt.and
          ((((hgt b b.2 i).eventually (hg0 b b.2 i)).mono fun b' h => h.2 rfl).and
            (eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => ?_))
        refine ((hg b b.2 i).continuousAt.ne_iff_eventually_ne (hg b b.2 j).continuousAt).1 ?_
        rw [hgb b b.2, hgb b b.2]
        exact (hy b b.2).1.ne hij
      refine ⟨_, continuous_subtype_val.continuousAt h1, fun i b' => g b i b', fun i b' hb' =>
        ((hb' i).1.comp continuousAt_subtype_val).continuousWithinAt, fun b' hb' => ?_⟩
      choose σ hσ using fun i => (hy0 b' b'.2 _).1 (hb' i).2.1
      have hσi : Injective σ := fun i j h => by_contra fun hij =>
        (hb' i).2.2 j hij ((hσ i).symm.trans ((congrArg _ h).trans (hσ j)))
      exact ⟨.ofBijective σ (Finite.injective_iff_bijective.1 hσi), hσ⟩
  let a (i : Fin n) : ℂ → ℂ := extend Subtype.val (F i) 0
  have haF (i : Fin n) (b : U) : a i b = F i b := Subtype.val_injective.extend_apply ..
  refine ⟨a, fun i b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨σ, hσb⟩ := hσ ⟨b, hb⟩
    have hac : ContinuousAt (a i) b := by
      rw [← hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨b, hb⟩)]
      exact (hF i).continuousAt.congr (.of_forall fun b => (haF i b).symm)
    have h1 : y b (σ i) = a i b := (hσb i).trans (haF i ⟨b, hb⟩).symm
    have h2 : Tendsto (fun b' => (b', a i b')) (𝓝 b) (𝓝 (b, y b (σ i))) :=
      tendsto_id.prodMk_nhds (h1 ▸ hac)
    refine ((hg b hb (σ i)).differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [h2.eventually (hg0 b hb (σ i)), hU.mem_nhds hb] with b' h3 hb'
    obtain ⟨σ', hσ'⟩ := hσ ⟨b', hb'⟩
    exact (h3.1 ((hy0 b' hb' _).2 ⟨σ' i, (hσ' i).trans (haF i ⟨b', hb'⟩).symm⟩)).symm
  · obtain ⟨σ, hσb⟩ := hσ ⟨b, hb⟩
    have h1 (i) : a i b = y b (σ i) := (haF i ⟨b, hb⟩).trans (hσb i).symm
    refine ⟨fun i j h => σ.injective ((hy b hb).1 ((h1 i).symm.trans (h.trans (h1 j)))), ?_⟩
    simp only [h1]
    exact (hy b hb).2.trans (Equiv.prod_comp σ fun i => X - C (y b i)).symm

end EmbeddedContact.Ends
