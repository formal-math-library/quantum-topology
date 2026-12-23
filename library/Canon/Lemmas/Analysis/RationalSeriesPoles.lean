/-
The poles of a rational series are those of its coefficient functions.
-/
import Canon.Lemmas.Checks.SeriesValue
import Canon.Lemmas.FurtherNotions.MathlibLinks.RationalExpansion
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Meromorphic.Order

/-!
# The poles of a rational series

A rational function with values in a complex vector space has a pole where one of its coefficient
functions has one.

## Main results

* `RationalSeries.mem_poles_iff_meromorphicOrderAt`
-/

open Filter Topology Polynomial LinearRecurrence QuantumGroup FurtherNotions Bornology

namespace RationalSeries

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℕ → V} {a : ℂ}

/-- A polynomial that generates a sequence generates its image under a linear map. -/
theorem isGeneratingPoly_map (L : V →ₗ[ℂ] ℂ) {g : ℂ[X]} (hg : IsGeneratingPoly g c) :
    IsGeneratingPoly g fun r => L (c r) :=
  GTL.isGeneratingPoly_iff.2 fun h => by
    rw [← GTL.map_evalSeq, GTL.isGeneratingPoly_iff.1 hg, map_zero]

/-- The poles of a rational series are the poles of the series of its coefficients. -/
theorem mem_poles_iff_exists_map (hc : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g c) :
    a ∈ poles c ↔ ∃ L : V →ₗ[ℂ] ℂ, a ∈ poles fun r => L (c r) := by
  refine ⟨fun ha => ?_, fun ⟨L, hL⟩ g hg => hL g (isGeneratingPoly_map L hg)⟩
  obtain ⟨g, ⟨hg0, hg⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT _ natDegree hc
  obtain ⟨h, rfl⟩ := dvd_iff_isRoot.2 (ha g hg)
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hg0
  have hh : ¬ IsGeneratingPoly h c := fun hh => by
    have h1 := hmin ⟨hh0, hh⟩
    rw [natDegree_mul (X_sub_C_ne_zero a) hh0, natDegree_X_sub_C] at h1
    omega
  obtain ⟨k, hk⟩ := not_forall.1 (mt GTL.isGeneratingPoly_iff.2 hh)
  obtain ⟨L, hL⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).1 hk)
  refine ⟨L, fun g' hg' => by_contra fun h0 => hL ?_⟩
  obtain ⟨p, q, hpq⟩ : IsCoprime g' (X - C a) :=
    ((irreducible_X_sub_C a).coprime_iff_not_dvd.2 (mt dvd_iff_isRoot.1 h0)).symm
  have key : k * h = p * k * h * g' + k * q * ((X - C a) * h) := by
    linear_combination (-(k * h)) * hpq
  rw [key, map_add, GTL.isGeneratingPoly_iff.1 hg, add_zero, GTL.map_evalSeq]
  exact GTL.isGeneratingPoly_iff.1 hg' _

/-- The poles of an element of the field of rational functions are the zeros of its denominator. -/
theorem meromorphicOrderAt_eval_neg_iff (f : RatFunc ℂ) :
    meromorphicOrderAt (fun u => f.eval (RingHom.id ℂ) u) a < 0 ↔ f.denom.eval a = 0 := by
  have han : ∀ p : ℂ[X], AnalyticAt ℂ (fun u => p.eval u) a := fun p =>
    AnalyticOnNhd.eval_polynomial p a (Set.mem_univ a)
  have hf : (fun u => f.eval (RingHom.id ℂ) u) = fun u => f.num.eval u / f.denom.eval u :=
    funext fun u => by rw [RatFunc.eval, eval₂_id, eval₂_id]
  rw [hf]
  refine ⟨fun h => by_contra fun h0 => not_le.2 h
    ((han _).div (han _) h0).meromorphicOrderAt_nonneg, fun h0 => not_le.1 fun h => ?_⟩
  obtain ⟨l, hl⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
    ((han _).meromorphicAt.div (han _).meromorphicAt) h
  have h1 := hl.mul ((han f.denom).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : ∀ᶠ u in 𝓝[≠] a, f.num.eval u / f.denom.eval u * f.denom.eval u = f.num.eval u := by
    filter_upwards [nhdsNE_le_cofinite a
      (finite_setOfPred_isRoot f.denom_ne_zero).compl_mem_cofinite] with u hu using
        div_mul_cancel₀ _ hu
  have h3 := tendsto_nhds_unique (h1.congr' h2)
    ((han f.num).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨x, y, hxy⟩ := f.isCoprime_num_denom
  simpa [← h3, h0] using congrArg (eval a) hxy

/-- **The poles of a rational series** are the points at which one of the coefficients of its value,
a meromorphic function, has a pole. -/
theorem mem_poles_iff_meromorphicOrderAt (hc : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g c) :
    a ∈ poles c ↔ ∃ L : V →ₗ[ℂ] ℂ, meromorphicOrderAt (fun u => L (value c u)) a < 0 := by
  refine (mem_poles_iff_exists_map hc).trans (exists_congr fun L => ?_)
  obtain ⟨f, hf⟩ := exists_isExpansion (c := fun r => L (c r)) fun h => by
    obtain ⟨g, hg0, hg⟩ := hc
    exact hg0 (Polynomial.funext fun u => by
      rw [eval_zero, (h.ge (Set.mem_univ u)) g (isGeneratingPoly_map L hg)])
  rw [hf.poles_eq, Set.mem_ofPred_eq, ← meromorphicOrderAt_eval_neg_iff]
  refine iff_of_eq (congrArg (· < 0) (meromorphicOrderAt_congr ?_))
  obtain ⟨P, K, h, -⟩ := GTL.exists_isAdapted hc
  filter_upwards [nhdsNE_le_cofinite a P.finite_toSet.compl_mem_cofinite] with u hu
  rw [← hf.value_eq, h.value_eq hu, GTL.map_evalSeq]
  exact (h.map L).value_eq hu

end RationalSeries
