/-
A pair of curves on a closed surface with a sum over the crossings that does not vanish.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Criterion
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.CupForm
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.HandleTwist
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Inversion

/-!
# A sum over crossings that does not vanish

On a closed oriented surface of genus at least two Goldman's sum over the crossings of two curves is
not zero at some irreducible representation.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_crossing_ne_zero`: the curves and the representation.
-/

open FundamentalGroup Goldman LieAlgebra.SpecialLinear Matrix groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- **A sum over crossings that does not vanish.**  A closed oriented surface of genus at least two
has two curves in general position and an irreducible representation in `SL₂(ℂ)` at which Goldman's
sum over the crossings, the bracket of the trace functions of the curves, is not zero. -/
theorem exists_crossing_ne_zero {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) :
    ∃ (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ) (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
      (γα γβ : FundamentalGroup S x)
      (e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup S x),
      (¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (ρ γ).1 *ᵥ v = t • v) ∧
      MeetsInGeneralPosition α β ∧ RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ ∧
      RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩ ∧
      (∀ st, RepresentsLoop (e st) (productLoop α β st.1.1 st.1.2 st.2)) ∧
      ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
        ((ρ (e st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γβ).1.trace)) ≠ 0 := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
  obtain ⟨ρ, γβ, γα, w, s, hρ, hs, hdual, hval⟩ := exists_irreducible_twist o (x := x) hS hg h1
  obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_meetsInGeneralPosition o γα γβ
  choose e he using fun st : {st : Circle × Circle // α st.1 = β st.2} =>
    exists_representsLoop x (productLoop α β st.1.1 st.1.2 st.2)
  refine ⟨ρ, α, β, γα, γβ, e, hρ, hαβ, hα, hβ, he, fun h0 => ?_⟩
  -- the twist has the class of the Hamiltonian cocycle
  obtain ⟨w', hdual', hcross⟩ := exists_traceHamiltonian_cocycle o hS (by omega) ρ h1 γβ
  obtain ⟨-, Ω, -, hn, hΩ⟩ := exists_cupForm_inv o (x := x) hS (by omega) (adjoint.comp ρ)
    (fun γ => smul_traceForm_adjoint 1 (ρ γ))
    (fun X Y => by rw [smul_traceForm_apply, smul_traceForm_apply, trace_mul_comm])
    (nondegenerate_smul_traceForm h1)
  obtain ⟨z, hz⟩ := exists_isFundamentalGroupCycle o (x := x) hS
  have h2 : H1π _ (w - w') = 0 := hn.1 _ fun Y => H1_induction_on Y fun v => by
    rw [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact ((hΩ z hz w v).trans (hdual z hz v)).trans
      ((hΩ z hz w' v).trans (hdual' z hz v)).symm
  obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_exists (w - w')).1 h2
  have h3 : (w γα).1 - (w' γα).1 = (ρ γα).1 * X.1 * (ρ γα)⁻¹.1 - X.1 := congrArg Subtype.val (hX γα)
  have h4 : (ρ γα)⁻¹.1 * (ρ γα).1 = 1 := congrArg Subtype.val (inv_mul_cancel (ρ γα))
  have h5 := hcross α β hαβ γα hα hβ e he
  rw [h0, mul_zero, ← sub_sub_self (w γα).1 (w' γα).1, h3, sub_mul, trace_sub, hval, sub_mul,
    mul_assoc _ (ρ γα)⁻¹.1, h4, mul_one, trace_sub, trace_mul_comm, sub_self, sub_zero] at h5
  rcases hs with rfl | rfl <;> norm_num at h5

end ComparisonTheorems.GoldmanBracket

end
