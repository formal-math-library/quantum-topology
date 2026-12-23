/-
Gluing of forms that are given near finitely many points of a manifold.
-/
import Canon.Lemmas.DeligneWeight.Forms.Open

/-!
# Gluing of forms

Forms that are given near finitely many points of a manifold are restrictions of one form on the
manifold.

## Main results

* `FurtherNotions.DeligneWeight.openForms.exists_eventuallyEq`: gluing of forms.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

namespace openForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] {k : ℕ}

/-- A form that is smooth near a point agrees near this point with a form on the manifold that
vanishes off a given neighbourhood. -/
theorem exists_eventuallyEq_of_mem_nhds {p : M} {N : Set M} (hN : N ∈ 𝓝 p)
    {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ} (ha : ∀ᶠ x in 𝓝 p, IsSmoothFormAt I a x) :
    ∃ b : openForms I (⊤ : Opens M), b ∈ ofDegree I ⊤ k ∧ (∀ᶠ x in 𝓝 p, b.1 k x = a x) ∧
      ∀ x ∉ N, b.1 k x = 0 := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.1
    (Filter.inter_mem hN ha)
  have hs (x : M) : IsSmoothFormAt I (fun x => f x • a x) x := by
    by_cases hxf : x ∈ tsupport f
    · exact (hf hxf).2.fun_smul f.contMDiff.contMDiffAt
    · refine IsSmoothFormAt.zero.congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxf] with z hz
      rw [hz]
      exact (zero_smul ℝ (a z)).symm
  let c : ∀ j : ℕ, (x : M) → TangentSpace I x [⋀^Fin j]→L[ℝ] ℂ :=
    Function.update 0 k fun x => f x • a x
  have hc : c k = fun x => f x • a x := Function.update_self _ _ _
  refine ⟨⟨c, fun j x => ⟨fun _ => ?_, fun hx => (hx trivial).elim⟩⟩,
    fun j hj => Function.update_of_ne (fun h => hj (by rw [h])) _ _, ?_, fun x hx => ?_⟩
  · rcases eq_or_ne j k with rfl | hj
    · rw [hc]
      exact hs x
    · rw [show c j = 0 from Function.update_of_ne hj _ _]
      exact .zero
  · filter_upwards [f.eventuallyEq_one] with x hx
    refine (congrFun hc x).trans ?_
    rw [hx]
    exact one_smul ℝ (a x)
  · refine (congrFun hc x).trans ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hf h).1]
    exact zero_smul ℝ (a x)

/-- **Gluing of forms**: forms that are given near finitely many points are restrictions of one form
on the manifold. -/
theorem exists_eventuallyEq {S : Set M} (hS : S.Finite)
    {a : M → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ}
    (ha : ∀ p ∈ S, ∀ᶠ x in 𝓝 p, IsSmoothFormAt I (a p) x) :
    ∃ b : openForms I (⊤ : Opens M), b ∈ ofDegree I ⊤ k ∧
      ∀ p ∈ S, ∀ᶠ x in 𝓝 p, b.1 k x = a p x := by
  obtain ⟨W, hW, hWS⟩ := hS.t2_separation
  have h (p : M) : ∃ b : openForms I (⊤ : Opens M), b ∈ ofDegree I ⊤ k ∧
      (p ∈ S → ∀ᶠ x in 𝓝 p, b.1 k x = a p x) ∧ ∀ x ∉ W p, b.1 k x = 0 := by
    by_cases hp : p ∈ S
    · obtain ⟨b, hb, h1, h2⟩ :=
        exists_eventuallyEq_of_mem_nhds ((hW p).2.mem_nhds (hW p).1) (ha p hp)
      exact ⟨b, hb, fun _ => h1, h2⟩
    · exact ⟨0, zero_mem _, fun h => (hp h).elim, fun _ _ => rfl⟩
  choose b hb h1 h2 using h
  refine ⟨∑ p ∈ hS.toFinset, b p, sum_mem fun p _ => hb p, fun p hp => ?_⟩
  filter_upwards [h1 p hp, (hW p).2.mem_nhds (hW p).1] with x hx hxW
  have h3 : (∑ q ∈ hS.toFinset, b q).1 k x = ∑ q ∈ hS.toFinset, (b q).1 k x := by
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  rw [h3, Finset.sum_eq_single p, hx]
  · intro q hq hqp
    exact h2 q x fun h => (hWS (hS.mem_toFinset.1 hq) hp hqp).le_bot ⟨h, hxW⟩
  · exact fun h => (h (hS.mem_toFinset.2 hp)).elim

end openForms

end FurtherNotions.DeligneWeight

end
