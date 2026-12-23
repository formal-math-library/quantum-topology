/-
Limits of combinations of fields along curves.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Limits of combinations

Where two vectors stay independent, combinations of them with positive first coefficient have
such combinations as limits, unless the limit falls on the line of the second vector.  The same
holds for fields along curves of a manifold.

## Main results

* `exists_eq_smul_add_of_tendsto`
* `Manifold.exists_eq_smul_add_of_continuousWithinAt`
-/

open Set Filter Function Bundle
open scoped Manifold Topology

noncomputable section

/-- Combinations with positive first coefficient pass to limits where the vectors are
independent. -/
theorem exists_eq_smul_add_of_tendsto {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {l : Filter ι} [l.NeBot] {P Q F : ι → V} {P₀ Q₀ F₀ : V}
    (hP : Tendsto P l (𝓝 P₀)) (hQ : Tendsto Q l (𝓝 Q₀)) (hF : Tendsto F l (𝓝 F₀))
    (hind : LinearIndependent ℝ ![P₀, Q₀]) (hindF : LinearIndependent ℝ ![Q₀, F₀])
    (hmem : ∀ᶠ i in l, ∃ β γ : ℝ, 0 < β ∧ F i = β • P i + γ • Q i) :
    ∃ β γ : ℝ, 0 < β ∧ F₀ = β • P₀ + γ • Q₀ := by
  classical
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℝ ![P₀, Q₀])
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hind))
  have hval : ∀ c : Fin 2 → ℝ, f (c 0 • P₀ + c 1 • Q₀) = c := fun c => by
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using LinearMap.congr_fun hf c
  let φ : V →L[ℝ] ℝ := ((LinearMap.proj 0).comp f).toContinuousLinearMap
  let ψ : V →L[ℝ] ℝ := ((LinearMap.proj 1).comp f).toContinuousLinearMap
  have h₁ : φ P₀ = 1 ∧ ψ P₀ = 0 := by
    have := hval ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero] at this
    exact ⟨congrFun this 0, congrFun this 1⟩
  have h₂ : φ Q₀ = 0 ∧ ψ Q₀ = 1 := by
    have := hval ![0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, zero_add] at this
    exact ⟨congrFun this 0, congrFun this 1⟩
  have key : ∀ g : V →L[ℝ] ℝ, ∀ {G : ι → V} {G₀ : V}, Tendsto G l (𝓝 G₀) →
      Tendsto (fun i => g (G i)) l (𝓝 (g G₀)) := fun g _ _ hG => (g.continuous.tendsto _).comp hG
  set δ : ι → ℝ := fun i => φ (P i) * ψ (Q i) - φ (Q i) * ψ (P i)
  have hδ : Tendsto δ l (𝓝 1) := by
    simpa [h₁, h₂] using ((key φ hP).mul (key ψ hQ)).sub ((key φ hQ).mul (key ψ hP))
  set a : ι → ℝ := fun i => (φ (F i) * ψ (Q i) - φ (Q i) * ψ (F i)) / δ i
  set c : ι → ℝ := fun i => (φ (P i) * ψ (F i) - φ (F i) * ψ (P i)) / δ i
  have ha : Tendsto a l (𝓝 (φ F₀)) := by
    simpa [h₁, h₂, a, Pi.div_def] using
      (((key φ hF).mul (key ψ hQ)).sub ((key φ hQ).mul (key ψ hF))).div hδ one_ne_zero
  have hc : Tendsto c l (𝓝 (ψ F₀)) := by
    simpa [h₁, h₂, c, Pi.div_def] using
      (((key φ hP).mul (key ψ hF)).sub ((key φ hF).mul (key ψ hP))).div hδ one_ne_zero
  have hev : ∀ᶠ i in l, 0 ≤ a i ∧ a i • P i + c i • Q i = F i := by
    filter_upwards [hmem, hδ.eventually (eventually_ne_nhds one_ne_zero)] with i ⟨β, γ, hβ, hi⟩ hδi
    have e₁ : a i = β := by
      simp only [a, hi, map_add, map_smul, smul_eq_mul]
      rw [div_eq_iff hδi]
      simp only [δ]
      ring
    have e₂ : c i = γ := by
      simp only [c, hi, map_add, map_smul, smul_eq_mul]
      rw [div_eq_iff hδi]
      simp only [δ]
      ring
    exact ⟨e₁ ▸ hβ.le, by rw [e₁, e₂, hi]⟩
  have hlim : φ F₀ • P₀ + ψ F₀ • Q₀ = F₀ :=
    tendsto_nhds_unique_of_eventuallyEq ((ha.smul hP).add (hc.smul hQ)) hF
      (hev.mono fun i h => h.2)
  refine ⟨φ F₀, ψ F₀, lt_of_le_of_ne (ge_of_tendsto ha (hev.mono fun i h => h.1)) fun h0 => ?_,
    hlim.symm⟩
  rw [← h0, zero_smul, zero_add] at hlim
  have h := LinearIndependent.pair_iff.1 hindF (-ψ F₀) 1 (by rw [one_smul, neg_smul, hlim]; simp)
  exact one_ne_zero h.2

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Positive combinations of fields along a curve pass to a limit parameter.** -/
theorem exists_eq_smul_add_of_continuousWithinAt {T : ℝ → M} {P Q F : ℝ → E} {S : Set ℝ} {l : ℝ}
    [(𝓝[S] l).NeBot]
    (hP : ContinuousWithinAt (fun t => (⟨T t, P t⟩ : TangentBundle I M)) S l)
    (hQ : ContinuousWithinAt (fun t => (⟨T t, Q t⟩ : TangentBundle I M)) S l)
    (hF : ContinuousWithinAt (fun t => (⟨T t, F t⟩ : TangentBundle I M)) S l)
    (hind : LinearIndependent ℝ ![P l, Q l]) (hindF : LinearIndependent ℝ ![Q l, F l])
    (hmem : ∀ᶠ t in 𝓝[S] l, ∃ β γ : ℝ, 0 < β ∧ F t = β • P t + γ • Q t) :
    ∃ β γ : ℝ, 0 < β ∧ F l = β • P l + γ • Q l := by
  set φ := trivializationAt E (TangentSpace I) (T l)
  have hbase : T l ∈ φ.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (T l)
  have hcoord : ∀ {R : ℝ → E},
      ContinuousWithinAt (fun t => (⟨T t, R t⟩ : TangentBundle I M)) S l →
      Tendsto (fun t => (φ (⟨T t, R t⟩ : TangentBundle I M)).2) (𝓝[S] l)
        (𝓝 (φ (⟨T l, R l⟩ : TangentBundle I M)).2) := fun hR =>
    ((φ.continuousOn.continuousAt (φ.open_source.mem_nhds
      (φ.mem_source.2 hbase))).snd).comp_continuousWithinAt hR
  let ψ : E ≃ₗ[ℝ] E := φ.linearEquivAt ℝ (T l) hbase
  have hind' : ∀ {a b : E}, LinearIndependent ℝ ![a, b] → LinearIndependent ℝ ![ψ a, ψ b] :=
    fun {a b} h => by
      rw [LinearIndependent.pair_iff] at h ⊢
      exact fun x y hxy => h x y (ψ.injective (by simpa using hxy))
  have hev : ∀ᶠ t in 𝓝[S] l, T t ∈ φ.baseSet :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt
      hP).eventually_mem (φ.open_baseSet.mem_nhds hbase)
  obtain ⟨β, γ, hβ, heq⟩ := exists_eq_smul_add_of_tendsto (hcoord hP) (hcoord hQ) (hcoord hF)
    (hind' hind) (hind' hindF) (by
      filter_upwards [hmem, hev] with t ⟨β, γ, hβ, ht⟩ htb
      have hlin := φ.linear ℝ htb
      exact ⟨β, γ, hβ, (congrArg (fun x => (φ (⟨T t, x⟩ : TangentBundle I M)).2) ht).trans
        ((hlin.map_add _ _).trans (congrArg₂ (· + ·) (hlin.map_smul _ _) (hlin.map_smul _ _)))⟩)
  exact ⟨β, γ, hβ, ψ.injective (heq.trans ((congrArg₂ (· + ·) (ψ.map_smul β _).symm
    (ψ.map_smul γ _).symm).trans (ψ.map_add _ _).symm))⟩

end Manifold

end
