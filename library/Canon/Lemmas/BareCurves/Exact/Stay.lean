/-
Curves for structures near those of a family of perturbations are near its solutions.
-/
import Canon.Lemmas.BareCurves.Exact.SolutionLimits

/-!
# Curves for structures near a family of perturbations

If the curves for structures near `J` have limits, then those for structures near the branches of a
family of perturbations are near the solutions of the family.

## Main results

* `BareCurves.HasCurveLimits.exists_forall_mem`
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ : ℝ}

/-- **The curves for structures near those of a branch** are near the solutions.  The set `𝒢` of
maps may depend on the distance `δ` of the structures. -/
theorem HasCurveLimits.exists_forall_mem (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) {Λ : Family σ J J₀ (range i)}
    {𝒢 : ℝ → Set (T × BareMap (range i))}
    (h𝒢 : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, ∀ P,
      ∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ (𝓝 t ×ˢ nearly (σ t) (J t) u P),
        m ≤ eulerCharacteristic x.2.2.1.carrier →
          eulerCharacteristic x.2.2.1.carrier ≤ eulerCharacteristic u.carrier →
            (x.2.1, x.2.2.1) ∈ 𝒢 x.1) :
    ∃ δ > 0, ∀ t u J' k, IsCurveWithin σ J 𝒜 m A ε₁ t u J' →
      (∀ p x, IsWithin (σ t) (J t) δ x (J' p x) (Λ.branch t u k p x)) → (t, u) ∈ 𝒢 δ := by
  by_contra! h₀
  choose s v J' k hv hJ' hs using fun n : ULift.{1} ℕ =>
    h₀ (1 / (n.down + 1)) Nat.one_div_pos_of_nat
  have h₁ : Tendsto (fun n : ULift.{1} ℕ => 1 / ((n.down : ℝ) + 1))
      ((hyperfilter ℕ).map ULift.up : Ultrafilter _) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_map'_iff.2 (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
      Nat.hyperfilter_le_atTop), .of_forall fun _ => mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  obtain ⟨t, ht, u, hu, P, l, hl, hq⟩ := hlim.exists_mem_solutions h Λ
    ((hyperfilter ℕ).map ULift.up) s v J' k (.of_forall hv) fun δ hδ => by
      filter_upwards [h₁.eventually (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hδ))] with n hn p x
      exact isWithin_mono (h.isTamed _) Nat.one_div_pos_of_nat.le hn (hJ' n p x)
  have h₂ : Tendsto (fun q : Σ k, u.carrier → (v k).carrier => 1 / ((q.1.down : ℝ) + 1)) l
      (𝓝[>] 0) := by
    rw [← hl] at h₁
    exact h₁.comp tendsto_map
  obtain ⟨q, h₃, h₄⟩ := (((h₂.prodMk hq).eventually (h𝒢 t ht u hu P)).and
    (hq.eventually (hlim.eulerCharacteristic_le t ht u P))).exists
  exact hs q.1 (h₃ (hv q.1).le_eulerCharacteristic (h₄ _ (hv q.1)))

end BareCurves
