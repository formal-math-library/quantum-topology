/-
Labels from functions that converge with the branches of a perturbation.
-/
import Canon.Lemmas.BareCurves.Exact.BranchLimits

/-!
# Labels from functions on the branches

## Main result

* `BareCurves.Family.IsLabelledBy.exists_labels`: functions that converge with the branches of a
  perturbation are labels.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number F}

/-- **Functions that converge with the branches** are labels. -/
theorem IsLabelledBy.exists_labels (hD : Λ.IsLabelledBy D) (hσ : ∀ t, (σ t).IsTamed (J t))
    {g : ℝ → ∀ u : BareMap L, Fin Λ.number → u.carrier → F'}
    (hg : ∀ t u k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, F') ∞ (g t u k))
    (h : ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier)
      (l : Ultrafilter (ℝ × Σ v : BareMap L, u.carrier → v.carrier)) (k k₀ : Fin Λ.number),
      ↑l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P → Λ.IsBranchLimit D l t P id (fun _ => k) k₀ →
        ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0,
          ∀ᶠ q : ℝ × Σ v : BareMap L, u.carrier → v.carrier in l, ∀ p ∉ O,
            ‖g q.1 q.2.1 k (q.2.2 p) - g t u k₀ p‖ ≤ ε) :
    ∃ D' : Labels σ J L Λ.number F', D'.label = g ∧ Λ.IsLabelledBy D' := by
  have h1 (t : ℝ) (u : BareMap L) (P : Finset u.carrier)
      (l : Ultrafilter (ℝ × Σ v : BareMap L, u.carrier → v.carrier))
      (hl : ↑l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P) := hD.exists_perm (hσ t) (b := id) hl
  refine ⟨⟨g, hg, fun t u P O hO hP ε hε => mem_iff_ultrafilter.2 fun l hl => ?_⟩, rfl,
    isLabelledBy_of_exists_perm fun t u P l hl => ?_⟩
  · obtain ⟨π, hπ⟩ := h1 t u P l hl
    exact (eventually_all.2 fun k => h t u P l _ _ hl (hπ k) O hO hP ε hε).mono fun q hq => ⟨π, hq⟩
  · obtain ⟨π, hπ⟩ := h1 t u P l hl
    exact ⟨π, fun k O hO hP K hK ε hε => ((h t u P l _ _ hl (hπ k) O hO hP ε hε).and
      (hπ k O hO hP K hK ε hε)).mono fun q hq p hp => ⟨hq.1 p hp, (hq.2 p hp).2⟩⟩

end BareCurves.Family
