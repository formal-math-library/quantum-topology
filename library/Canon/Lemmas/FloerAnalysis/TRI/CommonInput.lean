/-
The inputs of breaking at finitely many vertices, with common constants.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Breaking
import Canon.Lemmas.FloerAnalysis.TRI.EndInput
import Canon.Lemmas.FloerAnalysis.TRI.VertexLimit

/-!
# Common constants

The inputs of breaking at the finitely many vertices of a polygon hold with one radius, one
quantum and one finite set of possible ends.

## Main results

* `FloerAnalysis.CornerBreaking.exists_common_input`: the common constants.
-/

open Set

namespace FloerAnalysis.CornerBreaking

/-- **Common constants.** -/
theorem exists_common_input {P : Type*} [MetricSpace P] {κ : Type*} [Fintype κ]
    {Line : κ → (ℝ → P) → Prop} {G : κ → Set P} {G' : Set P} (hG' : G'.Finite)
    (hsub : ∀ k, G k ⊆ G') {ε q : κ → ℝ} {γ : κ → ℕ → ℝ → P} {b : κ → ℕ → ℝ}
    {E : κ → ℕ → ℝ → ℝ} (hI : ∀ k, Input (Line k) (G k) (ε k) (q k) (γ k) (b k) (E k)) :
    ∃ ε' q', ∀ k, Input (Line k) G' ε' q' (γ k) (b k) (E k) := by
  classical
  have hmin : ∀ r : κ → ℝ, (∀ k, 0 < r k) → ∃ m > 0, ∀ k, m ≤ r k := fun r hr => by
    by_cases hne : (Finset.univ : Finset κ).Nonempty
    · exact ⟨Finset.univ.inf' hne r, (Finset.lt_inf'_iff hne).2 fun k _ => hr k,
        fun k => Finset.inf'_le r (Finset.mem_univ k)⟩
    · exact ⟨1, one_pos, fun k => absurd ⟨k, Finset.mem_univ k⟩ hne⟩
  obtain ⟨m, hm, hmε⟩ := hmin ε fun k => (hI k).pos_radius
  obtain ⟨q', hq', hq⟩ := hmin q fun k => (hI k).pos_quantum
  obtain ⟨ρ, hρ, hρm, hsep⟩ := exists_separation hG' hm
  have hsep' : ∀ g ∈ G', ∀ g' ∈ G', dist g g' ≤ ρ → g = g' :=
    fun g hg g' hg' h => hsep g hg g' hg' (by linarith)
  exact ⟨ρ, q', fun k => ((hI k).enlarge (hsub k) hρ (hρm.trans (hmε k)) hsep').mono hρ le_rfl hq'
    (hq k)⟩

end FloerAnalysis.CornerBreaking
