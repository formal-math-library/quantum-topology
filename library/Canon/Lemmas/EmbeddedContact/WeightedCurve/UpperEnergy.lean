/-
The energies of thick forms are bounded by the action at the upper end.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BrokenForms
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Energies below the upper end

We consider closed two-forms on the product of the line with a contact manifold that are thick
curves wherever their energy is bounded. If the energies far up are at most the action of an orbit
set, so are all energies, up to a small number.

## Main result

* `EmbeddedContact.eventually_forall_slabEnergy_le`
-/

open Filter Manifold Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
  {τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {he : IsLocalFrameOn (𝓡 3) Space ∞ e univ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The energies of thick forms** are at most the action of the orbits at the upper end, up to a
small number. -/
theorem eventually_forall_slabEnergy_le (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    (hα : IsContactForm o α) (hX : IsTamedStructure α X) (hc : ∀ n, IsDiscCount (Z n) (c n))
    (hτ : ∀ n, IsCountingForm (Z n) (c n) (τ n)) {L : ℝ} (hn : IsNondegenerateBelow α L)
    (hthick : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ) (B : ℝ), StrictMono φ →
      (∀ n, |slabEnergy e α (τ (φ n)) (a n)| ≤ B) → ∀ x, IsThickFormAt X (Z ∘ φ) (τ ∘ φ) a x)
    {p : Set M →₀ ℕ} (hL : action α p < L)
    (hp : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᶠ t in atTop, slabEnergy e α (τ n) t ≤ action α p + δ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t, slabEnergy e α (τ n) t ≤ action α p + ε := by
  obtain ⟨Λ, ⟨h1, h2⟩, h3⟩ := (Ioo_infinite (show action α p < min (action α p + ε)
    ((action α p + L) / 2) from lt_min (lt_add_of_pos_right _ hε)
        (left_lt_add_div_two.2 hL))).exists_notMem_finite
      ((hn.finite_setOf_action_le hα (show (action α p + L) / 2 < L from add_div_two_lt_right.2
          hL)).image (action α))
  have hΛ : Λ ∉ {C | ∃ q, IsOrbitSet α q ∧ action α q = C} := fun ⟨q, hq, h⟩ =>
    h3 ⟨q, ⟨hq, h.trans_le (h2.le.trans (min_le_right _ _))⟩, h⟩
  have hlim (φ : ℕ → ℕ) (a : ℕ → ℝ) (hφ : StrictMono φ)
      (h : ∃ B, ∀ n, |slabEnergy e α (τ (φ n)) (a n)| ≤ B) :=
    exists_limit_slabEnergy ho hα hX (fun n => hc (φ n)) (fun n => hτ (φ n))
      (hthick φ a h.choose hφ h.choose_spec)
  obtain ⟨R, δ, hR, hδ, h4⟩ := exists_le_abs_sub (f := fun n => slabEnergy e α (τ n)) hlim hΛ
  have hδ' : 0 < (Λ - action α p) / 2 := div_pos (sub_pos.2 h1) zero_lt_two
  have h5 := not_frequently_le_sub (f := fun n => slabEnergy e α (τ n)) hlim (Λ := Λ) (D := 2 * R)
    (lt_min hδ hδ')
  rw [not_frequently] at h5
  filter_upwards [h4, h5, hp _ hδ'] with n hn4 hn5 hn6 t
  by_contra! h6
  obtain ⟨t', h7, h8⟩ := ((eventually_ge_atTop t).and hn6).exists
  exact hn5 (exists_le_sub_of_fall ((hτ n).continuous_slabEnergy he hα.1) h7
    (h2.le.trans ((min_le_left _ _).trans h6.le)) (by linarith) hδ' hδ hn4)

end EmbeddedContact
