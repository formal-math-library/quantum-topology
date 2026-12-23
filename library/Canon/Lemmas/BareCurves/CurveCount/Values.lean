/-
The values of labels near a bare map.
-/
import Canon.Lemmas.BareCurves.CurveCount.Basic

/-!
# The values of labels near a bare map

## Main definitions

* `BareCurves.Labels.map`: the composites of labels with a linear map.

## Main results

* `BareCurves.Labels.eventually_forall_value`: what holds near the values of the labels of a map
  holds for those of nearby maps.
* `BareCurves.Labels.exists_le_iSup`: limits of labels.
-/

open Filter Function Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Labels

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {N : ℕ} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Map

variable {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X}
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The composites of labels with a linear map. -/
def map (D : Labels σ J L N F) (φ : F →L[ℝ] F') : Labels σ J L N F' where
  label t u k p := φ (D.label t u k p)
  contMDiff t u k := φ.contDiff.contMDiff.comp (D.contMDiff t u k)
  continuity t u P O hO hP ε hε := by
    filter_upwards [D.continuity t u P O hO hP (ε / (‖φ‖ + 1)) (by positivity)] with q ⟨π, hπ⟩
    refine ⟨π, fun k p hp => ?_⟩
    rw [← map_sub]
    refine (φ.le_opNorm_of_le (hπ k p hp)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg φ]

theorem value_map (D : Labels σ J L N F) (φ : F →L[ℝ] F') (t : T) (u : BareMap L) (k : Fin N) :
    (D.map φ).value t u k = φ (D.value t u k) := by
  unfold value
  split_ifs
  · rfl
  · exact (map_zero φ).symm

end Map

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {D : Labels σ J L N F}
  {ρ : ℝ → BareMap L → ℝ}

/-- What holds near the values of the labels of a map holds for the labels of nearby maps. -/
theorem eventually_forall_value (hρ : IsMapContinuous σ J L ρ)
    (hD : ∀ t u, 0 < ρ t u → ∀ k p q, D.label t u k p = D.label t u k q) {t : ℝ} {u : BareMap L}
    (hu : 0 < ρ t u) [Nonempty u.carrier] {P : Finset u.carrier} {p : (ℝ × F) × BareMap L → Prop}
    (h : ∀ k, ∀ᶠ y in 𝓝 (t, D.value t u k) ×ˢ nearly (σ t) (J t) u P, p (y.1, y.2.1)) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ k, p ((q.1, D.value q.1 q.2.1 k), q.2.1) := by
  have h1 (k) : ∃ r > 0, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ e,
      ‖e - D.value t u k‖ < r → p ((q.1, e), q.2.1) := by
    obtain ⟨s₁, hs₁, s₂, hs₂, hs⟩ := mem_prod_iff.1 (h k)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hs₁
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨r, hr, mem_of_superset (prod_mem_prod hU hs₂) fun q hq e he =>
      hs (a := ((q.1, e), q.2)) ⟨hUV ⟨hq.1, hrV (mem_ball_iff_norm.2 he)⟩, hq.2⟩⟩
  choose r hr h1 using h1
  obtain ⟨δ, hδ, hδr⟩ := exists_pos_forall_le hr
  filter_upwards [eventually_exists_perm_value hρ hD hu P (half_pos hδ), eventually_all.2 h1]
    with q ⟨_, π, hπ⟩ hq k
  have h2 := hπ (π.symm k)
  rw [π.apply_symm_apply] at h2
  exact hq _ _ (h2.trans_lt ((half_lt_self hδ).trans_le (hδr _)))

/-- Labels of the maps of a compact set tend to labels of the limit. -/
theorem exists_le_iSup (hρ : IsMapContinuous σ J L ρ)
    (hD : ∀ t u, 0 < ρ t u → ∀ k p q, D.label t u k p = D.label t u k q)
    {Q : Set (ℝ × BareMap L)} (hQ : ∀ l : Ultrafilter (ℝ × BareMap L), Q ∈ l →
      ∃ q ∈ Q, ↑l ≤ nearbyAt σ J q.1 q.2)
    (hQρ : ∀ q ∈ Q, Nonempty q.2.carrier ∧ 0 < ρ q.1 q.2)
    {l : Ultrafilter ((ℝ × F) × BareMap L)}
    (hl : ∀ᶠ x : (ℝ × F) × BareMap L in l,
      (x.1.1, x.2) ∈ Q ∧ ∃ k, x.1.2 = D.value x.1.1 x.2 k) :
    ∃ q ∈ Q, ∃ k, ↑l ≤ ⨆ P : Finset q.2.carrier,
      (𝓝 (q.1, D.value q.1 q.2 k) ×ˢ nearly (σ q.1) (J q.1) q.2 P).map fun x => (x.1, x.2.1) := by
  obtain ⟨⟨t, u⟩, hq, hlq⟩ := hQ (l.map fun x => (x.1.1, x.2)) (hl.mono fun x hx => hx.1)
  obtain ⟨_, hu⟩ := hQρ _ hq
  by_contra! h
  choose A hA hAl using fun k => Filter.not_le.1 (h _ hq k)
  have h1 : {q : ℝ × BareMap L | ∀ k, ∃ j, ((q.1, D.value q.1 q.2 k), q.2) ∈ A j} ∈
      nearbyAt σ J t u := mem_iSup.2 fun P => mem_map.2 (eventually_forall_value hρ hD hu
    (p := fun x => ∃ j, x ∈ A j) fun k => mem_of_superset (mem_map.1 (mem_iSup.1 (hA k) P))
      fun x hx => ⟨k, hx⟩)
  have h2 : ∀ᶠ x in (l : Filter ((ℝ × F) × BareMap L)), ∃ j, x ∈ A j := by
    filter_upwards [hl, hlq h1] with x ⟨_, k, hk⟩ hx
    have h3 := hx k
    rwa [← hk] at h3
  obtain ⟨k, hk⟩ := Ultrafilter.eventually_exists_iff.1 h2
  exact hAl k hk

end BareCurves.Labels
