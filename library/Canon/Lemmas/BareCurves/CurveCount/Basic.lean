/-
The difference between the parameter of a curve and the labels of a perturbation.
-/
import Canon.Lemmas.BareCurves.Labels
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Basic
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap

/-!
# Labels that do not depend on the point of the domain

Where the labels of a perturbation do not depend on the point of the domain, a map solves the
equation if it is holomorphic for the structure with one of its labels as the parameter.

## Main definitions

* `BareCurves.Labels.value`: the value of such a label.
* `BareCurves.labelDifference`: the difference between the parameter of a curve and its labels.

## Main results

* `BareCurves.Labels.eventually_exists_perm_value`: the values are continuous, up to order.
* `BareCurves.Labels.exists_value_eq`: isomorphic maps have the same values.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {N : ℕ}

namespace Labels

variable {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : Labels σ J L N F)

/-- The value of a label that does not depend on the point of the domain. -/
def value (t : T) (u : BareMap L) (k : Fin N) : F :=
  open Classical in if h : Nonempty u.carrier then D.label t u k h.some else 0

variable {D} {ρ : T → BareMap L → ℝ} (hρ : IsMapContinuous σ J L ρ)
  (hD : ∀ t u, 0 < ρ t u → ∀ k p q, D.label t u k p = D.label t u k q) {t : T} {u : BareMap L}
  (hu : 0 < ρ t u)

include hD hu in
omit hρ in
/-- The value is the label at each point. -/
theorem value_eq (k : Fin N) (p : u.carrier) : D.value t u k = D.label t u k p :=
  (dif_pos ⟨p⟩).trans (hD t u hu k _ p)

include hρ hD hu in
/-- The values depend continuously on the map, up to order. -/
theorem eventually_exists_perm_value [Nonempty u.carrier] (P : Finset u.carrier) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, 0 < ρ q.1 q.2.1 ∧
      ∃ π : Equiv.Perm (Fin N), ∀ k, ‖D.value q.1 q.2.1 (π k) - D.value t u k‖ ≤ ε := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ P := by
    have := u.neBot_punctured (Classical.arbitrary _)
    obtain ⟨p, -, hp⟩ := (infinite_of_mem_nhds (Classical.arbitrary u.carrier)
      univ_mem).exists_notMem_finset P
    exact ⟨p, hp⟩
  filter_upwards [(hρ t u P).eventually (lt_mem_nhds hu), D.continuity t u P {p}ᶜ
    isOpen_compl_singleton (fun q hq h => hp (h ▸ hq)) ε hε] with q hq ⟨π, hπ⟩
  refine ⟨hq, π, fun k => ?_⟩
  rw [value_eq hD hq _ (q.2.2 p), value_eq hD hu _ p]
  exact hπ k p (by simp)

include hρ hD hu in
/-- **Isomorphic maps** have the same values, up to order. -/
theorem exists_perm_value_eq [Nonempty u.carrier] {v : BareMap L} (h : u.IsIsomorphic v)
    (hv : IsNearlyHolomorphic (σ t) (J t) v) :
    ∃ π : Equiv.Perm (Fin N), ∀ k, D.value t v (π k) = D.value t u k := by
  obtain ⟨e, he, h⟩ := h
  have h1 : pure (t, (⟨v, e⟩ : Σ v : BareMap L, u.carrier → v.carrier)) ≤
      𝓝 t ×ˢ nearly (σ t) (J t) u ∅ := by
    rw [← prod_pure_pure]
    exact prod_mono (pure_le_nhds t) (le_inf (BareMap.pure_le_exactApproach he h ∅)
      (le_principal_iff.2 (mem_pure.2 hv)))
  obtain ⟨δ, hδ, h2⟩ := SignedZeros.exists_pos_forall_le
    (ε := fun q : {q : Fin N × Fin N // D.value t v q.1 ≠ D.value t u q.2} =>
      ‖D.value t v q.1.1 - D.value t u q.1.2‖) fun q => norm_pos_iff.2 (sub_ne_zero.2 q.2)
  obtain ⟨-, π, hπ⟩ := mem_pure.1 (h1 (eventually_exists_perm_value hρ hD hu ∅ (half_pos hδ)))
  exact ⟨π, fun k => by_contra fun hk => by linarith [hπ k, h2 ⟨(π k, k), hk⟩]⟩

include hρ hD hu in
/-- Isomorphic maps have the same values. -/
theorem exists_value_eq [Nonempty u.carrier] {v : BareMap L} (h : u.IsIsomorphic v)
    (hv : IsNearlyHolomorphic (σ t) (J t) v) (k : Fin N) : ∃ l, D.value t v k = D.value t u l := by
  obtain ⟨π, hπ⟩ := exists_perm_value_eq hρ hD hu h hv
  exact ⟨π.symm k, by rw [← hπ, π.apply_symm_apply]⟩

end Labels

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {m : ℕ} {𝓜 : Type}

/-- The curves `v x` have the parameters `c x`: their **difference** from the labels at the time
`t`. -/
def labelDifference (D : Labels σ J L N (Fin m → ℝ)) (c : 𝓜 → ℝ × (Fin m → ℝ))
    (v : 𝓜 → BareMap L) (t : ℝ) (x : 𝓜) (k : Fin N) : ℝ × (Fin m → ℝ) :=
  c x - (t, D.value t (v x) k)

end BareCurves
