/-
Near a bare map there are solutions only for branches near those that it solves.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Exact.SolvedLabels

/-!
# Branches with solutions near a bare map

## Main result

* `BareCurves.Family.IsGivenBy.eventually_isHolomorphic`
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ} {O : Set X} {N : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X} {D : Labels σ J (range i) Λ.number (Fin N → ℝ)}

/-- **Near a map** there are solutions only for branches near those that it solves. -/
theorem Family.IsGivenBy.eventually_isHolomorphic (h : Λ.IsGivenBy O ρ R W D)
    (hρ : IsMapContinuous σ J (range i) ρ) {t : T} (hi : (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hJ₀ : IsSmoothFamily J₀ t) (hσ : (σ t).IsTamed (J₀ t)) {u : BareMap (range i)}
    (hu : 0 < ρ t u) {k : Fin Λ.number}
    (hpos : ∀ p, ∀ v ≠ 0, 0 < (σ t).toFun (u.toFun p) ![v, Λ.branch t u k p (u.toFun p) v])
    (P : Finset u.carrier) : ∀ᶠ x in D.near t u k P,
      x.1.2.1.IsHolomorphic (Λ.branch x.1.1 x.1.2.1 x.2) → u.IsHolomorphic (Λ.branch t u k) := by
  obtain ⟨r, hr, hr'⟩ := h.exists_isUnit
  have h1 := D.eventually_isHolomorphic (u := u) (k := k) (e := 1) hi hJ₀ hσ
    h.isWindowed.isTemplate (fun p y => (hr' t u k p _ (by simpa using hr.le)).2 y)
    (fun p v hv => by
      rw [one_mul, ← h.branch_eq t u hu]
      exact hpos p v hv) (P := P) (by
      filter_upwards [tendsto_fst.eventually (closedBall_mem_nhds 1 (mul_pos hr hr))]
        with x hx p y
      refine (hr' x.2.1.1 x.2.1.2.1 x.2.2 p _ ?_).2 y
      have h2 := (hr' x.2.1.1 x.2.1.2.1 x.2.2 p (D.label x.2.1.1 x.2.1.2.1 x.2.2 p)
        (by simpa using hr.le)).1
      rw [dist_eq_norm] at hx
      rw [← sub_one_mul]
      refine (norm_mul_le _ _).trans
        ((mul_le_mul hx h2 (norm_nonneg _) (by positivity)).trans_eq ?_)
      field_simp)
  have h2 := h1.filter_mono (prod_mono (pure_le_nhds 1) le_rfl)
  rw [pure_prod, eventually_map] at h2
  have h3 : ∀ᶠ x in D.near t u k P, 0 < ρ x.1.1 x.1.2.1 :=
    (tendsto_fst.mono_left inf_le_left).eventually ((hρ t u P).eventually (lt_mem_nhds hu))
  filter_upwards [h2, h3] with x hx hx' hxk
  simp only [one_mul] at hx
  rw [show Λ.branch t u k = fun p => movedField R (J₀ t) (D.label t u k p) from
    funext fun p => h.branch_eq t u hu k p]
  refine hx ?_
  rwa [show Λ.branch x.1.1 x.1.2.1 x.2 = fun p => movedField R (J₀ x.1.1) (D.label _ _ _ p) from
    funext fun p => h.branch_eq _ _ hx' _ p] at hxk

end BareCurves
