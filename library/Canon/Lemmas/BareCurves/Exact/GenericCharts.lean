/-
Lemmas only: curves of charts of solutions in general position.
-/
import Canon.Lemmas.BareCurves.Exact.AlmostAll
import Canon.Lemmas.BareCurves.Exact.ChartCurves

/-!
# Charts of solutions in general position

Let the coefficients of the curves of a chart of solutions be given by a function `f` of maps, up to
a constant `τ`.  For almost all `τ` the solutions are in general position, and then they are those
curves at which the equations for the coefficients are regular.

## Main definition

* `BareCurves.SolutionChart.IsGeneric`: curves in general position.

## Main results

* `BareCurves.SolutionChart.ae_isGeneric`: all solutions are in general position for almost all
  constants.
* `BareCurves.SolutionChart.reindex`: charts for the same branches in another order.
* `BareCurves.SolutionChart.hasFDerivWithinAt_coeff_sub`: the equations for the coefficients.
-/

open Filter Function Manifold MeasureTheory Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {N n : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {R : Fin N → EndoField E X} {a : Labels σ J (range i) n (Fin N → ℝ)} {k : ℕ}

/-- The curve `z` of a chart, whose coefficients are `f z - τ`, is **in general position**: it has
no defects of the kind that is to be removed.  If these are the nodes, and there is no other
parameter, it has none, and the equations for the coefficients are regular; if there is one
parameter, they are regular at the curves with nodes, which come apart.  The other coefficients are
locally zero. -/
structure SolutionChart.IsGeneric (α : SolutionChart i R J₀ a k)
    (f : (Fin α.d → ℝ) → Fin N → ℝ) (z : Fin α.d → ℝ) (τ : Fin N → ℝ) : Prop where
  defects_eq_empty : k < 6 → defects (E := E) i (α.v z).toFun k = ∅
  nodes_eq_empty : finrank ℝ T = 0 → k = 6 → nodes i (α.v z).toFun = ∅ ∧
    (∀ j ∉ range α.β, f z j ≠ τ j) ∧ ∃ B : (Fin α.d → ℝ) ≃L[ℝ] (Fin α.m → ℝ),
      HasFDerivAt (fun z => (α.coeff z - f z) ∘ α.β) (B : (Fin α.d → ℝ) →L[ℝ] Fin α.m → ℝ) z
  isMovingNode : finrank ℝ T = 1 → k = 6 → (nodes i (α.v z).toFun).Nonempty →
    (∀ j ∉ range α.β, f z j ≠ τ j) ∧ ∃ B : (Fin α.d → ℝ) →L[ℝ] (Fin α.m → ℝ), Surjective B ∧
      HasFDerivWithinAt (fun z => (α.coeff z - f z) ∘ α.β) B
        {z | (nodes i (α.v z).toFun).Nonempty} z ∧
      ∀ b ≠ 0, B b = 0 → IsMovingNode i (fun p => (α.v z).toFun (α.θ z p))
        (familyVelocity E (fun z p => (α.v z).toFun (α.θ z p)) z b)

/-- **The solutions on a chart are in general position** for almost all thresholds. -/
theorem SolutionChart.ae_isGeneric [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M]
    (hT : finrank ℝ T ≤ 1) (α : SolutionChart i R J₀ a k) {s : ℝ} (hs : s ≤ α.r)
    {f : (Fin α.d → ℝ) → Fin N → ℝ} (hf : LocallyLipschitzOn (ball 0 s) f) :
    ∀ᵐ τ : Fin N → ℝ, ∀ z ∈ ball 0 s, (∀ j ∈ range α.β, α.coeff z j = f z j - τ j) →
      α.IsGeneric f z τ := by
  filter_upwards [Filter.eventually_all.2 fun hk => α.ae_defects_eq_empty hs hf hT hk,
    Filter.eventually_all.2 fun h0 => Filter.eventually_all.2 (α.ae_nodes_eq_empty hs hf h0),
    Filter.eventually_all.2 fun h0 => Filter.eventually_all.2 (α.ae_isMovingNode hs hf h0)] with
    τ h1 h2 h3 z hz h
  exact ⟨fun hk => h1 hk z hz h, fun h0 hk => h2 h0 hk z hz h, fun h0 hk => h3 h0 hk z hz h⟩

section Reindex

variable {n' : ℕ} {a' : Labels σ J (range i) n' (Fin N → ℝ)} (e : Fin n' ≃ Fin n)
  (ha : ∀ t u l p, a'.label t u l p = a.label t u (e l) p)

/-- **Charts for the same branches in another order.** -/
def SolutionChart.reindex (α : SolutionChart i R J₀ a k) : SolutionChart i R J₀ a' k :=
  { α with
    l := e.symm α.l
    isChart := by
      rw [show a'.label α.t α.u (e.symm α.l) = a.label α.t α.u α.l from
        funext fun p => by rw [ha, e.apply_symm_apply]]
      exact α.isChart }

variable {α : SolutionChart i R J₀ a k} {z : Fin α.d → ℝ}

/-- The solutions on a chart are those on the chart with the branches in another order. -/
theorem SolutionChart.IsCurve.reindex {t : T} {v : BareMap (range i)} {l : Fin n'}
    (h : α.IsCurve z t v (e l)) : (α.reindex e ha).IsCurve z t v l := by
  obtain ⟨rfl, g, hg, hgv, h⟩ := h
  have h1 (p) : a'.label α.t α.u (e.symm α.l) p = a.label α.t α.u α.l p := by
    rw [ha, e.apply_symm_apply]
  exact ⟨rfl, g, hg, hgv, fun j hj p hp => (congrFun (ha _ _ _ _) j).trans
    ((h j hj p hp).trans (congrFun (h1 p) j).symm)⟩

/-- Curves in general position remain so with the branches in another order. -/
theorem SolutionChart.IsGeneric.reindex {f : (Fin α.d → ℝ) → Fin N → ℝ} {τ : Fin N → ℝ}
    (h : α.IsGeneric f z τ) : (α.reindex e ha).IsGeneric f z τ :=
  ⟨h.1, h.2, h.3⟩

end Reindex

section Coefficients

variable {α : SolutionChart i R J₀ a k} {z : Fin α.d → ℝ} {κ f : T → BareMap (range i) → Fin N → ℝ}
  {ρ : T → BareMap (range i) → ℝ} {c : ℝ} {τ : Fin N → ℝ}

/-- **The equations for the coefficients** of the curves of a chart: if the coefficients are `f - τ`
where this is positive, their equations have the same derivative as those for `f`. -/
theorem SolutionChart.hasFDerivWithinAt_coeff_sub (hz : z ∈ ball 0 α.r)
    (hv : ∀ᶠ z' in 𝓝 z, IsNearlyHolomorphic (σ (α.t + (α.y z).1)) (J (α.t + (α.y z).1)) (α.v z'))
    (hf : IsMapContinuous σ J (range i) f) (hρ : IsMapContinuous σ J (range i) ρ)
    (hκ : ∀ t u, c ≤ ρ t u → ∀ j, κ t u j = max 0 (f t u j - τ j))
    (hc : c < ρ (α.t + (α.y z).1) (α.v z))
    (hβ : ∀ j ∈ range α.β, κ (α.t + (α.y z).1) (α.v z) j ≠ 0) {S : Set (Fin α.d → ℝ)}
    {B : (Fin α.d → ℝ) →L[ℝ] (Fin α.m → ℝ)}
    (hB : HasFDerivWithinAt (fun z => (α.coeff z - f (α.t + (α.y z).1) (α.v z)) ∘ α.β) B S z) :
    HasFDerivWithinAt (fun z => (α.coeff z - κ (α.t + (α.y z).1) (α.v z)) ∘ α.β) B S z := by
  have h1 : ∀ᶠ z' in 𝓝 z, (α.coeff z' - κ (α.t + (α.y z').1) (α.v z')) ∘ α.β =
      (α.coeff z' - f (α.t + (α.y z').1) (α.v z')) ∘ α.β + τ ∘ α.β := by
    have h2 (j : Fin α.m) : τ (α.β j) < f (α.t + (α.y z).1) (α.v z) (α.β j) := by
      by_contra! h3
      refine hβ _ ⟨j, rfl⟩ ?_
      rw [hκ _ _ hc.le, max_eq_left (sub_nonpos.2 h3)]
    have h4 : ∀ᶠ z' in 𝓝 z, ∀ j, τ (α.β j) < f (α.t + (α.y z').1) (α.v z') (α.β j) :=
      eventually_all.2 fun j => ((tendsto_pi_nhds.1 (hf.continuousAt_chart α.isChart hz hv)
        (α.β j)).eventually (lt_mem_nhds (h2 j)))
    filter_upwards [h4, (hρ.continuousAt_chart α.isChart hz hv).eventually (lt_mem_nhds hc)] with
      z' h4 h5
    refine funext fun j => ?_
    simp only [comp_apply, Pi.sub_apply, Pi.add_apply]
    rw [hκ _ _ h5.le, max_eq_right (sub_pos.2 (h4 j)).le, sub_sub_eq_add_sub, add_sub_right_comm]
  exact (hB.add_const _).congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds h1) h1.self_of_nhds

end Coefficients

end BareCurves
