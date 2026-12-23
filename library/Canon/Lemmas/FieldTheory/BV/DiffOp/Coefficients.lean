/-
Differential operators on a manifold as combinations of partial derivatives in charts.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.PartialForm

/-!
# Differential operators in charts

A differential operator on a manifold may be defined by its iterated commutators with functions or
by its form in charts.  The two definitions agree.

## Main results

* `BVTheory.isDiffOpOfOrder_iff_exists_coefficients`: an operator has order at most `r` if and only
  if near every point it is a combination, with smooth coefficients, of the partial derivatives of
  order at most `r` in the chart at this point.
-/

open scoped Manifold ContDiff Topology
open Set Filter EllipticTorus DifferentialOperator

noncomputable section

namespace BVTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The partial derivative `∂^α u / ∂x^α` at `x`, in the coordinates of the chart at `x₀`. -/
def chartPartial (x₀ : M) (α : Fin n → ℕ) (u : M → V) (x : M) : V :=
  multiPartial α
    (fun z => u ((extChartAt (𝓡 n) x₀).symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)))
    (EuclideanSpace.equiv (Fin n) ℝ (extChartAt (𝓡 n) x₀ x))

/-- Near the centre of the chart the derivatives may be taken along a map that inverts the chart. -/
theorem eventually_chartPartial_eq {x₀ : M} {ρ : (Fin n → ℝ) → M}
    (hρ : ∀ᶠ z in 𝓝 (EuclideanSpace.equiv (Fin n) ℝ (extChartAt (𝓡 n) x₀ x₀)),
      ρ z = (extChartAt (𝓡 n) x₀).symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)) :
    ∀ᶠ x in 𝓝 x₀, ∀ (α : Fin n → ℕ) (u : M → V), chartPartial x₀ α u x =
      multiPartial α (u ∘ ρ) (EuclideanSpace.equiv (Fin n) ℝ (extChartAt (𝓡 n) x₀ x)) := by
  filter_upwards [((EuclideanSpace.equiv (Fin n) ℝ).continuous.continuousAt.comp
    (continuousAt_extChartAt (I := 𝓡 n) x₀)).eventually hρ.eventually_nhds] with x hx α u
  exact multiPartial_eq_of_eventuallyEq α (hx.mono fun z hz => congrArg u hz.symm)

/-- Two operators that correspond at a point along a smooth map have commutators that correspond at
this point. -/
theorem iteratedCommutator_comp {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {A : (M → V) → M → W} {B : (N → V) → N → W}
    {ρ : N → M} {y₀ : N} (h : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ u → A u (ρ y₀) = B (u ∘ ρ) y₀)
    {fs : List (M → ℝ)} (hf : ∀ f ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {u : M → V}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ u) :
    iteratedCommutator fs A u (ρ y₀) = iteratedCommutator (fs.map (· ∘ ρ)) B (u ∘ ρ) y₀ := by
  induction fs generalizing u with
  | nil => exact h u hu
  | cons f fs ih =>
    have ih' := fun {u} => ih (u := u) fun g hg => hf g (List.mem_cons_of_mem _ hg)
    change iteratedCommutator fs A (f • u) (ρ y₀) - f (ρ y₀) • iteratedCommutator fs A u (ρ y₀) = _
    rw [ih' hu, ih' ((hf f List.mem_cons_self).smul hu)]
    rfl

/-- **Differential operators are combinations of partial derivatives in charts.**  An operator has
order at most `r`, defined by commutators with functions, if and only if near every point `x₀` it is
of the form `u ↦ ∑ a_α ∂^α u / ∂x^α`, the sum taken over `|α| ≤ r`, with smooth coefficients `a_α`
and the coordinates `x` of the chart at `x₀`. -/
theorem isDiffOpOfOrder_iff_exists_coefficients [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [FiniteDimensional ℝ V] {r : ℕ} {A : (M → V) → M → W} :
    IsDiffOpOfOrder (𝓡 n) r A ↔
      ∀ x₀ : M, ∃ a : (Fin n → ℕ) → M → V →L[ℝ] W,
        (∀ α, ContMDiffAt (𝓡 n) 𝓘(ℝ, V →L[ℝ] W) ∞ (a α) x₀) ∧
        ∀ᶠ x in 𝓝 x₀, ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ u →
          A u x = ∑ α ∈ multiIndices (Fin n) r, a α x (chartPartial x₀ α u x) := by
  let L := EuclideanSpace.equiv (Fin n) ℝ
  constructor
  · intro h x₀
    obtain ⟨ρ, hρ, hρe⟩ := exists_smooth_chart_symm (IX := 𝓡 n) x₀ L
    obtain ⟨a, O, hO, hx₀, hOs, ha, hform⟩ := h.exists_chart_form hρ hρe
    refine ⟨fun α x => if α ∈ multiIndices (Fin n) r then a α (L (extChartAt (𝓡 n) x₀ x)) else 0,
      fun α => ?_, ?_⟩
    · by_cases hα : α ∈ multiIndices (Fin n) r
      · simpa only [if_pos hα] using ha α hα x₀ hx₀
      · simpa only [if_neg hα] using contMDiffAt_const
    · filter_upwards [eventually_chartPartial_eq (V := V) hρe, hO.mem_nhds hx₀] with x hx hxO u hu
      rw [hform u hu x hxO]
      exact Finset.sum_congr rfl fun α hα => by rw [if_pos hα, hx]
  · intro h
    have key : ∀ x₀ : M, ∃ (ρ : EuclideanSpace ℝ (Fin n) → M) (y₀ : EuclideanSpace ℝ (Fin n))
        (B : (EuclideanSpace ℝ (Fin n) → V) → EuclideanSpace ℝ (Fin n) → W),
        ContMDiff (𝓡 n) (𝓡 n) ∞ ρ ∧ ρ y₀ = x₀ ∧ IsDiffOpOfOrder (𝓡 n) r B ∧
          ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ u → A u (ρ y₀) = B (u ∘ ρ) y₀ := fun x₀ => by
      obtain ⟨a, -, hform⟩ := h x₀
      obtain ⟨ρ, hρ, hρe⟩ := exists_smooth_chart_symm (IX := 𝓡 n) x₀ L
      have hx₀ : ρ (L (extChartAt (𝓡 n) x₀ x₀)) = x₀ := by
        rw [hρe.self_of_nhds, L.symm_apply_apply, extChartAt_to_inv]
      refine ⟨ρ ∘ L, extChartAt (𝓡 n) x₀ x₀, fun g y => ∑ α ∈ multiIndices (Fin n) r,
        a α x₀ (multiPartial α (g ∘ L.symm) (L y)), hρ.comp L.contDiff.contMDiff, hx₀,
        isDiffOpOfOrder_of_form (a := fun α _ => a α x₀) (fun _ _ => contDiff_const)
          fun _ _ _ => rfl, fun u hu => ?_⟩
      rw [Function.comp_apply, hx₀, hform.self_of_nhds u hu]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [(eventually_chartPartial_eq (V := V) hρe).self_of_nhds]
      simp [Function.comp_def]
      rfl
    refine ⟨fun u hu x₀ => ?_, fun u v hu hv => funext fun x₀ => ?_,
      fun c u hu => funext fun x₀ => ?_, fun fs hlen hf u hu => funext fun x₀ => ?_⟩
    · obtain ⟨a, ha, hform⟩ := h x₀
      obtain ⟨ρ, hρ, hρe⟩ := exists_smooth_chart_symm (IX := 𝓡 n) x₀ L
      have e : A u =ᶠ[𝓝 x₀] fun x => ∑ α ∈ multiIndices (Fin n) r, a α x
          (multiPartial α (u ∘ ρ) (L (extChartAt (𝓡 n) x₀ x))) := by
        filter_upwards [hform, eventually_chartPartial_eq (V := V) hρe] with x hx hx'
        rw [hx u hu]
        exact Finset.sum_congr rfl fun α _ => by rw [hx']
      refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_finsetSum fun α _ =>
        (ha α).clm_apply ?_) e
      exact (contDiff_multiPartial α (contMDiff_iff_contDiff.1 (hu.comp hρ))).contMDiff.contMDiffAt
        |>.comp x₀ (L.contDiff.contMDiff.contMDiffAt.comp x₀ contMDiffAt_extChartAt)
    · obtain ⟨ρ, y₀, B, hρ, rfl, hB, hAB⟩ := key x₀
      rw [Pi.add_apply, hAB _ (hu.add hv), hAB u hu, hAB v hv]
      exact congrFun (hB.map_add _ _ (hu.comp hρ) (hv.comp hρ)) y₀
    · obtain ⟨ρ, y₀, B, hρ, rfl, hB, hAB⟩ := key x₀
      have hcu : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (c • u) :=
        (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hu
      rw [Pi.smul_apply, hAB _ hcu, hAB u hu]
      exact congrFun (hB.map_smul c _ (hu.comp hρ)) y₀
    · obtain ⟨ρ, y₀, B, hρ, rfl, hB, hAB⟩ := key x₀
      rw [iteratedCommutator_comp hAB hf hu, hB.iteratedCommutator_eq_zero _ (by simpa using hlen)
        (fun g hg => ?_) _ (hu.comp hρ)]
      · rfl
      · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
        exact (hf f hf').comp hρ

end BVTheory

end
