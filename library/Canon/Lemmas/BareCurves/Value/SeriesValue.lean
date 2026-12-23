/-
Lemmas only: values of curves that are Laurent series are unique and linear.
-/
import Canon.Lemmas.BareCurves.Value.OpenSets
import Canon.Lemmas.BareCurves.Value.Series

/-!
# Series as values of curves

## Main results

* `BareCurves.IsSeriesValueIn.unique`: a function of curves has at most one series as its value.
* `BareCurves.IsSeriesValueIn.add`, `BareCurves.IsSeriesValueIn.const_mul`: the value is linear over
  the Laurent series.
-/

open Filter Manifold Set SkeinCount
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

/-- Series that agree up to each order are equal. -/
theorem eq_of_forall_mkQ_seriesTail {x y : ℚ⸨X⸩}
    (h : ∀ m, (seriesTail m).mkQ x = (seriesTail m).mkQ y) : x = y :=
  HahnSeries.ext (funext fun j => sub_eq_zero.1
    ((Submodule.Quotient.eq _).1 (h (j + 1)) j (lt_add_one j)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {i : M → X} {U : Set X} {a : ℝ} {F G : BareMap (range i) → ℚ⸨X⸩} {x y : ℚ⸨X⸩}

/-- **The value is unique.** -/
theorem IsSeriesValueIn.unique [FiniteDimensional ℝ E]
    (h : IsAdmissiblePath closes σ (fun _ => J) i) (hU : IsOpen U)
    (hx : IsSeriesValueIn closes σ J i U a F x) (hy : IsSeriesValueIn closes σ J i U a F y) :
    x = y := by
  obtain ⟨X', _, _, _, M', _, _, _, o', closes', σ', J', i', φ, ψ, hφ, hp⟩ :=
    exists_isOpenPart_of_isOpen h hU
  refine eq_of_forall_mkQ_seriesTail fun m => ?_
  obtain ⟨n, h1, h2⟩ := ((hx m).and (hy m)).exists
  exact (h1 (hp 0) hφ).unique (h2 (hp 0) hφ)

/-- The value of a sum. -/
theorem IsSeriesValueIn.add (hx : IsSeriesValueIn closes σ J i U a F x)
    (hy : IsSeriesValueIn closes σ J i U a G y) :
    IsSeriesValueIn closes σ J i U a (fun u => F u + G u) (x + y) := fun m => by
  filter_upwards [hx m, hy m] with n h1 h2
  intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h hφ
  exact (h1 h hφ).add (h2 h hφ)

/-- The value of a multiple. -/
theorem IsSeriesValueIn.const_mul (hx : IsSeriesValueIn closes σ J i U a F x) (c : ℚ⸨X⸩) :
    IsSeriesValueIn closes σ J i U a (fun u => c * F u) (c * x) := fun m => by
  have h0 : seriesTail (m - c.order) ≤ (seriesTail m).comap (LinearMap.mulLeft ℚ c) := by
    intro z hz j hj
    rw [LinearMap.mulLeft_apply, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨hp1, -, hp3⟩ := Finset.mem_antidiagonal.1 hp
    have h1 := HahnSeries.order_le_of_coeff_ne_zero hp1
    rw [hz p.2 (by omega), mul_zero]
  filter_upwards [hx (m - c.order)] with n h1
  intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h hφ
  exact (h1 h hφ).map ((seriesTail (m - c.order)).mapQ _ (LinearMap.mulLeft ℚ c) h0)

end BareCurves
