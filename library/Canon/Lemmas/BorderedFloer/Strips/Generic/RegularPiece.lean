/-
The kernel of a regular zero near a Fredholm point.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TRI.RegularIndex

/-!
# Kernels at regular zeros of a piece

Near a point at which the part of the derivative in the sections is Fredholm of index `i`, the
derivatives that are onto have kernels of dimension `i` plus the number of parameters.  So they
are bijective when that number is not positive.

## Main results

* `BorderedFloer.Strips.eventually_finrank_ker_of_surjective`: the dimension.
* `BorderedFloer.Strips.eventually_bijective_of_surjective`: bijectivity.
* `BorderedFloer.Strips.restrict_piece`: a closed part of a piece is a piece.
-/

open scoped Topology
open Filter FloerAnalysis Function MeasureTheory Set

noncomputable section

namespace BorderedFloer.Strips

/-- **A closed part of a piece is a piece.** -/
theorem restrict_piece {𝒥 M Y : Type*} [TopologicalSpace 𝒥] [TopologicalSpace M]
    {piece : 𝒥 → Set M} {Reg : 𝒥 → M → Prop}
    (family : 𝒥 → ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → 𝒥)
    (hcpt : TR.IsSeqCompactFamily piece) (hreg : TR.IsRegularityOpen piece Reg)
    (hpert : ∀ J, ∀ w ∈ piece J, ∃ Ys : Finset Y, ∃ N ∈ 𝓝 w, ∀ {m : ℕ} (y : Fin m → Y),
      (↑Ys ⊆ range y) → ∀ w' ∈ piece J ∩ N, TR.IsNullSingularAt piece Reg (family J y) w')
    {C : Set (𝒥 × M)} (hC : IsClosed C) :
    TR.IsSeqCompactFamily (fun J => piece J ∩ {w | (J, w) ∈ C}) ∧
      TR.IsRegularityOpen (fun J => piece J ∩ {w | (J, w) ∈ C}) Reg ∧
      ∀ J, ∀ w ∈ piece J ∩ {w | (J, w) ∈ C}, ∃ Ys : Finset Y, ∃ N ∈ 𝓝 w,
        ∀ {m : ℕ} (y : Fin m → Y), (↑Ys ⊆ range y) →
          ∀ w' ∈ (piece J ∩ {w | (J, w) ∈ C}) ∩ N,
            TR.IsNullSingularAt (fun J => piece J ∩ {w | (J, w) ∈ C}) Reg (family J y) w' := by
  refine ⟨fun J J₀ hJ u hu => ?_, fun J J₀ hJ u u₀ hu hu₀ ht hr =>
    hreg J J₀ hJ u u₀ (fun n => (hu n).1) hu₀.1 ht hr, fun J w hw => ?_⟩
  · obtain ⟨φ, u₀, hφ, hu₀, ht⟩ := hcpt J J₀ hJ u fun n => (hu n).1
    exact ⟨φ, u₀, hφ, ⟨hu₀, hC.mem_of_tendsto ((hJ.comp hφ.tendsto_atTop).prodMk_nhds ht)
      (Eventually.of_forall fun n => (hu (φ n)).2)⟩, ht⟩
  · obtain ⟨Ys, N, hN, h⟩ := hpert J w hw.1
    refine ⟨Ys, N, hN, fun y hy w' hw' => ?_⟩
    obtain ⟨N', hN', ε, hε, hnull⟩ := h y hy w' ⟨hw'.1.1, hw'.2⟩
    refine ⟨N', hN', ε, hε, measure_mono_null ?_ hnull⟩
    rintro c ⟨hc, z, hz, hz'⟩
    exact ⟨hc, z, ⟨hz.1.1, hz.2⟩, hz'⟩

variable {Θ Q W L : Type*} [TopologicalSpace Θ] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  {D : Θ → Q × W →L[ℝ] L} {θ₀ : Θ}

/-- **The dimension.**  Near a Fredholm point a derivative that is onto has a kernel of the index
plus the number of parameters. -/
theorem eventually_finrank_ker_of_surjective (hD : ContinuousAt D θ₀)
    (hF : ((D θ₀).comp (ContinuousLinearMap.inr ℝ Q W)).IsFredholm) :
    ∀ᶠ θ in 𝓝 θ₀, Surjective (D θ) →
      FiniteDimensional ℝ (D θ).ker ∧ (Module.finrank ℝ (D θ).ker : ℤ) =
        ((D θ₀).comp (ContinuousLinearMap.inr ℝ Q W)).toLinearMap.index +
          Module.finrank ℝ Q := by
  have hc : ContinuousAt (fun θ => (D θ).comp (ContinuousLinearMap.inr ℝ Q W)) θ₀ :=
    hD.clm_comp continuousAt_const
  filter_upwards [hc.eventually (eventually_isFredholm_index_eq hF)] with θ hθ hs
  obtain ⟨h1, h2⟩ := finrank_ker_of_surjective (D θ) hs hθ.1
  exact ⟨h1, h2.trans (by rw [hθ.2])⟩

/-- **Bijectivity.**  Where the index plus the number of parameters is not positive, a derivative
near a Fredholm point that is onto is bijective. -/
theorem eventually_bijective_of_surjective (hD : ContinuousAt D θ₀)
    (hF : ((D θ₀).comp (ContinuousLinearMap.inr ℝ Q W)).IsFredholm)
    (hi : ((D θ₀).comp (ContinuousLinearMap.inr ℝ Q W)).toLinearMap.index +
      Module.finrank ℝ Q ≤ 0) :
    ∀ᶠ θ in 𝓝 θ₀, Surjective (D θ) → Bijective (D θ) := by
  filter_upwards [eventually_finrank_ker_of_surjective hD hF] with θ hθ hs
  obtain ⟨hfin, hker⟩ := hθ hs
  have h0 : Module.finrank ℝ (D θ).ker = 0 := by omega
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0), hs⟩

end BorderedFloer.Strips
