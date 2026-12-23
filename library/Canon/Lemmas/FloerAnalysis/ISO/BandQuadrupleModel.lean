/-
A band quadruple has the properties of a slide model when its model computations hold.
-/
import Canon.Lemmas.FloerAnalysis.HS.ModelParts
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.ISO.BandTops
import Canon.Lemmas.FloerAnalysis.ISO.Step

/-!
# The model of a short step

The properties that `HS.QuadrupleModel` asks of a band quadruple follow, besides the periodic
classes of all jumps that it always has, from four computations in its bands: the top generators
are cycles, classes of index zero do not lead away from the last of them, one triangle class joins
the three tops off the further points, and for paths near the complex structure the triangle of
the tops and the thin triangles to the translates are counted oddly.

## Main results

* `FloerAnalysis.Isotopy.BandComputations`: the computations.
* `FloerAnalysis.Isotopy.BandComputations.exists_quadrupleModel`: the model.
* `FloerAnalysis.Isotopy.hasBandModels_of_computations`: band models from small third waves.
-/

open Set Filter Topology Manifold3 HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- The computations in the bands of a band model with the waves `0`, `u`, `u'`. -/
structure BandComputations {u u' : ℝ × ℝ}
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, u, u']) : Prop where
  /-- The top generators are cycles for generic paths. -/
  cycle : ∀ (Δ : MultiAnalyticData (bandQuadruple h)) (l l' : Fin 3) (hl : l < l'),
    (Δ.pairData l.succ l'.succ (Fin.succ_lt_succ_iff.2 hl).ne).HoldsForGenericPath fun J =>
      ((bandQuadruple h).pair l.succ l'.succ (Fin.succ_lt_succ_iff.2 hl).ne).hatDifferential J
        (Finsupp.single (bandTop h l l') 1) = 0
  /-- In the last translate pair no class of index zero off the basepoints leads away from the
  top. -/
  degree : ∀ (v : (bandQuadruple h).Generator 1 3)
    (φ : WhitneyClass (torus (range ∘ (bandQuadruple h).curve 1))
      (torus (range ∘ (bandQuadruple h).curve 3)) (bandTop h 0 2).1 v.1),
    IsMaslovIndex (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3) φ 0 →
    IsWFree (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3) D.w φ →
    v = bandTop h 0 2
  /-- A triangle of index zero joins the three tops and avoids the basepoints and the points. -/
  top : ∃ ψ : TriangleClass (torus (range ∘ (bandQuadruple h).curve 1))
      (torus (range ∘ (bandQuadruple h).curve 2)) (torus (range ∘ (bandQuadruple h).curve 3))
      (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1,
    IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 2)
        (range ∘ (bandQuadruple h).curve 3) ψ 0 ∧
      ∀ p ∈ z, IsTriangleMultiplicity p ψ 0
  /-- Near the complex structure the triangles of the tops are odd in number, and those to the
  translates. -/
  counts : ∀ Δ : MultiAnalyticData (bandQuadruple h),
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      (∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple h).curve 1)
            (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ Odd (rigidTriangles (range ∘ (bandQuadruple h).curve 1)
            (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3) D.w K
            (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1).ncard) ∧
      ∃ e : (bandQuadruple h).Generator 0 1 ≃ (bandQuadruple h).Generator 0 3,
        HS.HasTranslateTriangles ((bandQuadruple h).curve 0) ((bandQuadruple h).curve 1)
          ((bandQuadruple h).curve 3) (range D.w) (z : Set D.Surface) (bandTop h 0 2).1 e ∧
        ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
          (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
          ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple h).curve 0)
              (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3)
              Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
            ∃ K, P K ∧ ∀ x, Odd (rigidTriangles (range ∘ (bandQuadruple h).curve 0)
              (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3) D.w K
              x.1 (bandTop h 0 2).1 (e x).1).ncard

/-- **The model**: the computations give the properties of a slide model for the top
generators. -/
theorem BandComputations.exists_quadrupleModel {u u' : ℝ × ℝ}
    {h : IsBandModel D (z : Set D.Surface) Q G ![0, u, u']} (C : BandComputations h)
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower) (Δ : MultiAnalyticData (bandQuadruple h)) :
    ∃ O, HS.QuadrupleModel Δ z O (bandTop h 0 1) (bandTop h 1 2) (bandTop h 0 2) := by
  have hcurve : ∀ p ∈ z, ∀ i k, p ∉ range ((bandQuadruple h).curve i k) := by
    intro p hp i k
    cases i using Fin.cases with
    | zero => exact fun hm => hz p hp (mem_iUnion.2 ⟨k, hm⟩)
    | succ l =>
      show p ∉ range (bandCurve G (![0, u, u'] l) k)
      rw [h.bands.range_bandCurve]
      rintro ⟨t, rfl⟩
      exact h.bands.notMem k _ ((abs_wave_le _ t).trans_lt (h.small l))
        (Or.inl (Or.inr hp))
  have hnot : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range ((bandQuadruple h).curve i c) := fun p hp hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨k, hk⟩ := mem_iUnion.1 hi
    exact hcurve p hp i k hk
  obtain ⟨ψ, hw, hμ, hψz⟩ := C.top
  obtain ⟨O, hO, hprod, e, htr, hsmall⟩ := C.counts Δ
  exact ⟨O,
    HS.quadrupleModel_of_parts hO hnot (fun hv _ hφ => sum_eq_zero_bandQuadruple h hz hv hφ)
      (C.cycle Δ 0 1 (by decide)) (C.cycle Δ 1 2 (by decide)) (C.cycle Δ 0 2 (by decide))
      (h.hasPrescribedJumps (bandTop h 0 1)) hw hμ hψz C.degree hprod subset_rfl htr hsmall⟩

/-- **Band models** exist as soon as the computations hold for all small third waves. -/
theorem hasBandModels_of_computations
    (H : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
      (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
      Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
      ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
          ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη)) :
    HasBandModels := by
  intro D z Q G r φ η₀ hr hr1 hη₀ hφ hz h
  obtain ⟨η, hC, hη⟩ :=
    ((H D z Q G r φ η₀ hr hr1 hη₀ hφ hz h).and (Ioo_mem_nhdsGT hη₀)).exists
  exact ⟨η, hη, fun Δ => let ⟨O, hO⟩ := (hC hη).exists_quadrupleModel hz Δ; ⟨O, _, _, _, hO⟩⟩

end FloerAnalysis.Isotopy
