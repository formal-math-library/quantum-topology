/-
Functions of curves in the model around the standard tube that see two diagrams.
-/
import Canon.Lemmas.BareCurves.Tube.ModelBox
import Canon.Lemmas.BareCurves.Tube.ModelLink
import Canon.Lemmas.BareCurves.Tube.ModelSeries
import Canon.Lemmas.BareCurves.Tube.ModelValue
import Canon.Lemmas.BareCurves.Tube.OneStrand
import Canon.Lemmas.BareCurves.Tube.RingValue
import Canon.Lemmas.BareCurves.Value.AddedCurve
import Canon.Lemmas.BareCurves.Value.Character
import Canon.Lemmas.BareCurves.Value.CurveSum
import Canon.Lemmas.BareCurves.Value.Series

/-!
# Functions of curves that see two diagrams

## Main result

* `BareCurves.exists_isCurveValue_diagrams`: for diagrams `μ`, `ν` with `k` cells there is a
  function of the curves in the model that sees the coefficients of the closed idempotents `W μ`,
  `W ν` in the boundary of a curve in the tube, and the fibre of a simple curve.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- **Functions of curves that see two diagrams**: the value at a curve in the tube, together with
a simple curve in the fibre `z 0 = x`, is a multiple of the coefficient of `W μ`, `W ν` in its
boundary.  The factor depends on `μ` for `x = 1`, on `ν` for `x = 2`, and on neither otherwise. -/
theorem exists_isCurveValue_diagrams {k : ℕ} (hk : 1 ≤ k) :
    ∃ (e : YoungDiagram → ℚ⸨X⸩) (c : ℝ → BareMap (range modelBrane) → ℚ⸨X⸩),
      Function.Injective e ∧ (∀ t v, c t v ≠ 0) ∧
      ∀ μ ν : YoungDiagram, μ.card ≤ k → ν.card = μ.card →
        ∃ (T : ℝ × BareMap (range modelBrane) → ℚ⸨X⸩) (N : ℤ),
          (∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → IsCurveValue (fun t => modelStructure (τ t)) modelBrane
            (thickeningOrientation modelRegion) fun q => T (τ q.1, q.2)) ∧
          (∀ q, ∀ m < N - eulerCharacteristic q.2.carrier, (T q).coeff m = 0) ∧
          ∀ {t : ℝ} (_ : t = 0 ∨ t = 1) {x : ℝ} (_ : x ∈ modelPoints t)
            {v : BareMap (range modelBrane)} (_ : v.IsHolomorphic fun _ => modelStructure t)
            (_ : IsClean (Fin 3 → ℂ) v) (_ : range v.toFun = modelPiece x (modelSlope t x))
            (_ : v ∈ BareMap.reduced (range modelBrane))
            {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace}
            {σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
            {closes : C(Circle, OrientedFrameBundle (thickeningOrientation modelRegion)) → Prop}
            {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
            {ψ : thickening tubeRegion → thickening modelRegion}
            (h : IsOpenPart closes' σ' (productStructure 1 1) tubeBrane closes σ (modelStructure t)
              modelBrane (modelTube (modelSlope t 2)) ψ)
            {u : BareMap (range tubeBrane)} {β β' : Braid.BraidGroup μ.card},
            IsClean (Fin 3 → ℂ) u → IsEdgeHolomorphic (productStructure 1 1) u.toFun →
            HasBraids u β β' → ∀ χ, IsBraidCharacter μ.card χ → T (t, (h.push u).sum v) =
              (c t v * if x = 1 then e μ else if x = 2 then e ν else 1) *
                (HahnSeries.single (-eulerCharacteristic u.carrier) (1 : ℚ) *
                  ((χ β μ * χ β' ν : ℚ⟦X⟧) : ℚ⸨X⸩)) := by
  obtain ⟨a, e, ha, he, hg⟩ := exists_ringValue k
  obtain ⟨e', he'⟩ := exists_isCurveValue_model
  let z : ℚ⸨X⸩ˣ := ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by simp, by simp⟩
  have hz (n : ℤ) : ((z ^ n : ℚ⸨X⸩ˣ) : ℚ⸨X⸩) = HahnSeries.single n 1 :=
    (Units.val_zpow_eq_zpow_val z n).trans (RatFunc.single_zpow n).symm
  -- a diagram with one cell
  let β₁ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
  have hβ₁ : β₁.card = 1 := by decide
  refine ⟨e, fun t v => ((z ^ (-eulerCharacteristic v.carrier) * ∏ j : Fin 3, a ^ e' t v j :
    ℚ⸨X⸩ˣ) : ℚ⸨X⸩), he, fun t v => Units.ne_zero _, fun μ ν hμ hν => ?_⟩
  obtain ⟨g₀, N₀, h1, h2, h3⟩ := hg μ hμ
  obtain ⟨g₁, N₁, h4, h5, h6⟩ := hg ν (hν.trans_le hμ)
  obtain ⟨g₂, N₂, h7, h8, h9⟩ := hg β₁ (hβ₁.trans_le hk)
  obtain ⟨Φ, N, h10, h11, h12⟩ := exists_isSkeinValue_model_of_bounded ha
    (g := ![g₀, g₁, fun D => g₂ (isEmbeddingFamily_turnOver.push fun _ => D)])
    (fun j => by
      fin_cases j
      exacts [h1, h4, h7.push isEmbeddingFamily_turnOver])
    (fun j => by
      fin_cases j
      exacts [⟨N₀, h2⟩, ⟨N₁, h5⟩, ⟨N₂, fun D => h8 _⟩])
  obtain ⟨T, h13, h14, h15⟩ := he' (a := fun _ => a) (z := z) h10
  refine ⟨T, N, h13, fun q m hm => ?_, ?_⟩
  · have h16 (x : ℚ⟦X⟧) : ∀ m < 0, (x : ℚ⸨X⸩).coeff m = 0 := fun m hm => by
      rw [PowerSeries.coeff_coe, if_pos hm]
    obtain ⟨b, hb⟩ := ha
    have hb' : ((b⁻¹ : ℚ⟦X⟧ˣ) : ℚ⸨X⸩) = (a⁻¹ : ℚ⸨X⸩ˣ) := by
      rw [← show Units.map (HahnSeries.ofPowerSeries ℤ ℚ : ℚ⟦X⟧ →* ℚ⸨X⸩) b = a from Units.ext hb]
      rfl
    obtain ⟨v, hv, hv'⟩ := h15 (HahnSeries.ofPowerSeries ℤ ℚ).range (seriesTail N).toAddSubgroup
      (fun r ⟨x, hx⟩ v hv m hm => coeff_mul_eq_zero_of_lt (hx ▸ h16 x) hv (by rwa [zero_add])) h11
      (fun _ => ⟨⟨b, hb⟩, _, hb'⟩) q
    rw [hv', hz, smul_eq_mul, HahnSeries.coeff_single_mul, one_mul]
    exact hv _ (by omega)
  · intro t ht x hx v hv hv' hvx hvr σ σ' closes closes' ψ h u β β' hu hu' hβ χ hχ
    obtain ⟨D₀, D₁, D, L, h16, h17, h18, h19, h20, h21, h22⟩ :=
      exists_isBoundaryLink_model ht hx hv hv' hvx h hβ
    rw [hν] at h6
    rw [hβ₁] at h9
    obtain ⟨χ₁, hχ₁⟩ := exists_character 1
    have h23 := (h9 χ₁ hχ₁ 1 _ h22).1
    have h24 (p q) : (h.push u).toFun p ≠ v.toFun q := fun h24 =>
      notMem_closure_range_modelTube ht hx (hvx.subset ⟨q, rfl⟩) (h24 ▸ subset_closure ⟨_, rfl⟩)
    have h25 : (h.push u).sum v ∈ BareMap.reduced (range modelBrane) := by
      rintro (p | p)
      · obtain ⟨q, hq, hq'⟩ := hβ.2.1 p
        exact ⟨.inl q, continuous_inl.image_connectedComponent_subset p ⟨q, hq, rfl⟩,
          inl_mem_boundary_iff.2 hq'⟩
      · obtain ⟨q, hq, hq'⟩ := hvr p
        exact ⟨.inr q, continuous_inr.image_connectedComponent_subset p ⟨q, hq, rfl⟩,
          inr_mem_boundary_iff.2 hq'⟩
    rw [h14 t (h.push u) v L (isClean_sum (h.isClean_push hu) hv' h24)
      (isEdgeHolomorphic_sum (h.isEdgeHolomorphic_comp hu') ⟨hv.1, fun p _ => hv.2 p⟩) h25
        (fun p => ⟨_, rfl⟩) hβ.1 h17, h12 D L h16, eulerCharacteristic_sum]
    have h26 : g₀ (D 0) = (if x = 1 then e μ else 1) * (χ β μ : ℚ⟦X⟧) := by
      split_ifs at h20 ⊢
      · exact (h3 χ hχ β D₀ h18).2 1 √3 _ one_pos (by positivity) (by norm_num) h20
      · rw [one_mul, (h3 χ hχ β _ h20).1]
    have h27 : g₁ (D 1) = (if x = 2 then e ν else 1) * (χ β' ν : ℚ⟦X⟧) := by
      split_ifs at h21 ⊢
      · exact (h6 χ hχ β' D₁ h19).2 (1 / 4) (√3 / 2) _ (by norm_num) (by positivity)
          (by norm_num [div_pow]) h21
      · rw [one_mul, (h6 χ hχ β' _ h21).1]
    have h28 : (if x = 1 then e μ else if x = 2 then e ν else 1) =
        (if x = 1 then e μ else 1) * if x = 2 then e ν else 1 := by
      split_ifs <;> first | simp | linarith
    rw [IsBraidCharacter.one_apply hχ₁ hβ₁, map_one] at h23
    show ((z ^ (-(eulerCharacteristic u.carrier + eulerCharacteristic v.carrier)) *
      ∏ j : Fin 3, a ^ e' t v j : ℚ⸨X⸩ˣ) : ℚ⸨X⸩) * (g₀ (D 0) * g₁ (D 1) *
        g₂ (isEmbeddingFamily_turnOver.push fun _ => D 2)) = _
    rw [h23, h26, h27, h28, neg_add, zpow_add, ← hz, map_mul]
    push_cast
    ring

end BareCurves
