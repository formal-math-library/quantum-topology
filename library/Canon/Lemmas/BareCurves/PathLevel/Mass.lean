import Canon.Lemmas.BareCurves.ImmersedArea
import Canon.Lemmas.BareCurves.LimitClass
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.BareCurves.Sheets.DomainSize
import Canon.Lemmas.BareCurves.Walls

/-!
# Curves have area where they are

Members of a compact set of curves with points over a closed set have area near these points, at
least a positive constant, and so do all nearly holomorphic maps near them.

## Main result

* `BareCurves.exists_isOpen_le_integral`
-/

open Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {L : Set X}

/-- The maps that do not meet a closed set form an open set. -/
theorem isOpen_setOf_forall_notMem {Z : Set X} (hZ : IsClosed Z) :
    IsOpen[mapTopology σ J L] {x : ℝ × BareMap L | ∀ p, x.2.toFun p ∉ Z} := by
  intro x hx P
  have h := eventually_isCloseOff (l := nearly (σ x.1) (J x.1) x.2 P) (u := fun q => q.1)
    (ψ := fun q => q.2) (tendsto_id'.2 inf_le_left) isOpen_univ (subset_univ _)
    (isOpen_univ.prod hZ.isOpen_compl) fun p => ⟨trivial, hx p⟩
  refine (h.prod_inr (𝓝 x.1)).mono fun q hq p => ?_
  obtain ⟨_, -, h'⟩ := hq.2.2 p (by simp)
  exact h'.2

/-- **Curves have area where they are.** -/
theorem exists_isOpen_le_integral (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hσ : ∀ t, (σ t).IsTamed (J t)) {μ : ℝ → ∀ u : BareMap L, Measure u.carrier}
    (hμ : HasLimits σ J μ) (hμ' : ∀ t (u : BareMap L), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u)) {A : Set (ℝ × BareMap L)}
    (hA : ∀ g : Ultrafilter (ℝ × BareMap L), A ∈ g → ∃ x ∈ A, ↑g ≤ nearbyAt σ J x.1 x.2)
    (h₁ : ∀ x ∈ A, IsNearlyHolomorphic (σ x.1) (J x.1) x.2)
    (h₂ : ∀ x ∈ A, ∀ p ∈ (𝓡∂ 2).interior x.2.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) x.2.toFun q)) {φ : X → ℝ}
    (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) {Z : Set X} (hZ : IsClosed Z) (hφZ : ∀ x ∈ Z, 0 < φ x) :
    ∃ c > 0, ∃ G, IsOpen[mapTopology σ J L] G ∧ A ⊆ G ∧ ∀ x ∈ G,
      c ≤ ∫ p, φ (x.2.toFun p) ∂μ x.1 x.2 ∨ ∀ p, x.2.toFun p ∉ Z := by
  let := mapTopology σ J L
  have hI : Continuous fun x : ℝ × BareMap L => ∫ p, φ (x.2.toFun p) ∂μ x.1 x.2 :=
    isMapContinuous_iff.1 fun t u P => hμ.tendsto_integral_comp hφ
  have hN := isOpen_setOf_forall_notMem (σ := σ) (J := J) (L := L) hZ
  have hA' : IsCompact A := isCompact_iff_ultrafilter_le_nhds'.2 fun g hg => by
    obtain ⟨x, hx, h⟩ := hA g hg
    refine ⟨x, hx, h.trans (iSup_le fun P s hs => ?_)⟩
    obtain ⟨V, hV, hV', hxV⟩ := mem_nhds_iff.1 hs
    exact (hV' x hxV P).mono fun _ h => hV h
  obtain ⟨c, hc, hc'⟩ := (hA'.diff hN).exists_forall_le' hI.continuousOn (a := 0) fun x hx => by
    obtain ⟨p, hp⟩ : ∃ p, x.2.toFun p ∈ Z := by simpa using hx.2
    have hx' := h₁ x hx.1
    have := hμ.1 x.1 x.2
    have := (hμ' x.1 x.2 hx'.1 (hx'.areaDensity_nonneg (hJ _) (hσ _))).isOpenPosMeasure hx' (hJ _)
      (hσ _) (h₂ x hx.1)
    exact (hφ.comp x.2.continuous_toFun).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (.of_compactSpace _) (fun _ => h0 _) (hφZ _ hp).ne'
  refine ⟨c / 2, half_pos hc, {x | c / 2 < ∫ p, φ (x.2.toFun p) ∂μ x.1 x.2} ∪ _,
    (isOpen_lt continuous_const hI).union hN, fun x hx => ?_, fun x hx => hx.imp_left le_of_lt⟩
  by_cases h : ∀ p, x.2.toFun p ∉ Z
  · exact .inr h
  · exact .inl ((half_lt_self hc).trans_le (hc' x ⟨hx, h⟩))

end BareCurves
