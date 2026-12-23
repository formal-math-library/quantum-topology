import Canon.CobordismSingularities.Proofs.Excision.BandLocality
import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses

/-!
# Excision down to linked narrow structured configurations with a band

The adapted coordinates with squared radials, wide at the top level and within the widths of the
collars below, are a feature of a structured configuration with a band.  A class of such families
which has immersed models for them and is kept by the moves of times through them, with linked
points moved alike, deforms to linked thin members, as every class of equal features lies in the
lower or in the upper set.

## Main results

* `CobordismSingularities.Structured.Excision.hasThinningFeature_band`: the feature of a member.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Tower (PartProperty)
open CobordismSingularities.Excision (coordPart squareCoord halfLo halfHi lt_halfLo halfHi_lt
  configFeature halfMember Linkage RespectsLinkage HasThinningFeature exists_isChartBound_ge)
open CobordismSingularities.Generic (adapted IsFeatureMove HasImmersedModels)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (atParam Move IsChartBound)

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-- The widths of a feature of bands: positive, one at the top and narrower there. -/
structure IsBandWidths (k : ℕ) (d e : ℕ → ℝ) : Prop where
  pos : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < d i
  le : ∀ i ∈ Finset.Icc 1 (k + 1), d i ≤ e i
  top : e (k + 1) = 1
  lt_one : d (k + 1) < 1

/-- **The feature of a configuration with a band.** In a class of configurations with bands which
has immersed models at small widths and is kept by the moves through the features, a linkage which
they respect and parts which contain those inside the lower and those inside the upper set give
each member a feature to deform it by. -/
theorem hasThinningFeature_band {Z : Local.Sub (fieldBord (bandType X))}
    {R : Linkage (bandType X)} {G : PartProperty (bandType X)}
    (hZ : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord (bandType X)).obj d) _⦋l⦌), Z.Mem x →
      IsBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) ∧
        IsConfig (forgetBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _)))
    (hlower : ∀ {m : ℕ} {K : Fin n → ℕ} (y : StructuredFamily (fieldStructure (bandType X)) m K ⦋0⦌)
      (W : Set (Point n 0)), IsOpen W → (∀ p : y.family.total, p.1 ∈ W →
        codim (value y p).1 ≤ k ∧ coordPart n p.1.1.1 0 ≠ 0) → G y W)
    (hupper : ∀ {m : ℕ} {K : Fin n → ℕ} (y : StructuredFamily (fieldStructure (bandType X)) m K ⦋0⦌)
      (W : Set (Point n 0)), IsOpen W → (∀ p : y.family.total, p.1 ∈ W →
        k < codim (value y p).1 ∨ 0 < (value y p).2.1) → G y W)
    (hlink : ∀ {m : ℕ} {K : Fin n → ℕ} {y : StructuredFamily (fieldStructure (bandType X)) m K ⦋0⦌}
      {E : Type} {φ : Canon.Bordism.Ambient n → E} {dw ew : ℕ → ℝ}, IsBand y →
      IsConfig (forgetBand y) → IsBandWidths k dw ew →
      (∀ u ∈ halfMember y, ∀ u' ∈ halfMember y, u.2 = u'.2 →
        adapted (k + 1) dw ew (squareCoord n (k + 1) u.1) =
          adapted (k + 1) dw ew (squareCoord n (k + 1) u'.1) → φ u = φ u') →
      RespectsLinkage R y φ)
    {d : Local.Index n} {l : ℕ} (x : ((fieldBord (bandType X)).obj d) _⦋l⦌)
    (mv : ∀ {a : SimplexCategory} {M : ℕ}
      (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex l))
      (F : Move n (n + 2 + M) (Canon.TopologicalSimplex a.len)),
      F.Fits (pullField u (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌)).1 →
        StructuredFamily (fieldStructure (bandType X)) _ _ a)
    (hfam : ∀ {M : ℕ} (s : Canon.TopologicalSimplex l)
      (F : Move n (n + 2 + M) (Canon.TopologicalSimplex 0))
      (h : F.Fits (atParam (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌) s).1),
        (mv (a := ⦋0⦌) (ContinuousMap.const _ s) F h).family = h.moveFamily)
    (hnat : ∀ {a c : SimplexCategory} {M : ℕ}
      (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex l))
      (F : Move n (n + 2 + M) (Canon.TopologicalSimplex a.len))
      (h : F.Fits (pullField u (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌)).1)
      (v : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex a.len)),
        pullField v (mv u F h) = mv (u.comp v) (F.pull v) (h.pull v))
    (hzero : ∀ {a : SimplexCategory} {M : ℕ}
      (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex l))
      (F : Move n (n + 2 + M) (Canon.TopologicalSimplex a.len))
      (h : F.Fits (pullField u (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌)).1),
        (∀ q, F.change q = 0) →
          mv u F h = pullField u (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌))
    (hkeep : ∀ {a M : ℕ} {dw ew : ℕ → ℝ}
      (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l))
      (F : Move n (n + 2 + M) (Canon.TopologicalSimplex a))
      (h : F.Fits (pullField (a := ⦋a⦌) u
        (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌)).1),
      IsBandWidths k dw ew → k + 1 ≤ M → IsFeatureMove (configFeature (k + 1) dw ew n M)
        (pullField (a := ⦋a⦌) u (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌)).1 F →
          Z.Mem (mv (a := ⦋a⦌) u F h : ((fieldBord (bandType X)).obj d) _⦋a⦌))
    (hmodels : ∀ {M : ℕ} {Kt : Set ((Fin n → ℝ) × Canon.TopologicalSimplex l)}, k + 1 ≤ M →
      IsChartBound (StructuredFamily.family
        (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌)) (n + 2 + M) →
      IsCompact Kt → Kt ⊆ (StructuredFamily.family
        (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌)).intervals.box →
      ∃ e₀ > 0, ∀ dw ew : ℕ → ℝ, (∀ i ∈ Finset.Icc 1 k, 0 < dw i ∧ dw i ≤ ew i ∧ ew i < e₀) →
        0 < dw (k + 1) → dw (k + 1) < e₀ → ew (k + 1) = 1 →
          ∀ s (W : Set (Fin n → ℝ)), IsOpen W → (∀ t ∈ W, (t, s) ∈ Kt) →
            HasImmersedModels (configFeature (k + 1) dw ew n M)
              {v | inclPoint (n + 2 + M) (v, s) ∈ (StructuredFamily.family
                (x : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌)).total ∧ v.2 ∈ W}) :
    HasThinningFeature G R Z x := by
  let xs : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌ := x
  obtain ⟨M, hkM, hN⟩ : ∃ M, k + 1 ≤ M ∧ IsChartBound xs.family (n + 2 + M) := by
    obtain ⟨N, hN₀, hN⟩ := exists_isChartBound_ge xs.family (n + 2 + (k + 1))
    obtain ⟨M, rfl⟩ : ∃ M, N = n + 2 + M := ⟨N - (n + 2), by omega⟩
    exact ⟨M, by omega, hN⟩
  obtain ⟨Kt, hKt, hKbox, hmid⟩ := Generic.exists_isCompact_midWindow xs.1 (halfLo xs.1)
    (halfHi xs.1) (lt_halfLo xs.1) (halfHi_lt xs.1)
  -- the widths
  obtain ⟨e₀, he₀, hmodel⟩ := hmodels hkM hN hKt hKbox
  let c : ℝ := min (e₀ / 2) (1 / 2)
  have hc₀ : 0 < c := lt_min (by linarith) (by norm_num)
  have hce : c < e₀ := (min_le_left _ _).trans_lt (by linarith)
  let dw : ℕ → ℝ := fun _ ↦ c
  let ew : ℕ → ℝ := fun i ↦ if i = k + 1 then 1 else c
  have hlow : ∀ i, i ≠ k + 1 → ew i = c := fun i hi ↦ if_neg hi
  have hc₁ : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hw : IsBandWidths k dw ew :=
    ⟨fun _ _ ↦ hc₀, fun i _ ↦ by
      by_cases hi : i = k + 1
      · rw [show ew i = 1 from if_pos hi]
        exact hc₁.le
      · exact (hlow i hi).ge, if_pos rfl, hc₁⟩
  refine ⟨n + 2 + M, M, configFeature (k + 1) dw ew n M, hN,
    CobordismSingularities.Excision.contDiff_configFeature hw.pos
      fun i hi ↦ (hw.pos i hi).trans_le (hw.le i hi),
    fun s ↦ ?_, fun u F h _ ↦ mv u F h, fun u F h _ v ↦ hnat u F h v,
    fun u F h _ hF ↦ hzero u F h hF, fun u F h hF ↦ hkeep u F h hw hkM hF,
    fun s F h hF _ ↦ ?_⟩
  · refine hmodel dw ew (fun i hi ↦ ?_) hc₀ hce hw.top s _ (Generic.isOpen_midWindow _ _ _ _)
      fun t ht ↦ hmid s t ht
    have e : ew i = c := hlow i (by rw [Finset.mem_Icc] at hi; omega)
    exact ⟨hc₀, e.ge, e.trans_lt hce⟩
  -- the member moved at one parameter
  let y : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋0⦌ :=
    mv (a := ⦋0⦌) (ContinuousMap.const _ s) F h
  obtain ⟨hby, hcy⟩ := hZ _ (hkeep (ContinuousMap.const _ s) F h hw hkM hF)
  have hval : ∀ u ∈ halfMember y, ∀ q, n + 2 + M ≤ q → u.1 q = 0 := fun u hu q hq ↦
    F.zero_image h.chart.zero (u, stdSimplex.vertex 0)
      (h.total_moveFamily ▸ (hfam s F h ▸ hu.1 :)) q hq
  have hfeat : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y,
      (configFeature (k + 1) dw ew n M (projLinear n (n + 2 + M) u).1 =
          configFeature (k + 1) dw ew n M (projLinear n (n + 2 + M) u').1 ↔
        adapted (k + 1) dw ew (squareCoord n (k + 1) u.1) =
          adapted (k + 1) dw ew (squareCoord n (k + 1) u'.1)) := fun u hu u' hu' ↦
    CobordismSingularities.Excision.configFeature_eq_iff (hval u hu) (hval u' hu')
  exact ⟨hfam s F h, hlink hby hcy hw fun u hu u' hu' _ h' ↦ (hfeat u hu u' hu').2 h',
    hby.hasAllowedClasses hcy hc₀ hw.lt_one
      (fun u hu u' hu' _ h' ↦ (hfeat u hu u' hu').1 h') (hlower y) (hupper y)⟩

end CobordismSingularities.Structured.Excision
