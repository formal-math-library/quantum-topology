import Canon.CobordismSingularities.Proofs.Excision.BandClass
import Canon.CobordismSingularities.Proofs.Excision.BandClasses
import Canon.CobordismSingularities.Proofs.Excision.BandModels
import Canon.CobordismSingularities.Proofs.Excision.BandMove
import Canon.CobordismSingularities.Proofs.Excision.BandSplit
import Canon.CobordismSingularities.Proofs.Excision.ConfigModels
import Canon.CobordismSingularities.Proofs.Excision.ConfigMoved
import Canon.CobordismSingularities.Proofs.Excision.FeatureExcision
import Canon.CobordismSingularities.Proofs.Excision.FeatureTransfer

/-!
# Excision down to linked narrow configurations with a band

The adapted coordinates with squared radials, wide at the top level and within the widths of the
collars below, are a feature of a configuration with a band.  Moving the times through them keeps
configurations and bands, linked points have equal features and the classes of equal features lie
in allowed sets, so the linked narrow configurations with bands include locally in all of them.

## Main results

* `CobordismSingularities.Excision.configFeature_eq_iff`: the feature and the adapted coordinates.
* `CobordismSingularities.Excision.hasThinningFeature_bandSub`: the feature of a member.
* `CobordismSingularities.Excision.isLocal_linkedNarrowSub_bandSub`: locality.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Generic (InLevel adapted IsFeatureMove midWindow)
open HigherBord (extendZero)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (atParam Move IsChartBound)

variable {n k M : ℕ}

/-- The squared coordinates of finitely many positions are those of all, the others being
zero. -/
theorem extendZero_squareFin {y : ℕ → ℝ} (hy : ∀ p, M ≤ p → coordPart n y p = 0) :
    extendZero M (Generic.squareFin k M fun p ↦ coordPart n y p) = squareCoord n k y := by
  funext p
  unfold extendZero squareCoord Generic.squareFin
  by_cases hp : p < M
  · rw [dif_pos hp]
  · rw [dif_neg hp, hy p (not_lt.1 hp)]
    simp

/-- The feature of configurations takes one value at two points just when their adapted
coordinates with squared radials agree. -/
theorem configFeature_eq_iff {d e : ℕ → ℝ} {u u' : Ambient n}
    (hu : ∀ q, n + 2 + M ≤ q → u.1 q = 0) (hu' : ∀ q, n + 2 + M ≤ q → u'.1 q = 0) :
    configFeature (k + 1) d e n M (projLinear n (n + 2 + M) u).1 =
        configFeature (k + 1) d e n M (projLinear n (n + 2 + M) u').1 ↔
      adapted (k + 1) d e (squareCoord n (k + 1) u.1) =
        adapted (k + 1) d e (squareCoord n (k + 1) u'.1) := by
  have h₁ : ∀ p, M ≤ p → coordPart n u.1 p = 0 := fun p hp ↦ hu _ (by omega)
  have h₂ : ∀ p, M ≤ p → coordPart n u'.1 p = 0 := fun p hp ↦ hu' _ (by omega)
  refine ⟨fun h ↦ adapted_eq_of_evenCoords_eq (N := M) h₁ h₂ h, fun h ↦ funext fun p ↦ ?_⟩
  have h := congrFun h p
  rw [← extendZero_squareFin h₁, ← extendZero_squareFin h₂] at h
  exact h

variable (X : SingularityShape n (k + 1))

/-- **The feature of a configuration with a band.** When the top strata have links, each
configuration with a band has a feature to deform it by. -/
theorem hasThinningFeature_bandSub (hk : k + 1 ≤ n)
    (hlink : ∀ x : X.Label (Fin.last k).succ, X.IsLink (Fin.last k) x)
    {d : Local.Index n} {l : ℕ} (x : ((fieldBord (bandType X)).obj d) _⦋l⦌)
    (hx : (bandSub X).Mem x) :
    HasThinningFeature (bandParts X) (bandedLinkage X) (bandSub X) x := by
  let xs : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋l⦌ := x
  obtain ⟨hb, hc⟩ := (mem_bandSub_iff x).1 hx
  obtain ⟨M, hkM, hN⟩ : ∃ M, k + 1 ≤ M ∧ IsChartBound xs.family (n + 2 + M) := by
    obtain ⟨N, hN₀, hN⟩ := exists_isChartBound_ge xs.family (n + 2 + (k + 1))
    obtain ⟨M, rfl⟩ : ∃ M, N = n + 2 + M := ⟨N - (n + 2), by omega⟩
    exact ⟨M, by omega, hN⟩
  obtain ⟨Kt, hKt, hKbox, hmid⟩ := Generic.exists_isCompact_midWindow xs.1 (halfLo xs.1)
    (halfHi xs.1) (lt_halfLo xs.1) (halfHi_lt xs.1)
  -- the widths
  obtain ⟨e₀, he₀, hmodel⟩ :=
    exists_bandModels (Nat.lt_of_succ_le hk) hlink (IsBand.of_atParam hb) hc hkM hN hKt hKbox
  obtain ⟨δ, hδ, hwidth⟩ := IsBand.exists_bandWidth hb hc hk hKt hKbox
  let c : ℝ := min (min (e₀ / 2) δ) (1 / 2)
  have hc₀ : 0 < c := lt_min (lt_min (by linarith) hδ) (by norm_num)
  have hce : c < e₀ := by
    have := (min_le_left (min (e₀ / 2) δ) (1 / 2)).trans (min_le_left (e₀ / 2) δ)
    linarith
  let dw : ℕ → ℝ := fun _ ↦ c
  let ew : ℕ → ℝ := fun i ↦ if i = k + 1 then 1 else c
  have he1 : ew (k + 1) = 1 := if_pos rfl
  have hde : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < dw i ∧ dw i ≤ ew i := fun i _ ↦ by
    refine ⟨hc₀, ?_⟩
    by_cases hi : i = k + 1
    · rw [show ew i = 1 from if_pos hi]
      exact (min_le_right _ _).trans (by norm_num)
    · exact (if_neg hi : ew i = c).ge
  have hpos : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < ew i := fun i hi ↦
    (hde i hi).1.trans_le (hde i hi).2
  have hΦ := isConfigFeature_configFeature (n := n) (M := M) (fun i hi ↦ (hde i hi).1)
    fun i hi ↦ (hde i hi).2
  have hband := isBandFeature_configFeature (n := n) (M := M) (d := dw) he1.ge
  refine ⟨n + 2 + M, M, configFeature (k + 1) dw ew n M, hN,
    contDiff_configFeature (fun i hi ↦ (hde i hi).1) hpos, fun s ↦ ?_,
    fun u F h _ ↦ moveWeighted (pullField u xs) h, fun u F h _ v ↦ ?_,
    fun u F h _ hF ↦ moveWeighted_eq_self _ h hF, fun u F h hF ↦ ?_, fun s F h hF hwin ↦ ?_⟩
  · refine hmodel dw ew (fun i hi ↦ ?_) hc₀ hce he1 s _ (Generic.isOpen_midWindow _ _ _ _)
      fun t ht ↦ hmid s t ht
    have hik : i ≠ k + 1 := by rw [Finset.mem_Icc] at hi; omega
    have e : ew i = c := if_neg hik
    exact ⟨hc₀, e.ge, e.trans_lt hce⟩
  · exact pullField_moveWeighted _ h v
  · obtain ⟨-, hcu⟩ := (mem_bandSub_iff _).1 ((isExcisionClass_bandSub X).pull u hx)
    refine (mem_bandSub_iff _).2 ⟨fun t ↦ ?_, ?_⟩
    · obtain ⟨-, hct⟩ := (mem_bandSub_iff _).1
        ((isExcisionClass_bandSub X).pull (u.comp (ContinuousMap.const
          (Canon.TopologicalSimplex 0) t)) hx)
      have e := pullField_moveWeighted (a := ⦋0⦌) (pullField u xs) h
        (ContinuousMap.const _ t)
      exact (congrArg (fun z ↦ IsBand z) e).mpr (IsBand.moveWeighted (hb (u t)) hct _
        (hF.pull (ContinuousMap.const _ t)) hband)
    · exact IsConfig.moveConfig hk hcu hΦ hF h
  -- the member moved at one parameter
  let y := moveWeighted (atParam xs s) h
  obtain ⟨-, hcs⟩ := (mem_bandSub_iff _).1 ((isExcisionClass_bandSub X).pull
    (ContinuousMap.const (Canon.TopologicalSimplex 0) s) hx)
  have hy : IsConfig (forgetBand y) := IsConfig.moveConfig hk hcs hΦ hF h
  have hzero : ∀ u ∈ halfMember y, ∀ q, n + 2 + M ≤ q → u.1 q = 0 := fun u hu q hq ↦
    F.zero_image h.chart.zero (u, stdSimplex.vertex 0)
      (h.total_moveFamily ▸ hu.1) q hq
  have hfeat : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y,
      (configFeature (k + 1) dw ew n M (projLinear n (n + 2 + M) u).1 =
          configFeature (k + 1) dw ew n M (projLinear n (n + 2 + M) u').1 ↔
        adapted (k + 1) dw ew (squareCoord n (k + 1) u.1) =
          adapted (k + 1) dw ew (squareCoord n (k + 1) u'.1)) := fun u hu u' hu' ↦
    configFeature_eq_iff (hzero u hu) (hzero u' hu')
  refine ⟨rfl, RespectsLinkage.union ?_ ?_, ?_⟩
  · exact RespectsLinkage.valuePreimage (D := bandType X) (E := configType X)
      (v := ⟨Prod.fst, continuous_fst⟩) (hv := fun _ ↦ trivial)
      (hy.respectsLinkage_coneLinkage (fun i hi ↦ (hde i hi).1) (fun i hi ↦ (hde i hi).2)
        fun u hu u' hu' _ h' ↦ (hfeat u hu u' hu').2 h')
  · exact respectsLinkage_bandLinkage he1.ge fun u hu u' hu' _ h' ↦ (hfeat u hu u' hu').2 h'
  -- the classes
  refine hasAllowedClasses_of_lift (σ := xs) (T := Kt) hy hc₀
    (fun p hpT hr ↦ hwidth p hpT (hr.trans
      ((min_le_left (min (e₀ / 2) δ) (1 / 2)).trans (min_le_right _ _))))
    (fun p' hp' ↦ exists_lift_of_move hc (fun p q ht h' ↦ (configFeature_eq_iff
        (hN.zero q.1 q.2) (hN.zero p.1 p.2)).2 h') hc₀ (hde _ (by simp)).2 h hF
      (fun p hp ↦ ?_) p' hp')
    fun u hu u' hu' _ h' ↦ (hfeat u hu u' hu').1 h'
  obtain ⟨⟨v, t⟩, hvt⟩ := exists_inclPoint (h.chart.zero p.1 p.2)
  refine hmid s _ ?_
  have hmem : inclPoint (n + 2 + M) (v, t) ∈ (atParam xs s).1.total := by
    rw [hvt]
    exact p.2
  have hp1 : p.1.1.2 = v.2 := by rw [← hvt, inclPoint_eq]; rfl
  have hproj : (projLinear n (n + 2 + M) p.1.1, p.1.2) = (v, t) := by
    rw [← hvt, inclPoint_eq]
    exact Prod.ext (projLinear_inclLinear v) rfl
  have htime : (v + F.change (v, t)).2 = (F.apply p.1).1.2 := by
    rw [F.time_apply, hproj, hp1]
    rfl
  exact hp1 ▸ hwin v t hmem (by rw [htime]; exact hp.2)

/-- **Excision down to linked narrow configurations with a band.** When the top strata have links,
the linked narrow configurations with bands include locally in all of them. -/
theorem isLocal_linkedNarrowSub_bandSub (hk : k + 1 ≤ n)
    (hlink : ∀ x : X.Label (Fin.last k).succ, X.IsLink (Fin.last k) x) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right
      (linkedNarrowSub (bandedLinkage X) (isPartProperty_bandParts X)) (bandSub X))) :=
  isLocal_linkedNarrowSub_inter_le_of_features _ (isClosed_bandedLinkage X)
    (isExcisionClass_bandSub X) (hasThinningFeature_bandSub X hk hlink)

end CobordismSingularities.Excision
