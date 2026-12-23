/-
Centre functionals from time-dependent pairings.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.TimeCentres
import Canon.Lemmas.FloerAnalysis.GLUB.Gap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Centre functionals

For a piece `f` of a broken pair and a pairing `F t γ` of the time `t` and of a map `γ` of the
cross-section, `Φ u r = ∫ F (t, u (·, t + r)) - ∫ F (t, f (·, t))` is a centre functional in the
sense of `FloerAnalysis.GLUB.IsCentre`.  When `F` is a weight times a linear form of the coordinate
in a chart along `f`, the equation `Φ u r = 0` is a linear constraint on that coordinate.

## Main statements

* `FloerAnalysis.GLUA.isCentre_fst`, `FloerAnalysis.GLUA.isCentre_snd`: the centre functionals of
  the first and of the second piece.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace FloerAnalysis.GLUA

variable {σ X A : Type*} [TopologicalSpace σ] [CompactSpace σ] [MetricSpace X]
  [TopologicalSpace A]

/-- The cross-sections of a continuous family of maps of a cylinder, as a continuous path of maps
of the cross-section in each parameter. -/
def sliceMap (U : A → σ → ℝ → X) (hU : Continuous fun q : (A × ℝ) × σ => U q.1.1 q.2 q.1.2) :
    C(A × ℝ, C(σ, X)) :=
  ContinuousMap.curry ⟨_, hU⟩

omit [CompactSpace σ] in
@[simp]
theorem sliceMap_apply (U : A → σ → ℝ → X)
    (hU : Continuous fun q : (A × ℝ) × σ => U q.1.1 q.2 q.1.2) (u : A) (t : ℝ) (s : σ) :
    sliceMap U hU (u, t) s = U u s t :=
  rfl

variable {F F' : ℝ → C(σ, X) → ℝ} {O : Set (ℝ × C(σ, X))} {f₀ : ℝ → C(σ, X)} {a b : ℝ}
  {f₁ f₂ : σ → ℝ → X} {pick : ℝ → ℝ → ℝ} {U : A → σ → ℝ → X}

/-- A pairing gives a centre functional for the piece `f₀`, whenever near a splice the piece is
seen on the window moved to the picked time. -/
theorem isCentre_timeCentre (hU : Continuous fun q : (A × ℝ) × σ => U q.1.1 q.2 q.1.2)
    (hab : a ≤ b) (hsupp : ∀ t ∉ Icc a b, ∀ γ, F t γ = 0) (hf₀ : Continuous f₀) (hO : IsOpen O)
    (hgraph : ∀ t ∈ Icc a b, (t, f₀ t) ∈ O)
    (hd : ∀ q ∈ O, HasDerivAt (fun t => F t q.2) (F' q.1 q.2) q.1)
    (hF : Continuous fun q : ℝ × C(σ, X) => F q.1 q.2)
    (hF' : ContinuousOn (fun q : ℝ × C(σ, X) => F' q.1 q.2) O)
    (hne : ∫ t in a..b, F' t (f₀ t) ≠ 0) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hwindow : ∀ ε ≤ ε₁, 0 < ε → ∀ u p q, GLUB.IsSplicedAt f₁ f₂ ε p q (U u) →
      ∀ t ∈ Icc (a - 1) (b + 1), ∀ s, dist (U u s (t + pick p q)) (f₀ t s) ≤ ε) :
    GLUB.IsCentre U f₁ f₂ pick fun u r =>
      (∫ t in a..b, F t (sliceMap U hU (u, t + r))) - ∫ t in a..b, F t (f₀ t) := by
  set Γ := sliceMap U hU
  refine ⟨?_, fun u v c h r => ?_, ?_⟩
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : A × ℝ) t => F t (Γ (z.1, t + z.2))) (hF.comp (continuous_snd.prodMk
        (Γ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.add (continuous_snd.comp continuous_fst)))))) a b).sub continuous_const
  · have : ∀ t, Γ (v, t + r) = Γ (u, t + (r + c)) := fun t => by
      ext s
      rw [sliceMap_apply, sliceMap_apply, h s (t + r), add_assoc]
    simp only [this]
  obtain ⟨δ, hδ, ε₀, -, huniq, hex⟩ := exists_time_centre (u₀ := f₀) hab hsupp
    hf₀.continuousOn hO hgraph hd hF.continuousOn hF' hne
  refine ⟨δ, hδ, fun η hη => ?_⟩
  obtain ⟨ε, hε, hεle, hexε⟩ := hex η hη
  refine ⟨min (ε / 2) ε₁, lt_min (half_pos hε) hε₁, fun u p q hs => ?_⟩
  set w : ℝ → C(σ, X) := fun t => Γ (u, t + pick p q)
  have hw : ContinuousOn w (Icc (a - 1) (b + 1)) :=
    (Γ.continuous.comp (continuous_const.prodMk (continuous_add_const _))).continuousOn
  have hclose : ∀ t ∈ Icc (a - 1) (b + 1), dist (w t) (f₀ t) < ε := fun t ht =>
    lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun s =>
      (hwindow _ (min_le_right _ _) (lt_min (half_pos hε) hε₁) u p q hs t ht s).trans
        (min_le_left _ _)) (half_lt_self hε)
  have hw' : ∀ r, ∫ t in a..b, F t (Γ (u, t + r)) =
      ∫ t in a..b, F t (w (t + (r - pick p q))) := fun r => by
    simp only [w, add_assoc, sub_add_cancel]
  obtain ⟨s, hs, hsμ, hse⟩ := hexε w hw hclose
  refine ⟨pick p q + s, by simpa using hsμ, ?_, fun r hr hr0 => ?_⟩
  · rw [hw', add_sub_cancel_left, hse, sub_self]
  · rw [sub_eq_zero, hw'] at hr0
    rw [← sub_eq_iff_eq_add']
    exact huniq w hw (fun t ht => (hclose t ht).trans_le hεle) _ (abs_le.1 hr) _ hs hr0 hse

/-- The centre functional of the first piece. -/
theorem isCentre_fst (hU : Continuous fun q : (A × ℝ) × σ => U q.1.1 q.2 q.1.2)
    (hf₁ : Continuous fun q : ℝ × σ => f₁ q.2 q.1) (hab : a ≤ b)
    (hsupp : ∀ t ∉ Icc a b, ∀ γ, F t γ = 0) (hO : IsOpen O)
    (hgraph : ∀ t ∈ Icc a b, (t, (ContinuousMap.curry ⟨_, hf₁⟩) t) ∈ O)
    (hd : ∀ q ∈ O, HasDerivAt (fun t => F t q.2) (F' q.1 q.2) q.1)
    (hF : Continuous fun q : ℝ × C(σ, X) => F q.1 q.2)
    (hF' : ContinuousOn (fun q : ℝ × C(σ, X) => F' q.1 q.2) O)
    (hne : ∫ t in a..b, F' t ((ContinuousMap.curry ⟨_, hf₁⟩) t) ≠ 0) :
    GLUB.IsCentre U f₁ f₂ (fun p _ => p) fun u r =>
      (∫ t in a..b, F t (sliceMap U hU (u, t + r))) -
        ∫ t in a..b, F t ((ContinuousMap.curry ⟨_, hf₁⟩) t) := by
  refine isCentre_timeCentre hU hab hsupp (ContinuousMap.continuous _) hO hgraph hd hF hF' hne
    (ε₁ := (2 * (|a| + |b| + 2))⁻¹) (by positivity) fun ε hle hε u p q hs t ht s => ?_
  have hgap : 2 * (|a| + |b| + 2) ≤ ε⁻¹ := (le_inv_comm₀ hε (by positivity)).1 hle
  have htle : t < (q - p) / 2 := by
    linarith [ht.2, hs.1, le_abs_self b, abs_nonneg a]
  have h := hs.2 s (p + t)
  rw [GLUB.splice_add_left f₁ f₂ htle] at h
  simpa [add_comm t p] using h

/-- The centre functional of the second piece. -/
theorem isCentre_snd (hU : Continuous fun q : (A × ℝ) × σ => U q.1.1 q.2 q.1.2)
    (hf₂ : Continuous fun q : ℝ × σ => f₂ q.2 q.1) (hab : a ≤ b)
    (hsupp : ∀ t ∉ Icc a b, ∀ γ, F t γ = 0) (hO : IsOpen O)
    (hgraph : ∀ t ∈ Icc a b, (t, (ContinuousMap.curry ⟨_, hf₂⟩) t) ∈ O)
    (hd : ∀ q ∈ O, HasDerivAt (fun t => F t q.2) (F' q.1 q.2) q.1)
    (hF : Continuous fun q : ℝ × C(σ, X) => F q.1 q.2)
    (hF' : ContinuousOn (fun q : ℝ × C(σ, X) => F' q.1 q.2) O)
    (hne : ∫ t in a..b, F' t ((ContinuousMap.curry ⟨_, hf₂⟩) t) ≠ 0) :
    GLUB.IsCentre U f₁ f₂ (fun _ q => q) fun u r =>
      (∫ t in a..b, F t (sliceMap U hU (u, t + r))) -
        ∫ t in a..b, F t ((ContinuousMap.curry ⟨_, hf₂⟩) t) := by
  refine isCentre_timeCentre hU hab hsupp (ContinuousMap.continuous _) hO hgraph hd hF hF' hne
    (ε₁ := (2 * (|a| + |b| + 2))⁻¹) (by positivity) fun ε hle hε u p q hs t ht s => ?_
  have hgap : 2 * (|a| + |b| + 2) ≤ ε⁻¹ := (le_inv_comm₀ hε (by positivity)).1 hle
  have htle : -((q - p) / 2) < t := by
    linarith [ht.1, hs.1, neg_abs_le a, abs_nonneg b]
  have h := hs.2 s (q + t)
  rw [GLUB.splice_add_right f₁ f₂ htle] at h
  simpa [add_comm t q] using h

end FloerAnalysis.GLUA
