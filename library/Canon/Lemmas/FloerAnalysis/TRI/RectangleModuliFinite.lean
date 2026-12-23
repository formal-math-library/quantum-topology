/-
Finiteness of the rectangles of negative index of a family.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFiniteEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndexBound

/-!
# Finiteness in index minus one

A sequence of non-negative heights has a subsequence that tends to infinity or converges.  Let
rectangles without windings about the basepoints have index at least minus one and non-constant
`w`-free discs index at least one.  Then rectangles of a counted class of index `μ < 0` whose
heights converge to a positive one have a subsequence with a limit in the space of the class.  So
when no sequence of heights of the class runs to zero or infinity and the space is discrete, the
class has finitely many rectangles (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.exists_subseq_tendsto_atTop_or_nhds`: the alternatives for the heights.
* `FloerAnalysis.MultiAnalyticData.finite_rectangleModuli`: finiteness.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal

noncomputable section

namespace FloerAnalysis

/-- A sequence of non-negative numbers has a subsequence that tends to infinity or to a
non-negative number. -/
theorem exists_subseq_tendsto_atTop_or_nhds {h : ℕ → ℝ} (h0 : ∀ n, 0 ≤ h n) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (Tendsto (h ∘ s) atTop atTop ∨ ∃ h₀, 0 ≤ h₀ ∧ Tendsto (h ∘ s) atTop (𝓝 h₀)) := by
  by_cases hb : ∃ M, ∀ᶠ n in atTop, h n ≤ M
  · obtain ⟨M, hM⟩ := hb
    obtain ⟨h₀, hh₀, s, hs, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).tendsto_subseq'
      (hM.mono fun n hn => (⟨h0 n, hn⟩ : h n ∈ Icc 0 M)).frequently
    exact ⟨s, hs, Or.inr ⟨h₀, hh₀.1, hlim⟩⟩
  · simp only [not_exists, not_eventually, not_le] at hb
    obtain ⟨s, hs, hgt⟩ := extraction_forall_of_frequently fun n : ℕ => hb n
    exact ⟨s, hs, Or.inl (tendsto_atTop_mono (fun n => (hgt n).le) tendsto_natCast_atTop_atTop)⟩

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **Finiteness in negative index.**  A counted class of negative index with discrete space, no
sequence of which has heights tending to infinity or to zero, has finitely many rectangles. -/
theorem finite_rectangleModuli (hadm : D.IsAdmissible) {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) {A : ∀ e e', D.Generator e e' → ℚ}
    (hA : D.IsLevelSystem Z A) (hij : i < j) (hjl : j < l) (hlo : l < o)
    {σ : ℝ → ℝ} {J : Fin N → Fin N → D.PathOn}
    {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {C : ℝ≥0} (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (Jr q))
    (hlow : ∀ (p : D.Generator i j) (q : D.Generator j l) (r : D.Generator l o)
      (m : D.Generator i o) (c : D.RectClass p q r m), (∀ t, HasRectangleWinding (D.w t) c 0) →
      Nonempty ↥(rectangleModuli Jr c) →
      ∀ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        -1 ≤ ν)
    {μ : ℤ} (hμ : μ < 0) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} {k : D.RectClass x y z v} (hk : D.IsCountedRectangle Z A μ k)
    [DiscreteTopology ↥(rectangleModuli Jr k)]
    (hinfty : ∀ w : ℕ → ↥(rectangleModuli Jr k), ¬Tendsto (fun n => (w n).1.1) atTop atTop)
    (hzero : ∀ w : ℕ → ↥(rectangleModuli Jr k), ¬Tendsto (fun n => (w n).1.1) atTop (𝓝 0)) :
    Finite ↥(rectangleModuli Jr k) := by
  have hio := (hij.trans hjl).trans hlo
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_rectangleModuli hij.ne hjl.ne hlo.ne hio.ne hJr
    (fun m => by fin_cases m <;> exact hJ _ _) G hadm htame x y z v
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  refine not_infinite_iff_finite.1 fun hinf => ?_
  let f := Infinite.natEmbedding ↥(rectangleModuli Jr k)
  obtain ⟨s, hs, hlim | ⟨h₀, hh₀, hlim⟩⟩ :=
    exists_subseq_tendsto_atTop_or_nhds fun n => (height_pos_of_mem (f n)).le
  · exact hinfty (f ∘ s) hlim
  rcases hh₀.eq_or_lt with rfl | hh₀
  · exact hzero (f ∘ s) hlim
  obtain ⟨t, ht, ⟨q, hq⟩ | ⟨h0, -⟩⟩ := Δ.exists_subseq_rectangle_tendsto_or_counted_end hZ hA hij
    hjl hlo hJr hJ hpos hlow hμ.le hk G he (f ∘ s) hlim hh₀
    fun n => hE k hk.1 _ (f (s n)).2
  · rw [nhds_discrete] at hq
    obtain ⟨M, hM⟩ := eventually_atTop.1 (tendsto_pure.1 hq)
    exact (Nat.lt_succ_self M).ne
      ((hs.comp ht).injective (f.injective ((hM M le_rfl).trans (hM (M + 1) M.le_succ).symm)))
  · omega

end MultiAnalyticData

end FloerAnalysis
