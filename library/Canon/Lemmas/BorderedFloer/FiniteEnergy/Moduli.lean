/-
The points of the moduli spaces of curves with a given source.
-/
import Canon.Lemmas.BorderedFloer.FiniteEnergy.ToCurve

/-!
# The points of the moduli spaces of curves

The moduli space of the curves with a decorated source consists of the maps with the ten conditions
of Lipshitz, Ozsváth and Thurston that are asymptotic to the two generalized generators, in the
given class and with heights in the given order, up to reparametrisation and translation.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.SourceMap.equivalence_isTranslate`: reparametrisations and
  translations give an equivalence relation.
* `BorderedFloer.AnalyticBorderedDiagram.mk_mem_sourceModuliSpace_iff`: the points of the moduli
  space.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Maps that differ by a reparametrisation and a translation form the classes of an equivalence
relation. -/
theorem SourceMap.equivalence_isTranslate :
    Equivalence (SourceMap.IsTranslate (H := H)) where
  refl _ := ⟨.refl _, 0, by simp, fun q r h => by rw [show q = r from Subtype.ext h],
    fun _ => rfl, by simp⟩
  symm := by
    rintro a b ⟨Φ, t, ⟨hm, hp, he⟩, hc, hu, hv⟩
    refine ⟨Φ.symm, -t, ⟨?_, ?_, ?_⟩, fun q r h => (hc r q (by simp [← h])).symm,
      fun q => by simp [← hu], fun q hq => ?_⟩
    · rw [← hm, ← image_comp]; simp
    · rw [← hp, ← image_comp]; simp
    · rw [← he, ← image_comp]; simp
    · have := hv (Φ.symm q) fun h => hq (by rw [← hm, ← hp, ← image_union]; exact ⟨_, h, by simp⟩)
      rw [Φ.apply_symm_apply] at this
      rw [this]
      push_cast
      ring
  trans := by
    rintro a b c ⟨Φ, t, ⟨hm, hp, he⟩, hc, hu, hv⟩ ⟨Ψ, s, ⟨hm', hp', he'⟩, hc', hu', hv'⟩
    refine ⟨Φ.trans Ψ, t + s, ⟨?_, ?_, ?_⟩, fun q r h => ?_, fun q => (hu' _).trans (hu q),
      fun q hq => ?_⟩
    · rw [← hm', ← hm, ← image_comp]; rfl
    · rw [← hp', ← hp, ← image_comp]; rfl
    · rw [← he', ← he, ← image_comp]; rfl
    · have hq : Φ q ∈ b.1.east := he ▸ mem_image_of_mem Φ q.2
      rw [hc' ⟨_, hq⟩ r h, hc q ⟨_, hq⟩ rfl]
    · have hq' : Φ q ∉ b.1.minus ∪ b.1.plus := by
        rw [← hm, ← hp, ← image_union]
        exact fun ⟨p, h, e⟩ => hq (Φ.injective e ▸ h)
      refine (hv' _ hq').trans ?_
      rw [hv q hq]
      push_cast
      ring

variable
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : IsInvariantI g) {J : H.admissibleStructures} {S : DecoratedSource k}

include hg

/-- The curves are the maps with the ten conditions of the source whose projection to the surface
has at the punctures `-` and `+` its limits as values. -/
theorem isCurve_iff_isFiniteEnergyCurve [ChartedSpace (EuclideanHalfSpace 2) S.Surface]
    {u : S.Surface → H.Surface} {v : S.Surface → ℂ} :
    H.IsCurve J S u v ↔ H.IsFiniteEnergyCurve g J S u v ∧ Continuous u := by
  refine ⟨fun h => ⟨h.isFiniteEnergyCurve hg fun _ _ => rfl, h.continuous.1⟩, fun ⟨h, hu⟩ => ?_⟩
  obtain ⟨u', ⟨he, hu'⟩, -⟩ := (isFiniteEnergyCurve_iff hg).1 h
  have := h.source.1
  convert hu' using 1
  funext q
  have := StripCover.IsStripMap.neBot_punctured q
  have hev : u' =ᶠ[𝓝[≠] q] u := by
    filter_upwards [(S.label_spec.1.subset subset_union_left).eventually_cofinite_notMem.filter_mono
      (nhdsNE_le_cofinite q)] with r hr using he hr
  exact tendsto_nhds_unique ((hu.tendsto q).mono_left nhdsWithin_le_nhds)
    (((hu'.continuous.1.tendsto q).mono_left nhdsWithin_le_nhds).congr' hev)

/-- **The moduli space of the curves with a given source.**  Its points are the classes, up to
reparametrisation and translation, of the maps with the ten conditions of the source that tend to
the points of `x` at the punctures `-` and to those of `y` at the punctures `+`, lie in the class
with multiplicities `n` and have their punctures `e` at heights in the order of `P`. -/
theorem mk_mem_sourceModuliSpace_iff {x y : H.GeneralizedGenerator} {n : H.Surface → ℤ} {m : ℕ}
    {P : S.east → Fin m} {a : H.SourceMap} :
    (Quot.mk _ a : H.MapClass) ∈ H.sourceModuliSpace J x y n S P ↔ Function.Surjective P ∧
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) S.Surface) (u : S.Surface → H.Surface)
        (v : S.Surface → ℂ), (H.IsFiniteEnergyCurve g J S u v ∧ Continuous u) ∧
          BijOn u S.minus x.1 ∧ BijOn u S.plus y.1 ∧ H.IsDomain u n ∧
          (∀ q r, P q < P r ↔ (v q).im < (v r).im) ∧ a.IsTranslate ⟨S, u, v⟩ := by
  simp only [sourceModuliSpace, mem_ofPred_eq, isCurve_iff_isFiniteEnergyCurve hg,
    Quot.eq, SourceMap.equivalence_isTranslate.eqvGen_iff]

end BorderedFloer.AnalyticBorderedDiagram
