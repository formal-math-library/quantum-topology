/-
The pairs with translates in the quadruple of a base of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.ModelCycle
import Canon.Lemmas.FloerAnalysis.HS.PairedGenerators
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild
import Canon.Lemmas.FloerAnalysis.HS.SlideTranslateCrossings
import Canon.Lemmas.FloerAnalysis.ISO.BandPairTop
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram

/-!
# The pairs with translates

In the quadruple of a base the cores and the translates form a band pair in all the bands: for
paths that count as in nice diagrams their differential vanishes, and no other generator lies in
the degree of the top crossings.  The slid family and the translates are isotopic, away from the
basepoints, to the slid family and the cores, so to the interchange of the pair of the cores and
the slid family.  These pairs have `2 ^ d` generators each, so isotopy invariance passes zero
differentials from the pair of the cores and the slid family to that of the slid family and the
translates.

## Main results

* `FloerAnalysis.HS.holdsForGenericPath_eq_zero_of_isotopic_dual`: zero differentials pass to a
  diagram isotopic to the interchanged one.
* `FloerAnalysis.HS.SlideBase.holdsForGenericPath_eq_zero_core_translate`,
  `SlideBase.eq_top_core_translate`: the pair of the cores and the translates.
* `FloerAnalysis.HS.SlideBase.natCard_generator_core_slid`: the number of generators.
* `FloerAnalysis.HS.SlideBase.holdsForGenericPath_eq_zero_slid_translate`: the pair of the slid
  family and the translates.
-/

noncomputable section

open Set Function HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

/-- **Zero differentials pass to isotopic interchanged diagrams**: a diagram isotopic to the
interchange of one with zero differential for generic paths and with as many generators has zero
differential for generic paths. -/
theorem holdsForGenericPath_eq_zero_of_isotopic_dual
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    {P R : PointedDiagram} (hP : P.IsAdmissible) (hR : R.IsAdmissible)
    (hi : R.IsIsotopic ∅ (Duality.dual P) ∅) (hcard : Nat.card R.Generator = Nat.card P.Generator)
    (data : AnalyticData P) (data' : AnalyticData R)
    (hzero : data.HoldsForGenericPath fun J => P.hatDifferential J = 0) :
    data'.HoldsForGenericPath fun J => R.hatDifferential J = 0 := by
  have hdual : (Duality.dualData data).HoldsForGenericPath fun J =>
      (Duality.dual P).hatDifferential J = 0 := by
    obtain ⟨G, hG, hd, hGP⟩ := Duality.holdsForGenericPath_reverse
      (h := (Duality.dualData data).exists_isNearlySymmetric) hzero
    refine ⟨G, hG, hd, fun J hJ => Finsupp.lhom_ext fun x c => Finsupp.ext fun y => ?_⟩
    have he := hGP J hJ
    have hxy : (Duality.dual P).hatDifferential
        (Duality.reversePath 𝓘(ℝ, Fin P.d → ℂ) (Duality.reversePath 𝓘(ℝ, Fin P.d → ℂ) J.1))
        (Finsupp.single x 1) y = 0 := by
      rw [Duality.hatDifferential_dual_apply, he]
      rfl
    have hrr : Duality.reversePath 𝓘(ℝ, Fin P.d → ℂ) (Duality.reversePath 𝓘(ℝ, Fin P.d → ℂ) J.1) =
        J.1 := Duality.reversePath_reversePath _ _
    rw [hrr] at hxy
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, hxy]
    simp
  refine holdsForGenericPath_eq_zero_of_equivalent
    (hiso R (Duality.dual P) ∅ ∅ (by simp) hR (Duality.isAdmissible_dual P hP)
      (by simpa using hi) data' (Duality.dualData data)) hdual ?_
  rw [hcard]
  exact Nat.card_congr (Duality.dualGenerator P).symm

namespace SlideBase

open Isotopy

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

include B in
/-- A base has at least two circles in each family. -/
theorem two_le_d : 2 ≤ D.d := by
  have := Fin.val_ne_of_ne B.kept_ne
  omega

/-- The bands avoid the basepoints. -/
theorem isBandFamily_w (hw : range D.w ⊆ K) : IsBandFamily (range D.w) B.band :=
  ⟨B.isBandFamily.isBand, B.isBandFamily.eq_of_apply_eq,
    fun i p hp h => B.isBandFamily.notMem i p hp (hw h)⟩

variable {a : Fin D.d → Circle → D.Surface} {η : ℝ}
  {hc : ∀ i, IsDiagramFamily D (B.families a η i)}
  {hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)}
  {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
    range (B.families a η i m) ∩ range (B.families a η j m') ∩
      range (B.families a η l m'') = ∅}

/-- **The pair of the cores and the translates is a band pair**, with the top crossings at the
origin. -/
theorem exists_isBandPair_core_translate (hw : range D.w ⊆ K) (h0 : η ≠ 0) (hη : |η| ≤ 1 / 4) :
    ∃ G : Fin D.d → ℝ × ℝ → D.Surface,
      IsBandPair ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 3 (by decide)) G ∧
      ∀ k, G k (0, 0) = topPoint B.band 0 (0, η) k :=
  exists_isBandPair_wave (D := (familiesQuadruple D (B.families a η) hc hx h3).pair 1 3 (by decide))
    (B.isBandFamily_w hw) (by simp) (by simpa using hη.trans_lt (by norm_num))
    (fun h => h0 (congrArg Prod.snd h).symm) (fun _ => rfl) fun _ => rfl

/-- **The cores and the translates have zero differential** for generic paths where these count
as in nice diagrams. -/
theorem holdsForGenericPath_eq_zero_core_translate (hw : range D.w ⊆ K) (h0 : η ≠ 0)
    (hη : |η| ≤ 1 / 4)
    (hpolygon : ∀ (x y : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3)
      (φ : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.translateCurve η)) x.1 y.1)
      f,
      IsDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) φ f →
      IsWFree (range ∘ B.coreCurve) (range ∘ B.translateCurve η) D.w φ →
      IsMaslovIndex (range ∘ B.coreCurve) (range ∘ B.translateCurve η) φ 1 →
      (∀ p ∈ offCurves (range ∘ B.coreCurve) (range ∘ B.translateCurve η), 0 ≤ f p) →
      IsPolygonDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) 2 x.1 y.1 f)
    {data : AnalyticData ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 3 (by decide))}
    (hcounts : data.HoldsForGenericPath fun J => ∀
        (x y : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3)
        (φ : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.translateCurve η))
          x.1 y.1),
      IsWFree (range ∘ B.coreCurve) (range ∘ B.translateCurve η) D.w φ →
      IsMaslovIndex (range ∘ B.coreCurve) (range ∘ B.translateCurve η) φ 1 →
        (∀ f, IsDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) φ f →
            (IsPolygonDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) 2 x.1 y.1 f) →
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ B.coreCurve))
                (torus (range ∘ B.translateCurve η)) x.1 y.1)
              (_ : IsDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ B.coreCurve))
              (torus (range ∘ B.translateCurve η)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) φ f ∧
            (IsPolygonDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ B.coreCurve) (range ∘ B.translateCurve η) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ B.coreCurve))
            (torus (range ∘ B.translateCurve η)) x.1 y.1 φ = ∅)) :
    data.HoldsForGenericPath fun J =>
      ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 3 (by decide)).hatDifferential J =
        0 :=
  let ⟨_, h, _⟩ := B.exists_isBandPair_core_translate hw h0 hη
  h.holdsForGenericPath_eq_zero hpolygon hcounts

/-- **The top of the cores and the translates is alone in its degree.** -/
theorem eq_top_core_translate (hw : range D.w ⊆ K) (h0 : η ≠ 0) (hη : |η| ≤ 1 / 4)
    {θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint B.band 0 (0, η)))
    (v : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3)
    (φ : WhitneyClass (torus (range ∘ B.coreCurve))
      (torus (range ∘ B.translateCurve η)) θ.1 v.1)
    (hμ : IsMaslovIndex (range ∘ B.coreCurve) (range ∘ B.translateCurve η) φ 0)
    (hφ : IsWFree (range ∘ B.coreCurve) (range ∘ B.translateCurve η) D.w φ) :
    v = θ :=
  eq_top_of_index_zero (D := (familiesQuadruple D (B.families a η) hc hx h3).pair 1 3 (by decide))
    (B.isBandFamily_w hw) (by simp) (by simpa using hη.trans_lt (by norm_num))
    (fun h => h0 (congrArg Prod.snd h).symm) (fun _ => rfl) (fun _ => rfl) hθ hμ hφ

/-- **The cores and the slid family have `2 ^ d` generators.** -/
theorem natCard_generator_core_slid :
    Nat.card ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 2 (by decide)).Generator =
      2 ^ D.d := by
  obtain ⟨h2, hne⟩ := B.slidFamily_translate_paired (η := 0) ⟨le_rfl, by norm_num⟩
  exact natCard_generator_of_paired
    (D := (familiesQuadruple D (B.families a η) hc hx h3).pair 1 2 (by decide))
    (fun i j hij => (hne j i hij.symm).symm) fun i => by rw [inter_comm]; exact h2 i

/-- **The slid family and the translates have `2 ^ d` generators.** -/
theorem natCard_generator_slid_translate (hη : η ∈ Icc 0 (1 / 32)) :
    Nat.card ((familiesQuadruple D (B.families a η) hc hx h3).pair 2 3 (by decide)).Generator =
      2 ^ D.d :=
  natCard_generator_of_paired
    (D := (familiesQuadruple D (B.families a η) hc hx h3).pair 2 3 (by decide))
    (B.slidFamily_translate_paired hη).2 (B.slidFamily_translate_paired hη).1

/-- The slid family and the translates are isotopic, away from the basepoints, to the slid family
and the cores. -/
theorem isIsotopic_slid_translate (hw : range D.w ⊆ K) (hη : |η| < 1) :
    ((familiesQuadruple D (B.families a η) hc hx h3).pair 2 3 (by decide)).IsIsotopic ∅
      (Duality.dual ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 2 (by decide))) ∅ := by
  refine ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _, ?_, ?_⟩
  · rw [union_empty]
    exact ⟨fun i p => B.slidFamily i p.2,
      fun i => ((hc 2).isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl,
      fun _ _ => ⟨fun i => ⟨(hc 2).isSmoothEmbedding i, disjoint_left.2 fun x hx ⟨m, hm⟩ =>
        (hc 2).w_notMem m (mem_iUnion.2 ⟨i, hm ▸ hx⟩)⟩, (hc 2).disjoint⟩⟩
  · rw [union_empty]
    exact (B.isBandFamily_w hw).isSmoothCircleIsotopy_bandCurve (v := (0, η)) (v' := 0)
      (by simpa using hη) (by simp)

/-- **The slid family and the translates have zero differential** for generic paths if the cores
and the slid family have and isotopies keep the hat complex. -/
theorem holdsForGenericPath_eq_zero_slid_translate
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hw : range D.w ⊆ K) (hη : η ∈ Icc 0 (1 / 32))
    (hadm₁₂ : ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 2 (by decide)).IsAdmissible)
    (hadm₂₃ : ((familiesQuadruple D (B.families a η) hc hx h3).pair 2 3 (by decide)).IsAdmissible)
    (data : AnalyticData ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 2 (by decide)))
    (data' : AnalyticData ((familiesQuadruple D (B.families a η) hc hx h3).pair 2 3 (by decide)))
    (hzero : data.HoldsForGenericPath fun J =>
      ((familiesQuadruple D (B.families a η) hc hx h3).pair 1 2 (by decide)).hatDifferential J = 0)
        :
    data'.HoldsForGenericPath fun J =>
      ((familiesQuadruple D (B.families a η) hc hx h3).pair 2 3 (by decide)).hatDifferential J = 0
        :=
  holdsForGenericPath_eq_zero_of_isotopic_dual hiso hadm₁₂ hadm₂₃
    (B.isIsotopic_slid_translate hw (by rw [abs_of_nonneg hη.1]; linarith [hη.2]))
    ((B.natCard_generator_slid_translate hη).trans B.natCard_generator_core_slid.symm)
    data data' hzero

end SlideBase

end FloerAnalysis.HS

end
