/-
The translates of a base are small translates of its cores.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.HS.TranslateDomains
import Canon.Lemmas.FloerAnalysis.ISO.BandTops
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleData
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild

/-!
# The small translate of a base

For a small `η` the translates of a base, graphs of `η cos` in its bands, are a small translate of
the cores that changes its sign near the zero of the cosine opposite to the top.  So the triangle
domains of any first family, the cores and the translates through the top have the properties of
those of a small translate, with the translated crossings near the given ones.

## Main results

* `FloerAnalysis.HS.SlideBase.eventually_hasTranslateTriangles`: the properties.
-/

noncomputable section

open Set Function Filter Topology Manifold3 HeegaardFloer
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The top angle from the cores to a translate does not depend on the amplitude. -/
theorem topAngle_translate {η : ℝ} (hη : 0 < η) (k : Fin D.d) :
    topAngle B.band 0 (0, η) k = topAngle B.band 0 (0, 1) k := by
  have harg : ∀ t : ℝ, 0 < t → waveArg 0 (0, t) = -(π / 2) := fun t ht => by
    rw [waveArg, Complex.arg_eq_neg_pi_div_two_iff]
    simpa using ht
  rw [topAngle, topAngle, harg η hη, harg 1 one_pos]

/-- The cosine vanishes at the top angle. -/
theorem cos_topAngle (k : Fin D.d) : Real.cos (topAngle B.band 0 (0, 1) k) = 0 := by
  simpa [wave] using (wave_topAngle (G := B.band) 0 (0, 1) k).symm

/-- **Small translates.**  For all small amplitudes the translates, with any first family and the
cores, have the triangle domains of a small translate at the top generator. -/
theorem eventually_hasTranslateTriangles (hw : range D.w ⊆ K)
    {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hab : CurveFamily.Crosses a B.coreCurve)
    (hzeros : ∀ k θ, Real.cos θ = 0 → B.band k (θ, 0) ∉ circleSet a)
    (hadm : IsAdmissibleDiagram univ a B.coreCurve (range D.w))
    {E : Set D.Surface} (hE : E.Finite) (hEK : E ⊆ K) (hEa : ∀ p ∈ E, p ∉ circleSet a)
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, U p ∈ 𝓝 p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∀ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅),
      ∃ (T : D.Surface → D.Surface)
        (e : (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 1 ≃
          (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 3),
        BijOn T (circleSet a ∩ circleSet B.coreCurve)
          (circleSet a ∩ circleSet (B.translateCurve η)) ∧
        (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, T p ∈ U p ∧ ∀ k,
          (p ∈ range (a k) → T p ∈ range (a k)) ∧
          (p ∈ range (B.coreCurve k) → T p ∈ range (B.translateCurve η k))) ∧
        (∀ x, ∀ p : Fin D.d → D.Surface, (∀ k, p k ∈ range (a k)) →
          SymmetricProductSpace.mk p = x.1 → (e x).1 = SymmetricProductSpace.mk (T ∘ p)) ∧
        HasTranslateTriangles a B.coreCurve (B.translateCurve η) (range D.w) E
          (SymmetricProductSpace.mk (topPoint B.band 0 (0, η))) e := by
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  have hbands := B.isBandFamily
  have hexp : ∀ (v : ℝ × ℝ) i s, bandCurve B.band v i (Circle.exp s) = B.band i (s, wave v s) :=
    fun v i s => Manifold.circleDescent_exp
      (fun t => by simp only [waveGraph, periodic_wave v t, (hbands.isBand i).periodic]) s
  have hcore : CurveFamily.IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding
      (fun i => (hbands.isCircleSystem_waveGraph (v := 0) (by simp))
        |>.isSmoothEmbedding_circleDescent i)
      fun i j hij => by
        show Disjoint (range (bandCurve B.band 0 i)) (range (bandCurve B.band 0 j))
        rw [hbands.range_bandCurve, hbands.range_bandCurve]
        exact (hbands.isCircleSystem_waveGraph (by simp)).disjoint hij
  have hcoreK : ∀ p ∈ K, p ∉ circleSet B.coreCurve := fun p hp hmem => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    rw [coreCurve, hbands.range_bandCurve_zero] at hi
    obtain ⟨t, rfl⟩ := hi
    exact hbands.notMem i (t, 0) (by simp) hp
  have hwa : ∀ p ∈ range D.w, p ∉ circleSet a := fun p hp hmem => by
    obtain ⟨m, rfl⟩ := hp
    exact ha.w_notMem m hmem
  have hoff : range D.w ∪ E ⊆ univ \ (circleSet a ∪ circleSet B.coreCurve) := by
    rintro p (hp | hp)
    · exact ⟨trivial, fun hm => hm.elim (hwa p hp) (hcoreK p (hw hp))⟩
    · exact ⟨trivial, fun hm => hm.elim (hEa p hp) (hcoreK p (hEK hp))⟩
  set φ₀ : Fin D.d → ℝ := fun k => topAngle B.band 0 (0, 1) k + π with hφ₀
  have hcosφ : ∀ k, Real.cos (φ₀ k) = 0 := fun k => by
    rw [hφ₀, Real.cos_add_pi, B.cos_topAngle, neg_zero]
  obtain ⟨η', hη', τ, hτ, htr⟩ := exists_hasTranslateTriangles (a := a) (b := B.coreCurve)
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint) hcore hab
    (finite_range D.w) hE hoff hadm hbands.isBand
    (fun i s => by simpa [coreCurve, wave] using hexp 0 i s) hbands.eq_of_apply_eq
    (fun i => hzeros i _ (hcosφ i)) zero_lt_one hU
  filter_upwards [Ioo_mem_nhdsGT (lt_min hτ (by norm_num : (0 : ℝ) < 1 / 32))] with η hη
  have hη16 : η ∈ Ioc 0 (1 / 16) :=
    ⟨hη.1, by linarith [hη.2.trans_le (min_le_right τ (1 / 32))]⟩
  refine ⟨hη16, fun hc hx h3 => ?_⟩
  have hητ : η < τ := hη.2.trans_le (min_le_left _ _)
  have hwave : ∀ s, wave (0, η) s = η * Real.cos s := fun s => by simp [wave]
  have hsign : ∀ i, wave (0, η) (φ₀ i - η') * wave (0, η) (φ₀ i + η') < 0 := fun i => by
    have hsin : 0 < Real.sin η' :=
      Real.sin_pos_of_pos_of_lt_pi hη'.1 (hη'.2.trans_lt (by linarith [Real.pi_gt_three]))
    have hsq : Real.sin (φ₀ i) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (φ₀ i), hcosφ i]
    rw [hwave, hwave, Real.cos_sub (φ₀ i) η', Real.cos_add (φ₀ i) η', hcosφ i]
    nlinarith [mul_pos (mul_pos hη.1 hη.1) (mul_pos hsin hsin)]
  have key : ∀ i k, ∀ s ∈ Icc (φ₀ i - η') (φ₀ i + η'), ∀ t : ℝ, |t| < 1 →
      B.band i (s, t) ≠ topPoint B.band 0 (0, η) k := by
    intro i k s hs t ht heq
    rw [topPoint, B.topAngle_translate hη.1,
      show wave 0 (topAngle B.band 0 (0, 1) k) = 0 by simp [wave]] at heq
    obtain rfl := hbands.eq_of_apply_eq i k (s, t) (topAngle B.band 0 (0, 1) k, 0) ht
      (by simp) heq
    obtain ⟨-, m, hm⟩ := (hbands.isBand i).injective (s, t) (topAngle B.band 0 (0, 1) i, 0) ht
      (by simp) heq
    simp only at hm
    obtain ⟨hs1, hs2⟩ := hs
    have hη1 : η' ≤ 1 := hη'.2
    simp only [hφ₀] at hs1 hs2
    have hπ := Real.pi_gt_three
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith
    · push_cast at hm
      linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith
  obtain ⟨-, T, e, hT, hTU, he, hH⟩ := htr (fun _ => wave (0, η))
    (fun _ => (contDiff_wave _).differentiable (by simp)) (fun _ => periodic_wave _)
    (fun _ s => by
      rw [hwave, abs_mul, abs_of_pos hη.1]
      exact (mul_le_of_le_one_right hη.1.le (Real.abs_cos_le_one s)).trans_lt hητ)
    (fun _ s => by
      rw [funext hwave, deriv_const_mul_field, Real.deriv_cos, abs_mul, abs_of_pos hη.1, abs_neg]
      exact (mul_le_of_le_one_right hη.1.le (Real.abs_sin_le_one s)).trans_lt hητ)
    hsign (B.translateCurve η)
    (Diag.isCurveFamily_of_isSmoothEmbedding (hc 3).isSmoothEmbedding (hc 3).disjoint)
    (fun i s => hexp (0, η) i s)
    (hx 0 3 (by decide)) (hx 1 3 (by decide))
    (SymmetricProductSpace.mk (topPoint B.band 0 (0, η))) _ rfl
    fun i s hs k => ⟨key i k s hs 0 (by simp), key i k s hs _ (by
      rw [hwave, abs_mul, abs_of_pos hη.1]
      linarith [mul_le_of_le_one_right hη.1.le (Real.abs_cos_le_one s), hη16.2])⟩
  exact ⟨T, e, hT, hTU, he, hH⟩

end SlideBase

end FloerAnalysis.HS
