/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandTranslate
import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.TriangleUnit
import Canon.Lemmas.FloerApplications.Based.Signs.Translate.Proofs.Counts
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandMeets
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandSmallCount

/-!
# The counts of small translates, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandSmallCount`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Metric Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold Real ENNReal

noncomputable section

namespace FarFloer.Based.Isotopy

open FloerAnalysis FloerAnalysis.Isotopy

variable {D : BasedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- The parametrised graph of a small wave with a phase. -/
private theorem bandCurve_exp_phase {K : Set D.Surface} (hG : IsBandFamily K G) (η φ : ℝ)
    (i : Fin D.d) (s : ℝ) :
    bandCurve G (η * Real.cos φ, -(η * Real.sin φ)) i (Circle.exp s) =
      G i (s, η * Real.sin (s - φ)) := by
  have hper : Periodic (waveGraph G (η * Real.cos φ, -(η * Real.sin φ)) i) (2 * π) := fun t => by
    simp only [waveGraph, periodic_wave _ t, (hG.isBand i).periodic]
  rw [bandCurve, Manifold.circleDescent_exp hper, waveGraph, Real.sin_sub]
  simp only [wave]
  congr 2
  ring

/-- A point of a band on a graph of a small wave is on the graph in that band. -/
private theorem mem_range_bandCurve {K : Set D.Surface} (hG : IsBandFamily K G) {v : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) {i : Fin D.d} {q : ℝ × ℝ} (hq : |q.2| < 1)
    (h : G i q ∈ circleSet (bandCurve G v)) : G i q ∈ range (bandCurve G v i) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  have hj' := hj
  rw [hG.range_bandCurve] at hj'
  obtain ⟨t, ht⟩ := hj'
  obtain rfl := hG.eq_of_apply_eq j i _ q ((abs_wave_le v t).trans_lt hv) hq ht
  exact hj

/-- **The translate and its regions.**  For all small waves there are a translate of the
generators of the lower circles and the cores, with the triangle domains of a small translate, and
at each generator a set of test points off the circles that holds the basepoints, with one
triangle of the complex structure in the classes that vanish there, of index zero. -/
theorem eventually_translateRegions {r φ η₀ : ℝ} (hη₀ : 0 < η₀)
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀,
      ∃ e : (bandQuadruple (h η hη)).Generator 0 1 ≃ (bandQuadruple (h η hη)).Generator 0 3,
        HS.HasTranslateTriangles ((bandQuadruple (h η hη)).curve 0)
          ((bandQuadruple (h η hη)).curve 1) ((bandQuadruple (h η hη)).curve 3) (range D.w)
          (z : Set D.Surface) (bandTop (h η hη) 0 2).1 e ∧
        ∀ x : (bandQuadruple (h η hη)).Generator 0 1,
          ∃ (τ : Equiv.Perm (Fin D.d)) (K E : Fin D.d → Set D.Surface)
            (Φ : Fin D.d → D.Surface → ℂ) (Ψ : Fin D.d → ℂ → D.Surface)
            (χ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ) (P : Set D.Surface),
            (∀ k, HS.IsTranslateRegion (circleSet D.lower) (D.lower k)
              ((bandQuadruple (h η hη)).curve 1 (τ k)) ((bandQuadruple (h η hη)).curve 3 (τ k))
              (K k) (E k) (Φ k) (Ψ k) (χ k)) ∧
            (∀ k, K k ⊆ G (τ k) '' {q | |q.2| ≤ η ∧ |q.2| < 1}) ∧
            Pairwise (onFun Disjoint K) ∧
            (∀ k, ∀ p ∈ K k, p ∈ circleSet ((bandQuadruple (h η hη)).curve 1) ∪
              circleSet ((bandQuadruple (h η hη)).curve 3) →
              p ∈ range ((bandQuadruple (h η hη)).curve 1 (τ k)) ∪
                range ((bandQuadruple (h η hη)).curve 3 (τ k))) ∧
            x.1 = SymmetricProductSpace.mk (fun k => Ψ k (-Complex.I)) ∧
            (bandTop (h η hη) 0 2).1 = SymmetricProductSpace.mk (fun k => Ψ k (-1)) ∧
            (e x).1 = SymmetricProductSpace.mk (fun k => Ψ k Complex.I) ∧
            range D.w ⊆ P ∧ (⋃ k, K k)ᶜ ⊆ closure P ∧
            (∀ p ∈ P, p ∉ circleSet D.lower ∪ circleSet ((bandQuadruple (h η hη)).curve 1) ∪
              circleSet ((bandQuadruple (h η hη)).curve 3)) ∧
            ∀ p ∈ P, ∀ k, p ∉ K k := by
  have hm := h (η₀ / 2) ⟨half_pos hη₀, half_lt_self hη₀⟩
  set M₁ := bandQuadruple hm
  have hbands := hm.bands
  have hexp₀ : ∀ i s, bandCurve G 0 i (Circle.exp s) = G i (s, 0) := fun i s => by
    have hper : Periodic (waveGraph G (0 : ℝ × ℝ) i) (2 * π) := fun t => by
      simp only [waveGraph, periodic_wave _ t, (hbands.isBand i).periodic]
    rw [bandCurve, Manifold.circleDescent_exp hper, waveGraph]
    simp [wave]
  have hzeros : ∀ i s, Real.sin (s - φ) = 0 → G i (s, 0) ∉ circleSet D.lower := by
    intro i s hs hmem
    refine eq_empty_iff_forall_notMem.1 (hm.no_triple 0 2 (by decide)) (G i (s, 0))
      ⟨⟨hmem, mem_iUnion.2 ⟨i, Circle.exp s, hexp₀ i s⟩⟩, mem_iUnion.2 ⟨i, Circle.exp s, ?_⟩⟩
    exact (bandCurve_exp_phase hbands (η₀ / 2) φ i s).trans (by rw [hs, mul_zero])
  obtain ⟨U, hU, hreg⟩ := HS.exists_bandTranslateRegions (G := G) hbands.isBand
    (a := D.lower) (b := bandCurve G 0) (M₁.isCurveFamily_curve 0) (M₁.isCurveFamily_curve 1)
    (hm.crosses 0) hexp₀ (ψ := φ) hzeros
  have htr := eventually_hasTranslateTriangles (E := (z : Set D.Surface)) z.finite_toSet hη₀ h
    subset_rfl hz (isAdmissibleDiagram_core hm rfl (isAdmissible_bandQuadruple hm))
    (φ₁ := fun i => topAngle G 0 (Real.cos φ, -Real.sin φ) i - π) (fun i => by
      rw [sub_right_comm, Real.sin_sub_pi, sin_topAngle_sub, neg_zero]) hU
  filter_upwards [hreg, htr] with η hr ht hη
  obtain ⟨-, T, e, -, hTU, he, hH⟩ := ht
  set M := h η hη
  have hsmall : |η * Real.cos φ| + |-(η * Real.sin φ)| < 1 := M.small 2
  have htop : (bandTop M 0 2).1 =
      SymmetricProductSpace.mk fun k => G k (topAngle G 0 (Real.cos φ, -Real.sin φ) k - π + π, 0)
      := by
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    show topPoint G 0 (η * Real.cos φ, -(η * Real.sin φ)) k = _
    rw [topPoint, topAngle_scale hη.1, sub_add_cancel]
    simp [wave]
  refine ⟨e, ?_, fun x => ?_⟩
  · rw [htop]
    exact hH
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqx.trans hpx.symm)
  have hmem : ∀ k, p k ∈ range (D.lower k) ∩ range (bandCurve G 0 (τ k)) := fun k =>
    ⟨hp k, by rw [hτ]; exact hq (τ k)⟩
  have hcirc : ∀ k, p k ∈ circleSet D.lower ∩ circleSet (bandCurve G 0) := fun k =>
    ⟨mem_iUnion.2 ⟨k, (hmem k).1⟩, mem_iUnion.2 ⟨τ k, (hmem k).2⟩⟩
  choose K E Φ Ψ χ hR hK hΨx hΨv hΨy using fun k => hr (bandCurve G (η * Real.cos φ,
      -(η * Real.sin φ))) (bandCurve_exp_phase hbands η φ) (τ k) k (p k) (hmem k) (T (p k))
    (hTU _ (hcirc k)).1 ⟨((hTU _ (hcirc k)).2 k).1 (hmem k).1,
      ((hTU _ (hcirc k)).2 (τ k)).2 (hmem k).2⟩
  have hband : ∀ k, ∀ u ∈ K k, ∃ s : ℝ × ℝ, |s.2| < 1 ∧ G (τ k) s = u := fun k u hu => by
    obtain ⟨s, hs, rfl⟩ := hK k hu
    exact ⟨s, hs.2, rfl⟩
  have hclosed : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k =>
    ((hR k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR k).region.inv_continuousOn).isClosed
  refine ⟨τ, K, E, Φ, Ψ, χ, (⋃ k, K k)ᶜ ∩ (⋃ i, ⋃ c, range ((bandQuadruple M).curve i c))ᶜ, hR,
    hK, fun k k' hk => disjoint_left.2 fun u hu hu' => hk ?_, fun k u hu hm' => ?_, ?_, ?_, ?_,
    ?_, ?_, fun u hu => ?_, fun u hu k hk => hu.1 (mem_iUnion.2 ⟨k, hk⟩)⟩
  · obtain ⟨s, hs, rfl⟩ := hband k u hu
    obtain ⟨t, ht, e'⟩ := hband k' _ hu'
    exact τ.injective (hbands.eq_of_apply_eq (τ k') (τ k) t s ht hs e').symm
  · obtain ⟨s, hs, rfl⟩ := hband k u hu
    exact hm'.imp (mem_range_bandCurve hbands (v := 0) (by simp) hs)
      (mem_range_bandCurve hbands hsmall hs)
  · exact hpx.symm.trans (congrArg SymmetricProductSpace.mk (funext fun k => (hΨx k).symm))
  · refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, funext fun k => (hΨy k).trans ?_⟩
    exact (topPoint_eq_orientedBand (hbands.isBand (τ k)) hη.1 φ).symm
  · exact (he x p hp hpx).trans (congrArg SymmetricProductSpace.mk (funext fun k => (hΨv k).symm))
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hu
      obtain ⟨s, hs, e'⟩ := hband k _ hk
      exact hbands.notMem (τ k) s hs (Or.inl (Or.inl ⟨i, e'.symm⟩))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
      exact (bandQuadruple M).w_notMem i j hj
  · exact (bandQuadruple M).dense_compl_curves.open_subset_closure_inter hclosed.isOpen_compl
  · exact fun hc => hu.2 (mem_iUnion.2 (hc.elim (fun hc => hc.elim (fun hc => ⟨0, hc⟩)
      fun hc => ⟨1, hc⟩) fun hc => ⟨3, hc⟩))

/-- **The three pairs.**  For all small third waves the points outside translate regions in the
thin bands meet every region of the pairs of the lower circles, the cores and that wave. -/
theorem eventually_meetsEveryRegion_bandQuadruple {r φ η₀ : ℝ} (hη₀ : 0 < η₀)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (hη : η ∈ Ioo 0 η₀) (τ : Equiv.Perm (Fin D.d))
      (K E : Fin D.d → Set D.Surface) (Φ : Fin D.d → D.Surface → ℂ)
      (Ψ : Fin D.d → ℂ → D.Surface) (χ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ)
      (P : Set D.Surface),
      (∀ k, HS.IsTranslateRegion (circleSet D.lower) (D.lower k)
        ((bandQuadruple (h η hη)).curve 1 (τ k)) ((bandQuadruple (h η hη)).curve 3 (τ k))
        (K k) (E k) (Φ k) (Ψ k) (χ k)) →
      (∀ k, K k ⊆ G (τ k) '' {q | |q.2| ≤ η ∧ |q.2| < 1}) → (⋃ k, K k)ᶜ ⊆ closure P →
      MeetsEveryRegion (range ∘ (bandQuadruple (h η hη)).curve 0)
          (range ∘ (bandQuadruple (h η hη)).curve 1) P ∧
        MeetsEveryRegion (range ∘ (bandQuadruple (h η hη)).curve 1)
          (range ∘ (bandQuadruple (h η hη)).curve 3) P ∧
        MeetsEveryRegion (range ∘ (bandQuadruple (h η hη)).curve 0)
          (range ∘ (bandQuadruple (h η hη)).curve 3) P := by
  have hm := h (η₀ / 2) ⟨half_pos hη₀, half_lt_self hη₀⟩
  have hgraph : ∀ (v : ℝ × ℝ) (i : Fin D.d) (s : ℝ),
      bandCurve G v i (Circle.exp s) = waveGraph G v i s := fun v i s => by
    have hper : Periodic (waveGraph G v i) (2 * π) := fun t => by
      simp only [waveGraph, periodic_wave _ t, (hm.bands.isBand i).periodic]
    rw [bandCurve, Manifold.circleDescent_exp hper]
  filter_upwards [HS.eventually_meetsEveryRegion hm.bands.isBand
    (fun i j p q hp hq he => hm.bands.eq_of_apply_eq i j p q hp hq he)
    (Diag.isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding D.lower_disjoint)
    (Diag.isCurveFamily_of_isSmoothEmbedding (hm.isDiagramFamily 0).isSmoothEmbedding
      (hm.isDiagramFamily 0).disjoint)
    (hm.crosses 0) (fun i s => by
      show bandCurve G 0 i (Circle.exp s) = _
      simp [hgraph, waveGraph, wave]) φ] with η he hη τ K E Φ Ψ χ P hR hK hP
  refine he _ (fun i s => ?_) τ K hK (fun k => ⟨E k, Φ k, Ψ k, (hR k).region⟩) P hP
  show bandCurve G (η * Real.cos φ, -(η * Real.sin φ)) i (Circle.exp s) = _
  simp only [hgraph, waveGraph, wave, Real.sin_sub]
  congr 2
  ring

/-- **The counts of small translates.**  For all small waves a band model has a bijection of the
generators with their translates whose triangles avoid the marked points and form no cycle, and
for paths near the complex structure every generic set holds a family with one rigid triangle
from each generator to its translate. -/
theorem eventually_translateCounts {r φ η₀ : ℝ} (hη₀ : 0 < η₀)
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀,
      ∀ Δ : MultiAnalyticData (bandQuadruple (h η hη)),
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
        ∃ e : (bandQuadruple (h η hη)).Generator 0 1 ≃ (bandQuadruple (h η hη)).Generator 0 3,
          HS.HasTranslateTriangles ((bandQuadruple (h η hη)).curve 0)
            ((bandQuadruple (h η hη)).curve 1) ((bandQuadruple (h η hη)).curve 3) (range D.w)
            (z : Set D.Surface) (bandTop (h η hη) 0 2).1 e ∧
          ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
            ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple (h η hη)).curve 0)
                (range ∘ (bandQuadruple (h η hη)).curve 1)
                (range ∘ (bandQuadruple (h η hη)).curve 3)
                Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
              ∃ K, P K ∧ ∀ x, (rigidTriangles (range ∘ (bandQuadruple (h η hη)).curve 0)
                (range ∘ (bandQuadruple (h η hη)).curve 1)
                (range ∘ (bandQuadruple (h η hη)).curve 3) D.w K
                x.1 (bandTop (h η hη) 0 2).1 (e x).1).ncard = 1 := by
  filter_upwards [eventually_translateRegions hη₀ hz h,
    eventually_meetsEveryRegion_bandQuadruple hη₀ h] with η hr hmeet hη
  set N := bandQuadruple (h η hη)
  intro Δ
  obtain ⟨e, hH, hreg⟩ := hr hη
  choose τ K E Φ Ψ χ P hR hband hd ho hx hy hv hw hdense hoff hK using hreg
  have hreg' := fun x => hmeet hη (τ x) (K x) (E x) (Φ x) (Ψ x) (χ x) (P x) (hR x) (hband x)
    (hdense x)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath (p := 4)
    (i := 0) (j := 1) (l := 3) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) 1
  obtain ⟨O, hO, hcount⟩ := Signs.exists_nhds_forall_ncard_translate Δ hH P hw hoff (fun x => by
      obtain ⟨u, hu, -, -, -, huniq⟩ := HS.exists_translateTriangle (N.isCurveFamily_curve 0)
        (N.isCurveFamily_curve 1) (N.isCurveFamily_curve 3) (τ x) (hR x) (hd x) (ho x) (hx x)
        (hy x) (hv x) (hdense x) (hoff x) (hK x)
      obtain ⟨ψ, hψ, hmem⟩ : u ∈ _ := huniq.superset rfl
      exact ⟨ψ, u, hψ, hmem⟩)
    fun x J hJ hlim L hL hLlim => Signs.eventually_ncard_translateTriangle Δ (p := 4) (i := 0)
      (j := 1) (l := 3) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hfred
      hindex (τ x) (K x) (E x) (Φ x) (Ψ x) (χ x) x (bandTop (h η hη) 0 2)
      (e x) (P x) (hR x) (hd x) (ho x) (hx x) (hy x) (hv x) (hw x) (hdense x) (hoff x) (hK x)
      (isAdmissible_bandQuadruple (h η hη)) (hreg' x).1 (hreg' x).2.1 (hreg' x).2.2 J hJ hlim L
      hL hLlim
  exact ⟨O, hO, e, hH, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ => hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃⟩

end FarFloer.Based.Isotopy

end
