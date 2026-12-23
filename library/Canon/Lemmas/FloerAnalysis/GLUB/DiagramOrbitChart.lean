/-
Charts of the orbit spaces of index two on a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscSections
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GLUA.FibreInverse
import Canon.Lemmas.FloerAnalysis.GLUA.RegularInChart
import Canon.Lemmas.FloerAnalysis.GLUB.OrbitChart
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.ZeroDisc

/-!
# Charts of the orbit spaces of index two on a diagram

A chart family along a disc, moved by a smooth field close to the section of the disc, is a chart
family in which the section is small.  On a pointed diagram regular discs of a class of index two
therefore give charts of `M(φ) / ℝ` on the line.

## Main results

* `FloerAnalysis.GLUB.exists_small_chart`: a chart family in which the disc is a small section.
* `FloerAnalysis.GLUB.exists_chart_of_index_two`: the chart of the orbit space.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter
open HeegaardFloer (strip realVectors IsWhitneyDisk WhitneyClass IsMaslovIndex moduliSpace)

noncomputable section

namespace FloerAnalysis.GLUB

section General

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **Recentring a chart family.**  A disc that is a section of a chart family is a section of
norm less than half the radius in the family moved by a smooth field close to it. -/
theorem exists_small_chart (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : TR.StripSections d p}
    (hξ : TR.IsSectionOf Φ ρ ξ u) :
    ∃ Φ' Ψ' V' W' ρ' R', TR.IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R' ∧
      ∃ ξ' : TR.StripSections d p, TR.IsSectionOf Φ' ρ' ξ' u ∧
        ∃ r, 2 * r < ρ' ∧ ∀ q, ‖CR.rep ξ' q‖ ≤ r := by
  obtain ⟨r₀, hr₀, hle⟩ := hξ.1
  have hr0 : 0 ≤ r₀ := (norm_nonneg _).trans (hle ((0 : ℝ), 0))
  set m := (ρ - r₀) / 4 with hm_def
  have hm : 0 < m := by linarith
  have hΨu : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r₀ := fun q hq =>
    ⟨(hξ.eq_inverse h hq).1, (hξ.eq_inverse h hq).2.symm ▸ hle q⟩
  have hf := TR.contMDiffOn_stripForm_of_smooth hsm
  have hstat : ∀ (q : (ℝ × ℝ) × X) (t : ℝ), q ∈ W →
      ((q.1.1, t), Ψ q) ∈ V ∧ Φ (q.1, Ψ q) = Φ ((q.1.1, t), Ψ q) →
      ((q.1.1, t), q.2) ∈ W ∧ Ψ q = Ψ ((q.1.1, t), q.2) := fun q t hq ⟨hV, he⟩ => by
    obtain ⟨hW, hi⟩ := h.left_inv _ hV
    rw [← he, (h.right_inv q hq).2] at hW hi
    exact ⟨hW, hi.symm⟩
  have hzero : ∀ q ∈ strip, ∀ z, Φ (q, 0) = z → (q, z) ∈ W ∧ Ψ (q, z) = 0 := fun q hq z hz => by
    have hi := h.left_inv (q, 0) (h.subset_source ⟨hq, mem_ball_self h.radius_pos⟩)
    rwa [hz] at hi
  obtain ⟨R₀, hR₀, hη'⟩ := GLUA.exists_recentering h.isOpen_target h.contMDiffOn_inverse hf
    (x := x) (y := y) (R := R) (fun q hq => (hΨu q hq).1)
    (fun t => by
      have h0 : ((0 : ℝ), t) ∈ strip := ⟨by simp, mem_univ _⟩
      have h1 : ((1 : ℝ), t) ∈ strip := ⟨by simp, mem_univ _⟩
      exact ⟨(h.edge_zero t _ (mem_ball_zero_iff.2 ((hΨu _ h0).2.trans_lt hr₀))).1
          ((h.right_inv _ (hΨu _ h0).1).2.symm ▸ StripDisc.stripForm_mem_of_zero hu t),
        (h.edge_one t _ (mem_ball_zero_iff.2 ((hΨu _ h1).2.trans_lt hr₀))).1
          ((h.right_inv _ (hΨu _ h1).1).2.symm ▸ StripDisc.stripForm_mem_of_one hu t)⟩)
    (fun q z t hq ht hW => hstat (q, z) t hW
      (h.static_pos _ t (h.right_inv _ hW).1 hq ht))
    (fun q z t hq ht hW => hstat (q, z) t hW
      (h.static_neg _ t (h.right_inv _ hW).1 hq ht))
    (fun q hq hR => hzero q hq y (h.zero_pos q
      (h.subset_source ⟨hq, mem_ball_self h.radius_pos⟩) hR))
    (fun q hq hR => hzero q hq x (h.zero_neg q
      (h.subset_source ⟨hq, mem_ball_self h.radius_pos⟩) hR))
    (fun U hU => by
      obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hU
      exact ⟨T, fun q hq hqT => hT ⟨hq.1, hqT⟩⟩)
    (fun U hU => by
      obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hU
      exact ⟨T, fun q hq hqT => by simpa using hT (x := (q.1, -q.2)) ⟨hq.1, le_neg_of_le_neg hqT⟩⟩)
    hm
  obtain ⟨η, hη, hreal, hη0, hclose⟩ := hη' (R₀ + 1) (lt_add_one _)
  have hRR : R ≤ R₀ + 1 := by linarith
  have hvan : ∀ q : ℝ × ℝ, R₀ + 1 < q.2 ∨ q.2 < -(R₀ + 1) → η q = 0 := fun q hq =>
    hη0 q (hq.elim (fun hq => hq.le.trans (le_abs_self _))
      fun hq => (by linarith : R₀ + 1 ≤ -q.2).trans (neg_le_abs _))
  have hbound : ∀ q ∈ strip, ∀ v ∈ ball (0 : Fin d → ℂ) (3 * m), v + η q ∈ ball 0 ρ :=
    fun q hq v hv => mem_ball_zero_iff.2 (by
      have := norm_le_norm_add_norm_sub' (η q) (Ψ (q, stripForm u q))
      linarith [norm_add_le v (η q), mem_ball_zero_iff.1 hv, hclose q hq, (hΨu q hq).2])
  set T : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (q.1, q.2 + η q.1) with hT
  have hTs : ContDiff ℝ ∞ T :=
    contDiff_fst.prodMk (contDiff_snd.add (hη.comp contDiff_fst))
  have hreq : ∀ a v : Fin d → ℂ, a ∈ realVectors d →
      (v + a ∈ realVectors d ↔ v ∈ realVectors d) := fun a v ha =>
    forall_congr' fun k => by simp [ha k]
  have hchart : TR.IsDiscChart Tα Tβ x y (Φ ∘ T) (fun q => Ψ q - η q.1) (T ⁻¹' V) W (3 * m)
      (R₀ + 1) :=
    { radius_pos := by linarith
      time_nonneg := h.time_nonneg.trans hRR
      isOpen_source := h.isOpen_source.preimage hTs.continuous
      isOpen_target := h.isOpen_target
      subset_source := fun q hq => h.subset_source ⟨hq.1, hbound _ hq.1 _ hq.2⟩
      contMDiffOn := h.contMDiffOn.comp hTs.contMDiff.contMDiffOn fun q hq => hq
      isInvertible := fun q hq => by
        refine GLUA.isInvertible_fibreDeriv (F := fun q => Ψ q - η q.1) h.isOpen_target
          (h.contMDiffOn_inverse.sub (hη.contMDiff.comp contMDiff_fst).contMDiffOn)
          (((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).comp q
            hTs.contMDiff.contMDiffAt).mdifferentiableAt (by simp)) (h.left_inv _ hq).1 ?_
        filter_upwards [(Continuous.prodMk_right q.1).continuousAt.preimage_mem_nhds
          ((h.isOpen_source.preimage hTs.continuous).mem_nhds hq)] with v hv
        simp [hT, (h.left_inv (q.1, v + η q.1) hv).2]
      contMDiffOn_inverse :=
        h.contMDiffOn_inverse.sub (hη.contMDiff.comp contMDiff_fst).contMDiffOn
      left_inv := fun q hq => ⟨(h.left_inv _ hq).1,
        by simp [hT, (h.left_inv (q.1, q.2 + η q.1) hq).2]⟩
      right_inv := fun q hq => by simpa [hT] using h.right_inv q hq
      static_pos := fun q t hq h1 h2 => by
        simpa [hT, hvan q.1 (Or.inl h1), hvan (q.1.1, t) (Or.inl h2)] using
          h.static_pos (T q) t hq (hRR.trans_lt h1) (hRR.trans_lt h2)
      static_neg := fun q t hq h1 h2 => by
        simpa [hT, hvan q.1 (Or.inr h1), hvan (q.1.1, t) (Or.inr h2)] using
          h.static_neg (T q) t hq (show q.1.2 < -R by linarith) (by linarith)
      zero_pos := fun q hq h1 => by
        have hq' : (q, (0 : Fin d → ℂ) + η q) ∈ V := hq
        simp only [hvan q (Or.inl h1), add_zero] at hq'
        simpa [hT, hvan q (Or.inl h1)] using h.zero_pos q hq' (hRR.trans_lt h1)
      zero_neg := fun q hq h1 => by
        have hq' : (q, (0 : Fin d → ℂ) + η q) ∈ V := hq
        simp only [hvan q (Or.inr h1), add_zero] at hq'
        simpa [hT, hvan q (Or.inr h1)] using h.zero_neg q hq' (by linarith)
      edge_zero := fun t v hv =>
        (h.edge_zero t _ (hbound _ ⟨by simp, mem_univ _⟩ v hv)).trans (hreq _ v (hreal t).1)
      edge_one := fun t v hv =>
        (h.edge_one t _ (hbound _ ⟨by simp, mem_univ _⟩ v hv)).trans (hreq _ v (hreal t).2) }
  have hsmall : ∀ q ∈ strip, ‖Ψ (q, stripForm u q) - η q‖ ≤ m := fun q hq =>
    (norm_sub_rev _ _).trans_le (hclose q hq).le
  obtain ⟨ξ', hξ', hrep⟩ := GLUA.exists_isSectionOf (p := p) hchart hu hf hends (r := m)
    (by linarith) fun q hq => ⟨(hΨu q hq).1, hsmall q hq⟩
  refine ⟨_, _, _, _, _, _, hchart, ξ', hξ', m, by linarith, fun q => ?_⟩
  by_cases hq : q ∈ strip
  · rw [hrep hq]
    exact hsmall q hq
  · rw [CR.rep_of_notMem ξ' hq, norm_zero]
    exact hm.le

end General

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : A.PathsOf}
  {x z : D.Generator} {φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1}

/-- **Charts of the orbit space in index two.**  If the discs of the class `φ` of index two are
regular, smooth up to the edges and have exponential ends, every point of `M(φ) / ℝ` has a chart
on the line. -/
theorem exists_chart_of_index_two (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : TR.HasDiscIndex A p)
    (hdiscs : ∀ u, TR.IsDisc A J x z u → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 z.1)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (TR.lowerTorus D) (TR.upperTorus D)
      x.1 z.1 φ, TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1 u)
    (m : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (TR.lowerTorus D) (TR.upperTorus D)
      x.1 z.1 φ) :
    ∃ θ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1
      (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1 φ) ℝ, m ∈ θ.source := by
  have := compactSpace_symmetricProduct D
  have := secondCountableTopology_symmetricProduct D
  let := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace D.Surface D.d)
  obtain ⟨u₀, rfl⟩ := (isOpenQuotientMap_mk (x := x.1) (y := z.1)).surjective m
  obtain ⟨hd₀, hcls⟩ := TR.mem_moduliSpace_iff_isDisc.1 u₀.2
  have hne : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (TR.lowerTorus D) (TR.upperTorus D)
      x.1 z.1 φ, ∃ a b, u a ≠ u b := fun u hu => by
    obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 hμ (by norm_num) hd.1 hc
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₁, hξ₁, -⟩ := hreg u₀.1 u₀.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hD, ξ₀, hξ₀, r, hr, hsmall⟩ :=
    exists_small_chart hD₀ hd₀.1 (hdiscs _ hd₀).1 (hdiscs _ hd₀).2 hξ₁
  obtain ⟨hsurj, hfin, hdim⟩ := GLUA.finrank_ker_linearisation_of_isRegularDisc hp hp' hindex
    (n := 2) hμ u₀.2 (hreg u₀.1 u₀.2) hD hξ₀
  have hab := TR.isStripCoeff_const hD (EuclideanSpace ℝ (Fin 0)) J
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ₀) ∈ TR.stripDomain univ ρ :=
    ⟨mem_univ _, hξ₀.1⟩
  refine exists_chart_of_regular_disc hp hp' J.2.1 hne
    (fun u hu => hdiscs u (TR.mem_moduliSpace_iff_isDisc.1 hu).1) hD hab hξ₀ hr hsmall
    (c := 0) ⟨TR.IsDisc.stripMap_eq_zero (F := fun _ : EuclideanSpace ℝ (Fin 0) => J) hD hd₀ hξ₀,
      hsurj⟩ ?_ ?_
  · rw [(GLUA.hasFDerivAt_stripMap_slice hp hp' hab hdom).fderiv]
    exact hdim
  · have hdom' : ∀ᶠ ξ : TR.StripSections D.d p in 𝓝 ξ₀,
        ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ TR.stripDomain (univ : Set _) ρ :=
      (Continuous.prodMk_right _).continuousAt.preimage_mem_nhds
        ((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)
    filter_upwards [hdom', TR.eventually_forall_disc_mem hD hp hp' hd₀.1 hξ₀
      (TR.eventually_class_eq hd₀.1)] with ξ hξ hnear h0
    obtain ⟨v, hv, hhol, hvξ⟩ := TR.exists_disc_of_stripMap_eq_zero
      (J := fun _ : EuclideanSpace ℝ (Fin 0) => J.1) hp hp' hD (c := 0) J.2.1 x.2 z.2 hξ.2 h0
    exact ⟨⟨v, TR.mem_moduliSpace_iff_isDisc.2 ⟨⟨hv, hhol⟩, (hnear v hv hvξ hv).trans hcls⟩⟩, hvξ⟩

end FloerAnalysis.GLUB
