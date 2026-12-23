/-
The picture of the sheared surface.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.CutPicture
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Shift
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.WindowLines

/-!
# The picture of a sheared surface

Pulled back by the shear, the strata of `M` differ from the old ones only on the lines of the
window over `|u| < 1`, where the annulus has moved with the height of the bend.  So a plane motion
of the boundary of the cut carries a picture of the surface to one of the sheared surface.

## Main results

* `Sutured.GoodSurface.Window.Bend.exists_shearPicture`
* `Sutured.DecomposingSurface.exists_planeChart_cutBoundary`: plane charts.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The boundary of the cut has plane charts. -/
theorem DecomposingSurface.exists_planeChart_cutBoundary {S : DecomposingSurface γ} {M' : Type}
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
    [CompactSpace M'] [T2Space M'] {h : M' → M} (hh : IsEmbedding h) (hr : range h = S.cut)
    (x : S.cutBoundary) : ∃ f : ℝ × ℝ → S.cutBoundary, IsOpenEmbedding f ∧ f 0 = x := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M') :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M'
  let β : (𝓡∂ 3).boundary M' ≃ₜ S.cutBoundary :=
    (hh.homeomorphImage ((𝓡∂ 3).boundary M')).trans
      (Homeomorph.setCongr (DecomposingSurface.image_boundary_eq hh hr))
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) (β.symm x)
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq
    (show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)
  let v := e.symm (c (β.symm x))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (c.open_target.preimage e.continuous) v
    (by simp [v, c, mem_preimage, mem_chart_source])
  have hmem : ∀ q, e (v + GoodSurface.squashPlane δ q) ∈ c.target := fun q => hball <| by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (GoodSurface.abs_squashPlane_lt hδ q).1 (GoodSurface.abs_squashPlane_lt hδ q).2
  refine ⟨fun q => β (c.symm (e (v + GoodSurface.squashPlane δ q))),
    DecomposingSurface.isOpenEmbedding_cutBoundary hh hr ?_ ?_, ?_⟩
  · exact β.continuous.comp (c.continuousOn_symm.comp_continuous
      (e.continuous.comp (continuous_const.add (GoodSurface.continuous_squashPlane δ))) hmem)
  · intro q q' h
    have := c.symm.injOn (hmem q) (hmem q') (β.injective h)
    exact (GoodSurface.isOpenEmbedding_squashPlane hδ).injective (add_left_cancel (e.injective
        this))
  · simp [GoodSurface.squashPlane_zero, v, c, c.left_inv (mem_chart_source _ _)]

namespace GoodSurface.Window.Bend

variable {S : DecomposingSurface γ} {W : Window S} (B : W.Bend)

theorem deriv_height_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : deriv B.height u = 0 := by
  have hcl : IsClosed {u | deriv B.height u = 0} :=
    isClosed_eq (B.contDiff_height.continuous_deriv (by simp)) continuous_const
  have hout : ∀ u, 1 < |u| → deriv B.height u = 0 := fun u hu => by
    have : B.height =ᶠ[𝓝 u] fun _ => 0 :=
      ((isOpen_lt continuous_const continuous_abs).eventually_mem hu).mono
        fun y hy => B.height_eq_zero y hy.le
    rw [this.deriv_eq, deriv_const]
  rcases hu.eq_or_lt with h | h
  · have hin : ∀ u ∈ closure {u : ℝ | 1 < |u|}, deriv B.height u = 0 :=
      closure_minimal hout hcl
    refine hin u ?_
    rcases (abs_eq zero_le_one).1 h.symm with rfl | rfl
    · refine closure_mono (show Ioi (1 : ℝ) ⊆ _ from fun y (hy : 1 < y) =>
        lt_of_lt_of_le hy (le_abs_self y)) ?_
      rw [closure_Ioi]
      exact self_mem_Ici
    · refine closure_mono (show Iio (-1 : ℝ) ⊆ _ from fun y (hy : y < -1) =>
        lt_of_lt_of_le (show (1 : ℝ) < -y by linarith) (neg_le_abs y)) ?_
      rw [closure_Iio]
      exact self_mem_Iic
  · exact hout u h

/-- The profiles of the gaps. -/
theorem exists_profiles {J : Type} [Finite J] {lo hi : J → ℝ} (h : ∀ j, lo j < hi j) :
    ∃ a : J → Profile, ∀ j, (∀ u, (a j).level u = 1 - lo j - B.height u) ∧
      (∀ u, (a j).slope u = -deriv B.height u) ∧
      10 * (a j).push * (a j).bend ^ 2 < min (hi j - lo j) 2 := by
  have hsupp : HasCompactSupport B.height := HasCompactSupport.intro (K := Icc (-1) 1) isCompact_Icc
    fun u hu => B.height_eq_zero u (le_of_not_gt fun h => hu (abs_le.1 h.le))
  obtain ⟨K, hK⟩ := ((contDiff_infty_iff_deriv.1 B.contDiff_height).2).lipschitzWith_of_hasCompactSupport
    hsupp.deriv (by simp)
  set k : ℝ := K + 1
  have hk : 1 ≤ k := le_add_of_nonneg_left K.2
  refine ⟨fun j => {
    level := fun u => 1 - lo j - B.height u
    slope := fun u => -deriv B.height u
    bend := k
    push := min (1 / (8 * k)) (min (hi j - lo j) 2 / (20 * k ^ 2))
    hasDerivAt := fun u => by
      simpa using ((B.contDiff_height.differentiable (by simp) u).hasDerivAt).const_sub (1 - lo j)
    lipschitz := fun u v => by
      rw [show -deriv B.height u - -deriv B.height v = deriv B.height v - deriv B.height u by ring,
        abs_sub_comm u v]
      exact (show |_| ≤ (K : ℝ) * |v - u| by
        simpa [Real.dist_eq] using hK.dist_le_mul v u).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
    slope_eq_zero := fun u hu => by rw [B.deriv_height_eq_zero hu, neg_zero]
    push_pos := lt_min (by positivity) (div_pos (lt_min (sub_pos.2 (h j)) two_pos) (by positivity))
    push_mul_bend_le := by
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans_eq ?_
      field_simp }, fun j => ⟨fun _ => rfl, fun _ => rfl, ?_⟩⟩
  have hm : 0 < min (hi j - lo j) 2 := lt_min (sub_pos.2 (h j)) two_pos
  calc 10 * min (1 / (8 * k)) (min (hi j - lo j) 2 / (20 * k ^ 2)) * k ^ 2
      ≤ 10 * (min (hi j - lo j) 2 / (20 * k ^ 2)) * k ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
          (by positivity)
    _ = min (hi j - lo j) 2 / 2 := by field_simp; ring
    _ < _ := half_lt_self hm

omit B in
/-- The lines of a window as lines of a picture. -/
theorem exists_lines (W : Window S) {E : Type} [TopologicalSpace E] (hT : γ.tori = ∅)
    (p : Picture S.cutBoundary E) (hA : p.annuli = S.cutAnnuli) (hP : p.part = S.cutParts)
    (hX : ∀ f : ℝ × ℝ → S.cutBoundary, Continuous f → Injective f → IsOpenEmbedding f) :
    ∃ (J : Type) (_ : Finite J) (lo hi : J → ℝ) (Λ : Lines p J),
      (∀ j, W.IsGap (lo j) (hi j)) ∧ (∀ j, Λ.length j = hi j - lo j) ∧
      (∀ j, Λ.top j = 1 - lo j) ∧
      (∀ j q, (Λ.chart j q : M) = W.chart (gapPoint (lo j) (hi j) q)) ∧
      ∀ x : S.cutBoundary, (x : M) ∈ range W.chart →
        ∃ j q, Λ.chart j q = x ∧ (x : M) = W.chart (gapPoint (lo j) (hi j) q) := by
  obtain ⟨J, hJ, lo, hi, hlt, hends, hfree, hdis, hall⟩ := exists_gaps W.levels W.width_pos
    (fun c hc => W.width_lt_one hc) W.abs_level_le fun c hc c' hc' => W.levels_apart hc hc'
  have hg : ∀ j, W.IsGap (lo j) (hi j) := fun j => ⟨hlt j, (hends j).1, (hends j).2, hfree j⟩
  let f : J → ℝ × ℝ → S.cutBoundary := fun j q => ⟨_, (hg j).mem_cutBoundary q hT⟩
  have hf : ∀ j, IsOpenEmbedding (f j) := fun j => hX _
    ((W.isOpenEmbedding.continuous.comp (continuous_gapPoint _ _)).subtype_mk _)
    fun q q' e => injective_gapPoint (hlt j) (W.isOpenEmbedding.injective (congrArg Subtype.val e))
  have hfd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', e⟩
    have he := congrArg (fun x : EuclideanHalfSpace 3 => x.1 2)
      (W.isOpenEmbedding.injective (congrArg Subtype.val e))
    obtain ⟨a₁, a₂⟩ := (hg i).bounds q
    obtain ⟨b₁, b₂⟩ := (hg j).bounds q'
    rcases hdis i j hij with ⟨h, h₁, h₂⟩ | ⟨h, h₁, h₂⟩
    · linarith [a₂ h₂, b₁ h₁]
    · linarith [a₁ h₁, b₂ h₂]
  -- the thresholds of the old picture
  have hold : ∀ j q, ((f j q ∈ p.annuli ↔ q.2 ∈ Icc 0 (hi j - lo j) ∧
        q.2 ∈ Icc (1 - lo j - 2) (1 - lo j)) ∧
      (f j q ∈ p.part 1 ↔ upperEnd (hi j - lo j) (1 - lo j) ≤ q.2) ∧
      (f j q ∈ p.part (-1) ↔ q.2 ≤ lowerEnd (hi j - lo j) (1 - lo j))) := by
    intro j q
    have h := (hg j).threshold_iffs q (G := 0) (by simp)
    simp only [sub_zero] at h
    rw [← h.1, ← h.2.1, ← h.2.2, hA, hP]
    show (W.chart _ ∈ γ.annuli ↔ _) ∧ (W.chart _ ∈ S.keptPart 1 ↔ _) ∧
      (W.chart _ ∈ S.keptPart (-1) ↔ _)
    rw [W.mem_annuli_iff, S.keptPart_one, S.keptPart_neg_one, mem_union, mem_union, mem_inter_iff,
      mem_inter_iff, and_iff_left ((hg j).mem_cut q), and_iff_left ((hg j).mem_cut q),
      W.mem_rPlus_iff, W.mem_rMinus_iff, abs_le, mem_Icc]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  have hne : ∀ j, 1 - lo j ≠ 0 ∧ 1 - lo j ≠ hi j - lo j + 2 := by
    intro j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (hg j).low with e | ⟨c, hc, e⟩
      · linarith
      · have := W.level_apart_stratum hc (b := 1) (by simp)
        rw [show c - 1 = -W.width by linarith, abs_neg, abs_of_pos W.width_pos] at this
        linarith [W.width_pos]
    · rcases (hg j).high with e | ⟨c, hc, e⟩
      · linarith
      · have := W.level_apart_stratum hc (b := -1) (by simp)
        rw [show c - -1 = W.width by linarith, abs_of_pos W.width_pos] at this
        linarith [W.width_pos]
  refine ⟨J, hJ, lo, hi, ⟨f, fun j => hi j - lo j, fun j => 1 - lo j, hf, hfd,
    fun j => sub_pos.2 (hlt j), fun j => (hne j).1, fun j => (hne j).2, fun j q => (hold j q).1,
    fun j q => (hold j q).2.1, fun j q => (hold j q).2.2⟩, hg, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun x ⟨y, hy⟩ => ?_⟩
  obtain ⟨j, q, hq, -⟩ := W.exists_gapPoint_eq hT hg hall (hy.symm ▸ x.2 : W.chart y ∈ _)
  exact ⟨j, q, Subtype.ext ((congrArg W.chart hq).trans hy), ((congrArg W.chart hq).trans hy).symm⟩

/-- **The picture of the sheared surface.** -/
theorem exists_shearPicture {E : Type} [TopologicalSpace E] (hT : γ.tori = ∅)
    (p : Picture S.cutBoundary E) (hA : p.annuli = S.cutAnnuli) (hP : p.part = S.cutParts)
    (hX : ∀ f : ℝ × ℝ → S.cutBoundary, Continuous f → Injective f → IsOpenEmbedding f)
    (hchart : ∀ x : S.cutBoundary, ∃ f : ℝ × ℝ → S.cutBoundary, IsOpenEmbedding f ∧ f 0 = x) :
    ∃ (ψ : S.cutBoundary ≃ₜ S.cutBoundary)
      (d : ↥((Subtype.val ⁻¹' B.movedPart 1 : Set S.cutBoundary) ∩
        Subtype.val ⁻¹' B.movedPart (-1)) × Icc (-1 : ℝ) 1 → S.cutBoundary),
      IsPlaneMotion ψ ∧ IsEmbedding d ∧ (∀ z, d (z, ⟨0, by norm_num⟩) = z) ∧
      (∀ a, B.shear (d a : M) ∈ γ.annuli → B.shear (a.1 : M) ∈ γ.annuli) ∧
      ψ '' (p.annuli ∪ range p.band) =
        (fun x : S.cutBoundary => B.shear x) ⁻¹' γ.annuli ∪ range d ∧
      ∀ σ, ψ '' (p.part σ \ (p.annuli ∪ range p.band)) =
        Subtype.val ⁻¹' B.movedPart σ \
          ((fun x : S.cutBoundary => B.shear x) ⁻¹' γ.annuli ∪ range d) := by
  have : CompactSpace S.cutBoundary := isCompact_iff_compactSpace.1 S.isCompact_cutBoundary
  obtain ⟨J, hJ, lo, hi, Λ, hg, hlen, htop, hval, hcov⟩ := exists_lines W hT p hA hP hX
  obtain ⟨a, ha⟩ := B.exists_profiles fun j => (hg j).lt
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_shear
  have hsc : Continuous B.shear := hΦ ▸ Φ.continuous
  have hR : ∀ σ : ℤˣ, IsClosed (if σ = 1 then γ.rPlus else γ.rMinus) := fun σ => by
    split_ifs
    exacts [γ.isClosed_rPlus, γ.isClosed_rMinus]
  have hPc : ∀ σ, IsClosed (Subtype.val ⁻¹' B.movedPart σ : Set S.cutBoundary) := fun σ =>
    ((((hR σ).preimage hsc).inter S.isClosed_cut).union (S.isCompact_side σ).isClosed).preimage
      continuous_subtype_val
  -- thresholds after the shear
  have hnew : ∀ j q, (B.shear (Λ.chart j q : M) ∈ γ.annuli ↔
        q.2 ∈ Icc 0 (Λ.length j) ∧ q.2 ∈ Icc ((a j).level q.1 - 2) ((a j).level q.1)) ∧
      ((Λ.chart j q : M) ∈ B.movedPart 1 ↔
        upperEnd (Λ.length j) ((a j).level q.1) ≤ q.2) ∧
      ((Λ.chart j q : M) ∈ B.movedPart (-1) ↔
        q.2 ≤ lowerEnd (Λ.length j) ((a j).level q.1)) := by
    intro j q
    obtain ⟨h₁, h₂, h₃⟩ := (hg j).threshold_iffs q (B.abs_height_le q.1)
    obtain ⟨k₁, k₂, k₃⟩ := B.shear_mem_iffs (gapPoint (lo j) (hi j) q)
    rw [(gapPoint_coords (hg j).lt q).2.1] at k₁ k₂ k₃
    rw [hlen, (ha j).1, ← h₁, ← h₂, ← h₃, hval]
    simp only [movedPart, show ((-1 : ℤˣ) = 1) = False by simp, if_true, if_false, mem_union,
      mem_inter_iff, mem_preimage, (hg j).mem_cut q, and_true, k₁, k₂, k₃]
  refine Λ.exists_shift a ?_ ?_ ?_ hX hchart (fun j u hu => ?_) (fun j u h => ?_)
    (fun j u h => ?_) (fun j => by rw [hlen]; exact (ha j).2.2)
    (A := (fun x : S.cutBoundary => B.shear x) ⁻¹' γ.annuli)
    (P := fun σ => Subtype.val ⁻¹' B.movedPart σ) hPc (fun j q => (hnew j q).1)
    (fun j q => (hnew j q).2.1) (fun j q => (hnew j q).2.2) (fun x hx => ?_)
  · intro σ x hxA hxP hxK
    rw [hA] at hxA ⊢
    simp only [Picture.curves, hP] at hxP hxK ⊢
    exact DecomposingSurface.exists_edgeModel hT hX σ x hxA hxP hxK
  · rw [Picture.curves, hA, hP]
    exact DecomposingSurface.finite_ends hT hX
  · rw [Picture.curves, hA, hP]
    exact fun x hx => (DecomposingSurface.exists_end_isolated hT hX hx.1 hx.2).2
  · rw [(ha j).1, htop, B.height_eq_zero u hu, sub_zero]
  · rw [(ha j).1] at h
    rw [(ha j).2.1, neg_ne_zero]
    rcases (hg j).low with e | ⟨c, hc, e⟩
    · linarith [(abs_le.1 (B.abs_height_le u)).2]
    · exact B.deriv_ne_zero c hc u W.width (abs_of_pos W.width_pos).le
        (by rw [show c + W.width + B.height u = 1 by linarith]; simp)
  · rw [(ha j).1, hlen] at h
    rw [(ha j).2.1, neg_ne_zero]
    rcases (hg j).high with e | ⟨c, hc, e⟩
    · linarith [(abs_le.1 (B.abs_height_le u)).1]
    · exact B.deriv_ne_zero c hc u (-W.width) (by rw [abs_neg, abs_of_pos W.width_pos])
        (by rw [show c + -W.width + B.height u = -1 by linarith]; simp)
  · have hfix : B.shear (x : M) = x := by
      by_cases h : (x : M) ∈ range W.chart
      · obtain ⟨j, q, hq, hx'⟩ := hcov x h
        rw [hx']
        refine B.shear_chart_of_one_le (le_of_not_gt fun hlt => hx j q ?_ hq)
        rwa [(gapPoint_coords (hg j).lt q).2.1] at hlt
      · exact B.shear_of_notMem h
    refine ⟨?_, fun σ => ?_⟩
    · rw [hA]
      show B.shear (x : M) ∈ γ.annuli ↔ (x : M) ∈ γ.annuli
      rw [hfix]
    · rw [hP]
      show (x : M) ∈ B.movedPart σ ↔ (x : M) ∈ S.keptPart σ
      simp only [movedPart, DecomposingSurface.keptPart, mem_union, mem_inter_iff, mem_preimage, hfix]

end GoodSurface.Window.Bend

end Sutured
