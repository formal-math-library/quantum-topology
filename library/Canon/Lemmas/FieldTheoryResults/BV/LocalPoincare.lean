/-
Primitives of smooth forms near a point of the diagonal, with the conditions on the parts.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.PartsChart
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.ModelChart
import Canon.Lemmas.Analysis.ConvexPrimitive

/-!
# The Poincaré lemma near a point of the diagonal

Near a pair `(x₀, x₀)` the boundary is in at most one of the two parts.  A smooth closed form of
positive degree near the pair, zero on the vectors along the parts, is there the derivative of such
a form, the cone primitive in the product chart about the coordinates of the pair.

## Main definitions

* `FieldTheoryResults.BV.chartBox`: a small piece of a chart.
* `FieldTheoryResults.BV.IsChartRadius`: the radii for which it meets only the parts at its centre.

## Main results

* `FieldTheoryResults.BV.exists_isChartRadius`: such radii exist.
* `FieldTheoryResults.BV.exists_localPrimitive`: the primitive.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- The points of the chart at `x₀` with coordinates at distance less than `r` from its centre. -/
def chartBox (x₀ : P.M) (r : ℝ) : Set P.M :=
  (extChartAt (𝓡∂ (n + 1)) x₀).source ∩
    extChartAt (𝓡∂ (n + 1)) x₀ ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r

/-- A radius for which the piece fills the ball in the half space, is small in `V` and meets only
the parts of the boundary on which its centre lies. -/
structure IsChartRadius (V : Set (P.M × P.M)) (x₀ : P.M) (r : ℝ) : Prop where
  pos : 0 < r
  target : ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r ∩ range (𝓡∂ (n + 1)) ⊆
    (extChartAt (𝓡∂ (n + 1)) x₀).target
  subset : chartBox P x₀ r ×ˢ chartBox P x₀ r ⊆ V
  mem_aPart : ∀ x ∈ chartBox P x₀ r, x ∈ P.incl '' P.aPart → x₀ ∈ P.incl '' P.aPart
  mem_bPart : ∀ x ∈ chartBox P x₀ r, x ∈ P.incl '' P.bPart → x₀ ∈ P.incl '' P.bPart

variable {P} {V : Set (P.M × P.M)} {x₀ : P.M} {r : ℝ}

/-- The piece is open. -/
theorem isOpen_chartBox : IsOpen (chartBox P x₀ r) :=
  isOpen_extChartAt_preimage' x₀ isOpen_ball

/-- The two parts have disjoint images. -/
theorem disjoint_image_parts : Disjoint (P.incl '' P.aPart) (P.incl '' P.bPart) :=
  (disjoint_compl_right (a := P.aPart)).image (fun _ _ _ _ h => P.isBoundary.2.1.injective h)
    (subset_univ _) (subset_univ _)

/-- **Small radii exist.** -/
theorem exists_isChartRadius (hV : IsOpen V) (hx : (x₀, x₀) ∈ V) :
    ∃ r, IsChartRadius P V x₀ r := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have hA : IsClosed (P.incl '' P.aPart) :=
    (P.isClopen_aPart.1.isCompact.image P.smooth_incl.continuous).isClosed
  have hB : IsClosed (P.incl '' P.bPart) :=
    (P.isClopen_aPart.compl.1.isCompact.image P.smooth_incl.continuous).isClosed
  obtain ⟨V₁, V₂, hV₁, hV₂, h1, h2, hsub⟩ := isOpen_prod_iff.1 hV x₀ x₀ hx
  have hQ : ∀ S : Set P.M, IsClosed S → ∀ᶠ x in 𝓝 x₀, x ∈ S → x₀ ∈ S := fun S hS => by
    by_cases h : x₀ ∈ S
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [hS.isOpen_compl.mem_nhds h] with x hx hxS using absurd hxS hx
  have hnhds : ∀ᶠ x in 𝓝 x₀, (x ∈ V₁ ∧ x ∈ V₂) ∧ (x ∈ P.incl '' P.aPart → x₀ ∈ P.incl '' P.aPart) ∧
      (x ∈ P.incl '' P.bPart → x₀ ∈ P.incl '' P.bPart) := by
    filter_upwards [hV₁.mem_nhds h1, hV₂.mem_nhds h2, hQ _ hA, hQ _ hB] with x a b c d
      using ⟨⟨a, b⟩, c, d⟩
  have hin : ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] (φ x₀), z ∈ φ.target ∧
      ((φ.symm z ∈ V₁ ∧ φ.symm z ∈ V₂) ∧
        (φ.symm z ∈ P.incl '' P.aPart → x₀ ∈ P.incl '' P.aPart) ∧
        (φ.symm z ∈ P.incl '' P.bPart → x₀ ∈ P.incl '' P.bPart)) := by
    refine Eventually.and (extChartAt_target_mem_nhdsWithin x₀) ?_
    have hc : ContinuousWithinAt φ.symm (range (𝓡∂ (n + 1))) (φ x₀) :=
      (continuousOn_extChartAt_symm x₀ _ (mem_extChartAt_target x₀)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin x₀)
    exact hc.tendsto.eventually (by rwa [extChartAt_to_inv])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hin
  have hb : ∀ x ∈ chartBox P x₀ r, (x ∈ V₁ ∧ x ∈ V₂) ∧
      (x ∈ P.incl '' P.aPart → x₀ ∈ P.incl '' P.aPart) ∧
      (x ∈ P.incl '' P.bPart → x₀ ∈ P.incl '' P.bPart) := fun x hx' => by
    have h := (hball ⟨hx'.2, extChartAt_target_subset_range x₀ (φ.map_source hx'.1)⟩).2
    rwa [φ.left_inv hx'.1] at h
  exact ⟨r, hr, fun z hz => (hball hz).1,
    fun p hp => hsub ⟨(hb _ hp.1).1.1, (hb _ hp.2).1.2⟩,
    fun x hx' => (hb x hx').2.1, fun x hx' => (hb x hx').2.2⟩

variable (P) in
/-- The condition on a form at the pairs, diagonal ones included. -/
def VanishesAlongParts {q : ℕ} (O : Set (P.M × P.M)) (η : P.PairForm q) : Prop :=
  (∀ p ∈ O, p.1 ∈ P.incl '' P.aPart →
    ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      (∀ i, (v i).1 0 = 0) → η p v = 0) ∧
  ∀ p ∈ O, p.2 ∈ P.incl '' P.bPart →
    ∀ v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      (∀ i, (v i).2 0 = 0) → η p v = 0

/-- Along the parts implies at the pairs of distinct points. -/
theorem VanishesAlongParts.vanishesOnParts {q : ℕ} {O : Set (P.M × P.M)} {η : P.PairForm q}
    (h : VanishesAlongParts P O η) : VanishesOnParts P O η :=
  vanishesOnParts_iff.2 ⟨fun z hz _ _ hm v hv => h.1 _ hm ⟨z, hz, rfl⟩ v hv,
    fun z hz _ _ hm v hv => h.2 _ hm ⟨z, hz, rfl⟩ v hv⟩

variable (h : IsChartRadius P V x₀ r)

include h in
/-- Coordinates in the half ball give a point of the piece. -/
theorem IsChartRadius.symm_mem {z : Coord n}
    (hz : z ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r ∩ range (𝓡∂ (n + 1))) :
    (extChartAt (𝓡∂ (n + 1)) x₀).symm z ∈ chartBox P x₀ r := by
  refine ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target (h.target hz), ?_⟩
  show extChartAt (𝓡∂ (n + 1)) x₀ _ ∈ ball _ r
  rw [(extChartAt (𝓡∂ (n + 1)) x₀).right_inv (h.target hz)]
  exact hz.1

include h in
/-- A wall point of the half ball gives a point of the part of its centre. -/
theorem IsChartRadius.symm_mem_part {z : Coord n}
    (hz : z ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r ∩ range (𝓡∂ (n + 1))) (hz0 : z 0 = 0) :
    (x₀ ∈ P.incl '' P.aPart → (extChartAt (𝓡∂ (n + 1)) x₀).symm z ∈ P.incl '' P.aPart) ∧
    (x₀ ∈ P.incl '' P.bPart → (extChartAt (𝓡∂ (n + 1)) x₀).symm z ∈ P.incl '' P.bPart) := by
  have hbd : (extChartAt (𝓡∂ (n + 1)) x₀).symm z ∈ range P.incl := by
    rw [P.isBoundary.2.2.1]
    exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
      ((extChartAt (𝓡∂ (n + 1)) x₀).map_target (h.target hz))).2 (by
        rw [(extChartAt (𝓡∂ (n + 1)) x₀).right_inv (h.target hz)]; exact hz0)
  obtain ⟨y, hy⟩ := hbd
  by_cases hya : y ∈ P.aPart
  · refine ⟨fun _ => ⟨y, hya, hy⟩, fun hb => absurd hb ?_⟩
    exact disjoint_image_parts.notMem_of_mem_left (h.mem_aPart _ (h.symm_mem hz) ⟨y, hya, hy⟩)
  · refine ⟨fun ha => absurd ha ?_, fun _ => ⟨y, hya, hy⟩⟩
    exact disjoint_image_parts.notMem_of_mem_right (h.mem_bPart _ (h.symm_mem hz) ⟨y, hya, hy⟩)

include h in
/-- **The primitive near the pair.** -/
theorem IsChartRadius.exists_localPrimitive {q : ℕ} {τ : P.PairForm (q + 1)}
    (hτ : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) V τ)
    (hτc : ∀ p ∈ V, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) τ p = 0)
    (hτ0 : VanishesOnParts P V τ) :
    ∃ σ : P.PairForm q,
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (chartBox P x₀ r ×ˢ chartBox P x₀ r) σ ∧
      VanishesAlongParts P (chartBox P x₀ r ×ˢ chartBox P x₀ r) σ ∧
      ∀ p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r,
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) σ p = τ p := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  set B := chartBox P x₀ r
  set S₁ := ball (φ x₀) r ∩ range (𝓡∂ (n + 1))
  set S : Set (Coord n × Coord n) := S₁ ×ˢ S₁
  have hS₁ : Convex ℝ S₁ := (convex_ball _ _).inter (𝓡∂ (n + 1)).convex_range
  have hS : Convex ℝ S := hS₁.prod hS₁
  have hu₁ : UniqueDiffOn ℝ S₁ := by
    rw [show S₁ = range (𝓡∂ (n + 1)) ∩ ball (φ x₀) r from inter_comm _ _]
    exact (𝓡∂ (n + 1)).uniqueDiffOn.inter isOpen_ball
  have hu : UniqueDiffOn ℝ S := hu₁.prod hu₁
  have hb₁ : φ x₀ ∈ S₁ := ⟨mem_ball_self h.pos,
    extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)⟩
  have hp : ((φ x₀, φ x₀) : Coord n × Coord n) ∈ S := ⟨hb₁, hb₁⟩
  have hrange : range II = range (𝓡∂ (n + 1)) ×ˢ range (𝓡∂ (n + 1)) := ModelWithCorners.range_prod
  have hSn : ∀ z ∈ S, 𝓝[S] z = 𝓝[range II] z := fun z hz => by
    refine nhdsWithin_eq_nhdsWithin (s := ball (φ x₀) r ×ˢ ball (φ x₀) r) ⟨hz.1.1, hz.2.1⟩
      (isOpen_ball.prod isOpen_ball) ?_
    rw [hrange]
    ext w
    simp only [S, S₁, mem_inter_iff, mem_prod]
    tauto
  have hsymm : ∀ z : Coord n × Coord n,
      (extChartAt II (x₀, x₀)).symm z = (φ.symm z.1, φ.symm z.2) := fun z => by
    rw [extChartAt_prod]; rfl
  have hbox : ∀ z ∈ S, (φ.symm z.1, φ.symm z.2) ∈ B ×ˢ B :=
    fun z hz => ⟨h.symm_mem hz.1, h.symm_mem hz.2⟩
  have htgt : ∀ z ∈ S, z ∈ (extChartAt II (x₀, x₀)).target := fun z hz => by
    rw [extChartAt_prod]; exact ⟨h.target hz.1, h.target hz.2⟩
  set β := Manifold.formInChartB II (x₀, x₀) τ
  have hβw : ∀ z ∈ S, ContDiffWithinAt ℝ ∞ β (range II) z := fun z hz =>
    Manifold.contDiffWithinAt_formInChart (x₀, x₀) (htgt z hz)
      (hτ _ (by rw [hsymm]; exact h.subset (hbox z hz)))
  have hSr : S ⊆ range II := by rw [hrange]; exact prod_mono inter_subset_right inter_subset_right
  have hβ : ContDiffOn ℝ ∞ β S := fun z hz => (hβw z hz).mono hSr
  -- closed, by continuity from the pairs of distinct points
  set e : Coord n := normalVector n
  have hmove : ∀ a ∈ S₁, ∀ᶠ s in 𝓝[>] (0 : ℝ), a + s • e ∈ S₁ := fun a ha => by
    have hc : Tendsto (fun s : ℝ => a + s • e) (𝓝[>] 0) (𝓝 a) := by
      have hcont : Continuous fun s : ℝ => a + s • e := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually (isOpen_ball.mem_nhds ha.1), self_mem_nhdsWithin] with s hs hs0
    refine ⟨hs, ?_⟩
    have h0 := ha.2
    rw [range_modelWithCornersEuclideanHalfSpace] at h0 ⊢
    show 0 ≤ (a + s • e) 0
    have hs0' : (0 : ℝ) < s := hs0
    have ha0 : 0 ≤ a 0 := h0
    simp [e]
    linarith
  have hlim₂ : ∀ {X : Type} [TopologicalSpace X] [T2Space X] (F : Coord n × Coord n → X),
      ContinuousOn F S → ∀ (c : X) (P' : Coord n → Prop),
      (∀ z ∈ S, P' z.1 → z.1 ≠ z.2 → F z = c) → ∀ z ∈ S, P' z.1 → F z = c := by
    intro X _ _ F hF c P' hne z hz hP
    rcases ne_or_eq z.1 z.2 with hz' | hz'
    · exact hne z hz hP hz'
    have hev := hmove _ hz.2
    have hT : Tendsto (fun s : ℝ => ((z.1, z.2 + s • e) : Coord n × Coord n)) (𝓝[>] 0)
        (𝓝[S] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun s hs => ⟨hz.1, hs⟩⟩
      have hcont : Continuous fun s : ℝ => ((z.1, z.2 + s • e) : Coord n × Coord n) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hF z hz).tendsto.comp hT) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hs0
    refine (hne (z.1, z.2 + s • e) ⟨hz.1, hs⟩ hP fun h' => ?_).symm
    have h0 := congrArg (fun w : Coord n => w 0) (h'.symm.trans hz')
    simp [e] at h0
    exact (ne_of_gt hs0) h0
  have hlim₁ : ∀ {X : Type} [TopologicalSpace X] [T2Space X] (F : Coord n × Coord n → X),
      ContinuousOn F S → ∀ (c : X) (P' : Coord n → Prop),
      (∀ z ∈ S, P' z.2 → z.1 ≠ z.2 → F z = c) → ∀ z ∈ S, P' z.2 → F z = c := by
    intro X _ _ F hF c P' hne z hz hP
    exact hlim₂ (fun w => F (w.2, w.1))
      (hF.comp (continuous_swap.continuousOn) fun w hw => ⟨hw.2, hw.1⟩) c P'
      (fun w hw hP' hne' => hne (w.2, w.1) ⟨hw.2, hw.1⟩ hP' hne'.symm) (z.2, z.1) ⟨hz.2, hz.1⟩ hP
  have hdβ : ∀ z ∈ S, extDerivWithin β S z = 0 := by
    have hcont : ContinuousOn (extDerivWithin β S) S :=
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Coord n × Coord n) ℝ).continuous.comp_continuousOn
        ((hβ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderivWithin hu le_rfl)
    intro z hz
    refine hlim₂ _ hcont 0 (fun _ => True) (fun w hw _ hne => ?_) z hz trivial
    have hpt := h.subset (hbox w hw)
    rw [extDerivWithin, fderivWithin_of_mem_nhdsWithin (hSn w hw ▸ self_mem_nhdsWithin) (hu w hw)
      ((hβw w hw).differentiableWithinAt (by simp))]
    refine (Manifold.formInChart_extDeriv_of_differentiableWithinAt (x₀, x₀) (htgt w hw)
      ((hτ _ (by rw [hsymm]; exact hpt)).differentiableWithinAt (by simp))).symm.trans ?_
    show (Manifold.extDeriv II τ ((extChartAt II (x₀, x₀)).symm w)).compContinuousLinearMap _ = 0
    rw [hsymm, hτc _ hpt fun he => hne (φ.symm.injOn (h.target hw.1) (h.target hw.2) he)]
    rfl
  -- the conditions in coordinates
  have hβA : x₀ ∈ P.incl '' P.aPart → ∀ z ∈ S, z.1 0 = 0 →
      ∀ v : Fin (q + 1) → Coord n × Coord n, (∀ i, (v i).1 0 = 0) → β z v = 0 :=
    fun hx z hz hz0 v hv => hlim₂ (fun w => β w v)
      ((ContinuousAlternatingMap.apply ℝ (Coord n × Coord n) ℝ v).continuous.comp_continuousOn
        hβ.continuousOn) 0 (fun a => a 0 = 0)
      (fun w hw hw0 hne => (hτ0.formInChartB_apply_eq_zero (h.target hw.1) (h.target hw.2)
        (h.subset (hbox w hw)) hne).1 ((h.symm_mem_part hw.1 hw0).1 hx) v hv) z hz hz0
  have hβB : x₀ ∈ P.incl '' P.bPart → ∀ z ∈ S, z.2 0 = 0 →
      ∀ v : Fin (q + 1) → Coord n × Coord n, (∀ i, (v i).2 0 = 0) → β z v = 0 :=
    fun hx z hz hz0 v hv => hlim₁ (fun w => β w v)
      ((ContinuousAlternatingMap.apply ℝ (Coord n × Coord n) ℝ v).continuous.comp_continuousOn
        hβ.continuousOn) 0 (fun a => a 0 = 0)
      (fun w hw hw0 hne => (hτ0.formInChartB_apply_eq_zero (h.target hw.1) (h.target hw.2)
        (h.subset (hbox w hw)) hne).2 ((h.symm_mem_part hw.2 hw0).2 hx) v hv) z hz hz0
  -- the primitive
  set θ := ConvexPrimitive.conePrimitive (φ x₀, φ x₀) β
  have hθ : ContDiffOn ℝ ∞ θ S := ConvexPrimitive.contDiffOn_conePrimitive hS hu hp hβ
  have hmem : ∀ p ∈ B ×ˢ B, p ∈ (extChartAt II (x₀, x₀)).source ∧
      extChartAt II (x₀, x₀) p ∈ S := fun p hp' => by
    rw [extChartAt_prod]
    exact ⟨⟨hp'.1.1, hp'.2.1⟩,
      ⟨hp'.1.2, extChartAt_target_subset_range x₀ (φ.map_source hp'.1.1)⟩,
      ⟨hp'.2.2, extChartAt_target_subset_range x₀ (φ.map_source hp'.2.1)⟩⟩
  have hθw : ∀ p ∈ B ×ˢ B, ContDiffWithinAt ℝ ∞ θ (range II) (extChartAt II (x₀, x₀) p) :=
    fun p hp' => (hθ _ (hmem p hp').2).mono_of_mem_nhdsWithin
      (hSn _ (hmem p hp').2 ▸ self_mem_nhdsWithin)
  refine ⟨Manifold.LocalCohomology.chartForm II (x₀, x₀) θ, fun p hp' =>
    Manifold.LocalCohomology.contDiffWithinAt_chartForm (hmem p hp').1 (hθw p hp'),
    ⟨fun p hp' hpA v hv => ?_, fun p hp' hpB v hv => ?_⟩, fun p hp' => ?_⟩
  · have hbd : ∀ x ∈ (P.incl '' P.aPart), x ∈ φ.source → φ x 0 = 0 := by
      rintro _ ⟨y, -, rfl⟩ hy
      exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hy).1 (isBoundaryPoint_incl P y)
    refine ConvexPrimitive.conePrimitive_eq_zero hS hp hβ
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).toLinearMap.comp
        (LinearMap.fst ℝ (Coord n) (Coord n)))
      (hbd x₀ (h.mem_aPart _ hp'.1 hpA) (mem_extChartAt_source x₀))
      (fun y hy hy0 w hw => hβA (h.mem_aPart _ hp'.1 hpA) y hy hy0 w hw) (hmem p hp').2 ?_
      fun i => ?_
    · rw [extChartAt_prod]; exact hbd _ hpA hp'.1.1
    · show (tangentCoordChange II p (x₀, x₀) p (v i)).1 0 = 0
      rw [tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (p := p) (q := (x₀, x₀))
        (z := p) ⟨mem_extChartAt_source _, hp'.1.1⟩ ⟨mem_extChartAt_source _, hp'.2.1⟩]
      obtain ⟨y, -, hy⟩ := hpA
      exact Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero
        (mem_chart_source _ _) (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact hp'.1.1)
        (hy ▸ isBoundaryPoint_incl P y) (hv i)
  · have hbd : ∀ x ∈ (P.incl '' P.bPart), x ∈ φ.source → φ x 0 = 0 := by
      rintro _ ⟨y, -, rfl⟩ hy
      exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hy).1 (isBoundaryPoint_incl P y)
    refine ConvexPrimitive.conePrimitive_eq_zero hS hp hβ
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).toLinearMap.comp
        (LinearMap.snd ℝ (Coord n) (Coord n)))
      (hbd x₀ (h.mem_bPart _ hp'.2 hpB) (mem_extChartAt_source x₀))
      (fun y hy hy0 w hw => hβB (h.mem_bPart _ hp'.2 hpB) y hy hy0 w hw) (hmem p hp').2 ?_
      fun i => ?_
    · rw [extChartAt_prod]; exact hbd _ hpB hp'.2.1
    · show (tangentCoordChange II p (x₀, x₀) p (v i)).2 0 = 0
      rw [tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (p := p) (q := (x₀, x₀))
        (z := p) ⟨mem_extChartAt_source _, hp'.1.1⟩ ⟨mem_extChartAt_source _, hp'.2.1⟩]
      obtain ⟨y, -, hy⟩ := hpB
      exact Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero
        (mem_chart_source _ _) (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact hp'.2.1)
        (hy ▸ isBoundaryPoint_incl P y) (hv i)
  · have hz := (hmem p hp').2
    rw [Manifold.LocalCohomology.extDeriv_chartForm (hmem p hp').1 (hθw p hp')]
    have heq : extDerivWithin θ (range II) (extChartAt II (x₀, x₀) p) =
        β (extChartAt II (x₀, x₀) p) := by
      rw [extDerivWithin, ← fderivWithin_of_mem_nhdsWithin (hSn _ hz ▸ self_mem_nhdsWithin)
        (hu _ hz) ((hθw p hp').differentiableWithinAt (by simp))]
      exact ConvexPrimitive.extDerivWithin_conePrimitive hS hu hp hβ hdβ hz
    rw [Manifold.LocalCohomology.chartForm, heq]
    exact Manifold.LocalCohomology.chartForm_formInChartB (x₀, x₀) τ (hmem p hp').1

end FieldTheoryResults.BV
