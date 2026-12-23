/-
A triple with a local modification is compatible.
-/
import Canon.Lemmas.CGP.Modification.ClassUnique
import Canon.Lemmas.Checks.RibbonGraph.Meridian.FreelyHomotopic
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# A triple with a local modification is compatible

Let `(T', ω')` be a local modification of `(T, ω)` in the image of a cube, in a Hausdorff
3-manifold.  In the image of the cube `T` is an arc of one edge, without coupons, so no edge of `T`
lies in it.  Every edge of `T` therefore has a meridian away from it, which is a meridian of an edge
of `T'` with the same colour, and on which `ω` and `ω'` agree.  As `(X, T', ω')` is compatible, so
is `(X, T, ω)`.

* `CGP.exists_strand_notMem`: no edge of `T` lies in the image of the cube.
* `CGP.IsProjectiveModification.isCompatible_left`: the triple `(X, T, ω)` is compatible.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set

noncomputable section

namespace CGP

/-- A continuous function on `[0, 1]` with equal values at the two ends takes some value at two
points which are not these ends. -/
theorem exists_eq_of_closed {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1)) (h01 : h 0 = h 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, h s = h t ∧ s ≠ t ∧ |s - t| ≠ 1 := by
  by_cases h2 : h 0 = h (1 / 2)
  · exact ⟨0, by norm_num, 1 / 2, by norm_num, h2, by norm_num, by norm_num [abs_of_neg]⟩
  have hm : ∀ a b : ℝ, (a + b) / 2 ∈ uIcc a b := fun a b => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      constructor <;> linarith
    · rw [uIcc_of_ge h]
      constructor <;> linarith
  have h1 := intermediate_value_uIcc (f := h) (a := 0) (b := 1 / 2)
    (hc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num)))
    (hm (h 0) (h (1 / 2)))
  have h3 := intermediate_value_uIcc (f := h) (a := 1) (b := 1 / 2)
    (hc.mono (by rw [uIcc_of_ge (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl))
    (hm (h 1) (h (1 / 2)))
  obtain ⟨s, hs, hs'⟩ := h1
  obtain ⟨t, ht, ht'⟩ := h3
  rw [uIcc_of_le (by norm_num)] at hs
  rw [uIcc_of_ge (by norm_num)] at ht
  refine ⟨s, ⟨hs.1, hs.2.trans (by norm_num)⟩, t, ⟨le_trans (by norm_num) ht.1, ht.2⟩,
    by rw [hs', ht', h01], fun e => ?_, fun e => ?_⟩
  · have e1 : s = 1 / 2 := le_antisymm hs.2 (e ▸ ht.1)
    rw [e1] at hs'
    exact h2 (by linarith)
  · have e1 : s = 0 := by
      rcases abs_cases (s - t) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [e1] at hs'
    exact h2 (by linarith)

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-- If a graph without ends is a vertical ribbon in the image of the cube, then none of its edges
lies there: an edge with ends is attached to coupons, which are elsewhere, and an annulus does not
fit into an arc. -/
theorem exists_strand_notMem [T2Space X] (D : InManifold.Drawing (WeightModuleB r) o)
    (ρ : Fin D.diagram.graph.ribbons) {β : ℝ × ℝ × ℝ → X} (hβ : ContinuousOn β cube)
    (hinj : InjOn β cube) {P : WeightModuleB r}
    (h : ManifoldFigure.part D.graph.figure (β '' cube) = Figure.image (𝓡∂ (2 + 1)) β
      (RibbonDiagramB.figure (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))))) :
    ∃ s ∈ Ioo (0 : ℝ) 1, D.chart (D.diagram.strand ρ s) ∉ β '' cube := by
  by_contra hcon
  push Not at hcon
  set K := β '' cube with hK
  have hcube : IsCompact cube := cube_eq_Icc ▸ isCompact_Icc
  have hKc : IsClosed K := (hcube.image_of_continuousOn hβ).isClosed
  have hc : ContinuousOn (fun s => D.chart (D.diagram.strand ρ s)) (Icc 0 1) :=
    D.continuousOn_chart.comp (D.diagram.strand_contDiff ρ).continuous.continuousOn
      fun s hs => D.strand_mem_nhd ρ hs
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, D.chart (D.diagram.strand ρ s) ∈ K := by
    intro s hs
    have h1 := ContinuousOn.image_closure (f := fun s => D.chart (D.diagram.strand ρ s))
      (s := Ioo (0 : ℝ) 1) (by rwa [closure_Ioo zero_ne_one])
    rw [closure_Ioo zero_ne_one] at h1
    exact hKc.closure_subset_iff.2 (image_subset_iff.2 hcon) (h1 ⟨s, hs, rfl⟩)
  -- no base of the ribbon lies on a coupon
  have hcoupon : ∀ c top, (ρ, false) ∉ D.diagram.graph.legs c top := by
    intro c top hleg
    obtain ⟨x, hx, hx', -⟩ := D.diagram.exists_isLegAt hleg
    have hq : (x, level top) ∈ unitSquare := by
      cases top <;> simp [unitSquare, level, hx.1.le, hx.2.le]
    have h0 : D.chart (D.diagram.plaque c (x, level top)) ∈ K := by
      rw [← hx']
      exact hall _ (by simp [level])
    have hw : ((D.chart ∘ unitSquare.domRestrict (D.diagram.plaque c),
        Arrow.mk (D.diagram.colouring.coupon c)) : (unitSquare → X) × Arrow (WeightModuleB r)) ∈
          (ManifoldFigure.part D.graph.figure K).2 :=
      ⟨⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩, _, ⟨⟨_, hq⟩, rfl⟩, h0⟩
    rw [h] at hw
    obtain ⟨w₀, hw₀, -⟩ := hw
    exact hw₀
  have hann : D.diagram.graph.annular ρ = true := by
    by_contra hf
    have hfree : D.diagram.graph.IsFree (ρ, false) := ⟨by simpa using hf, hcoupon⟩
    obtain ⟨top, a, ha, -⟩ := D.diagram.free_end _ hfree
    rw [ite_self, Boundary.empty_pts] at ha
    exact absurd ha (by simp)
  -- the height of the points of the ribbon in the cube
  have hline : ∀ t : Icc (0 : ℝ) 1, ((1 / 2 : ℝ), (1 / 2 : ℝ), (t : ℝ)) ∈ cube := fun t =>
    ⟨by norm_num [unitSquare], t.2⟩
  let j : Icc (0 : ℝ) 1 → X := fun t => β (1 / 2, 1 / 2, t)
  have hj : Topology.IsClosedEmbedding j :=
    (hβ.comp_continuous (by fun_prop) hline).isClosedEmbedding fun t t' htt =>
      Subtype.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hinj (hline t) (hline t') htt))
  have hex : ∀ s : Icc (0 : ℝ) 1, ∃ t, j t = D.chart (D.diagram.strand ρ s) := by
    intro s
    have hs : D.chart (D.diagram.strand ρ s) ∈ D.graph.support :=
      (D.isEdge ρ).subset_support ⟨_, ⟨s, s.2, rfl⟩, rfl⟩
    obtain ⟨p, hp, hpe⟩ := (mem_support_iff_of_part_eq_image h).1 ⟨hs, hall s s.2⟩
    rcases hp with ⟨z, ⟨a, ha, t, ht, c, -, d, -, e, rfl⟩, rfl⟩ | hp
    · rw [show a = ((1 / 2, 1 / 2), (1, 0), P, true) from ha] at hpe
      exact ⟨⟨t, ht⟩, hpe⟩
    · obtain ⟨w, hw, -⟩ := mem_iUnion₂.1 hp
      exact hw.elim
  choose k hk using hex
  have hkc : Continuous k := by
    rw [hj.isEmbedding.continuous_iff]
    have e : j ∘ k = fun s : Icc (0 : ℝ) 1 => D.chart (D.diagram.strand ρ s) := funext hk
    rw [e]
    exact hc.comp_continuous continuous_subtype_val fun s => s.2
  obtain ⟨s, hs, t, ht, hst, hne, habs⟩ := exists_eq_of_closed
    (h := fun s => (k (projIcc 0 1 zero_le_one s) : ℝ))
    (by fun_prop) (by
      have e : D.diagram.strand ρ 1 = D.diagram.strand ρ 0 := by
        simpa using (D.diagram.annular_periodic ρ hann).1 0
      have e' : k (projIcc 0 1 zero_le_one 0) = k (projIcc 0 1 zero_le_one 1) := by
        refine hj.injective ?_
        rw [hk, hk, projIcc_left, projIcc_right, e]
      exact congrArg Subtype.val e')
  have h1 : D.chart (D.diagram.strand ρ s) = D.chart (D.diagram.strand ρ t) := by
    have e := congrArg j (Subtype.ext hst)
    rwa [hk, hk, projIcc_of_mem _ hs, projIcc_of_mem _ ht] at e
  rcases (D.diagram.strand_injective ρ ρ s t hs ht
    (D.injOn_chart (D.strand_mem_nhd ρ hs) (D.strand_mem_nhd ρ ht) h1)).2 with h2 | ⟨-, h2⟩
  exacts [hne h2, habs h2]

/-- **A triple with a local modification is compatible.**  If `(X, T', ω')` is a local modification
of `(X, T, ω)`, in a Hausdorff manifold, the class `ω` too takes on the meridians of every edge the
degree of its colour. -/
theorem IsProjectiveModification.isCompatible_left [T2Space X]
    {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') : IsCompatible r T w := by
  obtain ⟨P, W, α, f, g, N, β, -, -, -, -, hcube, hβ, hinj, -, h1, -, h3, ⟨ι, ι', hι, hι', heq⟩,
    hcomp⟩ := h
  rintro e Y ⟨D, ρ, rfl, rfl, rfl⟩ μ hμ
  have hβ' : ContinuousOn β cube := hβ.continuousOn.mono hcube
  have hKc : IsClosed (β '' cube) :=
    ((cube_eq_Icc ▸ isCompact_Icc : IsCompact cube).image_of_continuousOn hβ').isClosed
  obtain ⟨s, hs, hsK⟩ := exists_strand_notMem D ρ hβ' (hinj.mono hcube) h1
  -- a small disc across the edge, away from the cube
  obtain ⟨u, v, hdisc, hdet, hU⟩ := D.diagram.exists_transverse_disc_at ρ hs
    (D.continuousOn_chart.isOpen_inter_preimage D.isOpen_nhd hKc.isOpen_compl)
    ⟨D.strand_mem_nhd ρ (Ioo_subset_Icc_self hs), hsK⟩
  obtain ⟨μ₀, hμ₀, hμ₀'⟩ := D.exists_isMeridian_of_isMeridianDisc ⟨s, hs, rfl, hdisc, hdet⟩
    fun x y hxy => (hU x y hxy).1
  rw [Checks.RibbonGraph.evalLoop_eq_of_isMeridian w hμ hμ₀]
  obtain ⟨N₀, β₀, hN₀, hsub, hsm, hinj₀, hpres, hmeet, hβ₀, hstr⟩ :=
    D.exists_embedding_of_flatDisc ρ hs hdisc (fun x y hxy => (hU x y hxy).1) hdet
  have hout : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, β₀ (w.re, w.im, 0) ∉ β '' cube := by
    intro w hw
    rw [hβ₀]
    refine (hU w.re w.im ?_).2
    have h4 : ‖w‖ ^ 2 ≤ 1 := by
      have h5 := mem_closedBall_zero_iff.1 hw
      nlinarith [norm_nonneg w]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h4
  have hz : ∀ z : Circle, (μ₀ z : X) = β₀ ((z : ℂ).re, (z : ℂ).im, 0) := fun z =>
    (hμ₀' z).trans (hβ₀ _ _).symm
  have hdiscK : ∀ z : Circle, (μ₀ z : X) ∉ β '' cube := fun z => by
    rw [hz]
    exact hout _ (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)
  have hsupp := support_subset_union_of_part_compl_eq h3
  -- the same disc gives a meridian of the new graph
  obtain ⟨ν, hν⟩ := hstr 1 (one_smul ℝ _)
  have h0K : β₀ 0 ∉ β '' cube := hout 0 (by simp)
  have hν₁ : _ ∈ (ManifoldFigure.part D.graph.figure (β '' cube)ᶜ).1 := ⟨hν, h0K⟩
  rw [h3] at hν₁
  have hν' := hν₁.1
  obtain ⟨e', hx, he'⟩ := T'.exists_isEdge_of_mem_strands hν'
  let μ' : C(Circle, ↥(T'.support)ᶜ) :=
    ⟨fun z => ⟨μ₀ z, fun hz' => (hsupp hz').elim (μ₀ z).2 (hdiscK z)⟩,
      (continuous_subtype_val.comp μ₀.continuous).subtype_mk _⟩
  have hμ' : T'.IsMeridian e' μ' :=
    ⟨N₀, β₀, hN₀, hsub, hsm, hinj₀, hpres,
      fun w hw hw' => hmeet w hw ((hsupp hw').resolve_right (hout w hw)),
      ⟨_, (0, 0, 1), ν, he', hx, one_pos, hν'⟩, hz⟩
  have key := hcomp e' _ he' μ' hμ'
  -- the two classes agree on it
  let μ₁ : C(Circle, ↥(D.graph.support ∪ β '' cube)ᶜ) :=
    ⟨fun z => ⟨μ₀ z, fun hz' => hz'.elim (μ₀ z).2 (hdiscK z)⟩,
      (continuous_subtype_val.comp μ₀.continuous).subtype_mk _⟩
  have e₁ := congrArg (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (FundamentalGroup.circleLoop μ₁)) heq
  rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map] at e₁
  have e₂ := singularCohomologyB.evalLoop_congr (FundamentalGroup.circleLoop μ₀)
    ((FundamentalGroup.circleLoop μ₁).map ι.continuous)
    (fun t => Subtype.ext (hι (FundamentalGroup.circleLoop μ₁ t)).symm) w
  have e₃ := singularCohomologyB.evalLoop_congr (FundamentalGroup.circleLoop μ')
    ((FundamentalGroup.circleLoop μ₁).map ι'.continuous)
    (fun t => Subtype.ext (hι' (FundamentalGroup.circleLoop μ₁ t)).symm) w'
  rw [e₂, e₁, ← e₃]
  exact key

end CGP
