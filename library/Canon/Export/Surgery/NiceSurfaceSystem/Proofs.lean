import Canon.Bridge.Proofs.Export.Surgery.LiftedSlides
import Canon.Export.Surgery.NiceSurfaceSystem.Statements
import Canon.Lemmas.Export.Surgery.FingerMove

/-!
# A closed class of systems of curves has a nice one: proof

The charts and sites of the statement are those of the other part of the library, read through the map from
pairs of numbers to the plane.
-/

open Set Function Filter Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Canon.Floer.Heegaard

variable {S : Type} {m k l : ℕ}

/-- A point is off the union of both families of circles when it is off each circle. -/
theorem mem_complement_of_forall_ne [TopologicalSpace S] (α β : Fin m → Circle → S)
    (w : Fin k → S) {x : S} (h : ∀ j u, α j u ≠ x ∧ β j u ≠ x) :
    x ∈ CurveSystem.complement (⟨fun i => range (α i), fun i => range (β i), w⟩ :
      CurveSystem S m k) := by
  rintro (hx | hx) <;> obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
  exacts [(h j u).1 rfl, (h j u).2 rfl]

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {α β : Fin m → Circle → S} {w : Fin k → S} {z : Fin l → S}

/-- The line `y = 0` of a finger chart of the other part of the library lies on a single circle when the
circles are closed and disjoint, and the chart is then an admissible chart for a finger move of
that circle. -/
theorem exists_isFingerChart_of_fingerChart [T2Space S] (hcont : ∀ i, Continuous (β i))
    (hdisj : Pairwise (Disjoint on fun i => range (β i)))
    (χ : CurveSystem.FingerChart (CurveSystem.addBases
      (⟨fun i => range (α i), fun i => range (β i), w⟩ : CurveSystem S m k) z) o.toOther) :
    ∃ j, IsFingerChart o α β (range w ∪ range z) j χ.chart := by
  have htgt : ∀ q, q ∈ χ.chart.target := fun q => χ.target_eq ▸ mem_univ q
  have hbeta : ∀ x ∈ χ.chart.source, x ∈ circleSet β ↔ χ.chart x 1 = 0 := χ.beta_iff
  set γ : ℝ → S := fun x => χ.chart.symm !₂[x, 0]
  have hγs : ∀ x, γ x ∈ χ.chart.source := fun x => χ.chart.map_target (htgt _)
  have hγc : Continuous γ := by
    refine continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := χ.chart.symm)
      (χ.chart.continuousAt_symm (htgt _)) ?_
    exact Continuous.continuousAt (by fun_prop)
  have hγ : ∀ x, ∃ i, γ x ∈ range (β i) := fun x => mem_iUnion.1
    ((hbeta _ (hγs x)).2 (by simp [γ, χ.chart.right_inv (htgt _)]))
  obtain ⟨j, hj⟩ := hγ 0
  have hcl : ∀ i, IsClosed (γ ⁻¹' range (β i)) := fun i =>
    (isCompact_range (hcont i)).isClosed.preimage hγc
  have huniv : γ ⁻¹' range (β j) = univ := by
    refine IsClopen.eq_univ ⟨hcl j, ?_⟩ ⟨0, hj⟩
    have he : (γ ⁻¹' range (β j))ᶜ = ⋃ i ∈ {i | i ≠ j}, γ ⁻¹' range (β i) := by
      ext x
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun hx => ?_, fun ⟨i, hi, hxi⟩ hx => disjoint_left.1 (hdisj hi) hxi hx⟩
      obtain ⟨i, hi⟩ := hγ x
      exact ⟨i, fun e => hx (e ▸ hi), hi⟩
    exact isClosed_compl_iff.1 (he ▸ (toFinite _).isClosed_biUnion fun i _ => hcl i)
  refine ⟨j, ?_⟩
  exact
  { mem_maximalAtlas := χ.isPositive.1
    preservesAt := ((isPositiveChart_iff o χ.chart).1 χ.isPositive).2
    target_eq := χ.target_eq
    disjoint := by
      refine disjoint_left.2 fun x hx h => ?_
      rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have := χ.base_notMem (Fin.castAdd l i)
        exact this (by simpa [CurveSystem.addBases] using hx)
      · have := χ.base_notMem (Fin.natAdd k i)
        exact this (by simpa [CurveSystem.addBases] using hx)
    mem_alpha_iff := χ.alpha_iff
    mem_beta_iff := fun x hx i => by
      have hline : χ.chart x 1 = 0 → x ∈ range (β j) := fun h0 => by
        have he : γ (χ.chart x 0) = x := by
          conv_rhs => rw [← χ.chart.left_inv hx]
          show χ.chart.symm _ = _
          congr 1
          ext k; fin_cases k <;> simp [h0]
        exact he ▸ (eq_univ_iff_forall.1 huniv (χ.chart x 0))
      refine ⟨fun hi => ?_, fun h => h.1 ▸ hline h.2⟩
      have h0 := (hbeta x hx).1 (mem_iUnion.2 ⟨i, hi⟩)
      exact ⟨by_contra fun hne => disjoint_left.1 (hdisj hne) hi (hline h0), h0⟩ }

/-- The domain of a slide site is the domain of the other part of the library. -/
theorem mem_slideDomain_iff (r : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ slideDomain r ↔ Nice.pairEquiv q ∈ bridgeDomain r := Iff.rfl

/-- A slide site of the other part of the library, read on the plane, is an admissible site. -/
theorem isSlideSite_of_slideSite
    (site : CurveSystem.SlideSite (CurveSystem.addBases
      (⟨fun i => range (α i), fun i => range (β i), w⟩ : CurveSystem S m k) z) o.toOther) :
    IsSlideSite o α β (range w ∪ range z) site.src site.over site.width
      (site.map ∘ Nice.pairEquiv) where
  ne := site.src_ne_over
  width_pos := site.width_pos
  width_le := site.width_le
  contMDiffAt q hq :=
    (site.contMDiffAt _ hq).comp q Nice.pairEquiv.contDiff.contMDiff.contMDiffAt
  periodic x y := by simpa using site.periodic x y
  injective_mod p hp q hq he := by
    simpa using site.injective_mod _ hp _ hq he
  preservesAt q hq := by
    refine (Manifold.Orientation.preservesAt_iff_other _ o _ q).2 ?_
    have hd : Canon.differential (𝓡 2) (𝓡 2) (site.map ∘ Nice.pairEquiv) q =
        (Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) site.map (Nice.pairEquiv q)).comp
          (Nice.pairEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) := by
      have h := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡 2) q
        ((site.contMDiffAt _ hq).mdifferentiableAt (by simp))
        (Nice.pairEquiv.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      rw [mfderiv_eq_fderiv, Nice.pairEquiv.fderiv] at h
      exact h
    have he : (Manifold.Orientation.euclidean 2).toFun q = Canon.euclideanOrientation 2 :=
      congrArg (fun p : Canon.ManifoldOrientation _ _ => p.orient q)
        (Manifold.Orientation.toOther_euclidean 2)
    rw [he, hd]
    exact (Canon.preservesOrientation_push Nice.pairEquiv.toLinearEquiv _).comp
      (site.preservesOrientationAt _ hq)
  disjoint := by
    refine disjoint_left.2 ?_
    rintro x ⟨q, hq, rfl⟩ (⟨i, hi⟩ | ⟨i, hi⟩)
    all_goals replace hq : Nice.pairEquiv q ∈ bridgeDomain site.width := hq
    · exact site.base_notMem (Fin.castAdd l i) ⟨_, hq, by simp [CurveSystem.addBases, hi]⟩
    · exact site.base_notMem (Fin.natAdd k i) ⟨_, hq, by simp [CurveSystem.addBases, hi]⟩
  mem_alpha_iff q hq := by
    have h := site.alpha_iff (Nice.pairEquiv q) hq
    have h0 := site.alpha_iff (Nice.pairEquiv !₂[0, q 1])
      (Or.inr (Or.inr ⟨0, by simpa [Nice.pairEquiv_apply] using site.width_pos⟩))
    simp only [CurveSystem.alphaUnion, CurveSystem.addBases, CurveSystem.alpha_triple,
      CurveSystem.beta_triple, CurveSystem.base_triple, Nice.pairEquiv_apply, mem_iUnion, mem_range,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h h0
    simp only [circleSet, comp_apply, Nice.pairEquiv_apply, mem_iUnion, mem_range,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc]
    -- such a site has no point of `α` on its bridge
    constructor
    · intro hm
      exact (h.1 hm).imp_right Or.inl
    · rintro (hm | hm | ⟨⟨h1, h2⟩, hm⟩)
      · exact h.2 (Or.inl hm)
      · exact h.2 (Or.inr hm)
      · rcases h0.1 hm with ⟨hlt, -⟩ | ⟨hlt, -⟩ <;> linarith
  notMem_alpha x hx := by
    have h := site.alpha_notMem x hx
    simpa [Nice.pairEquiv_apply, CurveSystem.alphaUnion, CurveSystem.addBases, circleSet] using h
  mem_beta_iff q hq := by
    have h := site.beta_iff (Nice.pairEquiv q) hq
    simpa [Nice.pairEquiv_apply, CurveSystem.betaUnion, CurveSystem.addBases, circleSet] using h
  range_src := by
    simp only [Function.comp_apply, Nice.pairEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact site.range_src
  range_over := by
    simp only [Function.comp_apply, Nice.pairEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact site.range_over

/-- The model loop is that of the other part of the library lifted off the line `y = 0`. -/
theorem pairEquiv_slideLoop (r s : ℝ) : Nice.pairEquiv (slideLoop r s) =
    (Slide.loopX r s, 1 / 2 + 4 / 5 * Slide.loopY r s) := by
  refine Prod.ext rfl ?_
  show 1 / 2 + 2 * Real.smoothTransition (2 * Real.sin s / r + 1 / 2) =
    1 / 2 + 4 / 5 * (5 / 2 * Real.smoothTransition (2 * Real.sin s / r + 1 / 2))
  ring

/-- A class of systems of curves on a surface closed under finger moves and slides has a nice
member.

Route: Theorem 1.1 of Sarkar and Wang is the older
`Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_of_closed` (fingers make all regions
polygons, then the algorithm on the map of polygons), carried over by
`Export.exists_isNiceDiagram_of_lifted`: its finger charts and slide sites are admissible here by
`Export.exists_isFingerChart_of_fingerChart` (the line of a chart lies on one of the disjoint
circles) and `Export.isSlideSite_of_slideSite`.  The models of a finger agree by
`Export.IsFingerMove.eventually_mem_range_iff`; the older slid circle runs along the circle that it
replaces, and a diffeomorphism of the surface lifts it to the one here
(`Export.exists_diffeomorph_slideLift`, `Export.pairEquiv_slideLoop`). -/
theorem exists_niceSystem_of_closed_proved {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S) {g k l : ℕ}
    (α₀ β₀ : Fin (g + k - 1) → Circle → S) (w : Fin k → S)
    (hH : IsSurfaceDiagram o g k α₀ β₀ w) (z : Fin l → S)
    (C : (Fin (g + k - 1) → Circle → S) → (Fin (g + k - 1) → Circle → S) → Prop)
    (hdiagram : ∀ α β, C α β → IsSurfaceDiagram o g k α β w ∧
      ∀ i j u, α j u ≠ z i ∧ β j u ≠ z i)
    (hmem : C α₀ β₀)
    (hfinger : ∀ α β, C α β → ∀ (j : Fin (g + k - 1))
      (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))),
      IsFingerChart o α β (range w ∪ range z) j c →
        ∃ α' β', C α' β' ∧ IsFingerMove o α β (range w ∪ range z) j c α' β')
    (hslide : ∀ α β, C α β → ∀ (src ov : Fin (g + k - 1)) (r : ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → S), IsSlideSite o α β (range w ∪ range z) src ov r f →
      ∃ α' β', C α' β' ∧ IsSlidSystem o α β (range w ∪ range z) src ov r f α' β') :
    ∃ α β, C α β ∧ Manifold3.IsNiceDiagram (univ : Set S) α β (range w ∪ range z) := by
  obtain ⟨c, ⟨α, β, hC, rfl⟩, hn⟩ := exists_isNiceDiagram_of_lifted o hH.isOfType hH.basepoint_pos
    w z
    (fun c => ∃ α β, C α β ∧ c = (⟨fun i => range (α i), fun i => range (β i), w⟩ :
      CurveSystem S (g + k - 1) k))
    (by rintro _ ⟨α, β, -, rfl⟩; rfl)
    (by
      rintro _ ⟨α, β, hC, rfl⟩ i
      exact mem_complement_of_forall_ne α β w fun j u => (hdiagram α β hC).2 i j u)
    (by
      rintro _ ⟨α, β, hC, rfl⟩ i
      exact ⟨α i, (hdiagram α β hC).1.alpha_isSmoothEmbedding i, rfl⟩)
    (by
      rintro _ ⟨α, β, hC, rfl⟩ i
      exact ⟨β i, (hdiagram α β hC).1.beta_isSmoothEmbedding i, rfl⟩)
    (by rintro _ ⟨α, β, hC, rfl⟩; exact (hdiagram α β hC).1.alpha_disjoint)
    (by rintro _ ⟨α, β, hC, rfl⟩; exact (hdiagram α β hC).1.beta_disjoint)
    (by
      rintro _ ⟨α, β, hC, rfl⟩ p hp
      obtain ⟨c, hc, hpos, htgt, hps, hp0, hα, hβ⟩ := (hdiagram α β hC).1.transverse p hp
      exact ⟨⟨c, (isPositiveChart_iff o c).2 ⟨hc, hpos⟩, hps, hp0, htgt, hα, hβ⟩⟩)
    (by rintro _ ⟨α, β, hC, rfl⟩; exact (hdiagram α β hC).1.basepoint_notMem)
    (by rintro _ ⟨α, β, hC, rfl⟩; exact (hdiagram α β hC).1.alpha_component)
    (by rintro _ ⟨α, β, hC, rfl⟩; exact (hdiagram α β hC).1.beta_component)
    (by
      rintro _ ⟨α, β, hC, rfl⟩ χ
      obtain ⟨j, hχ⟩ := exists_isFingerChart_of_fingerChart
        (fun i => ((hdiagram α β hC).1.beta_isSmoothEmbedding i).isEmbedding.continuous)
        (hdiagram α β hC).1.beta_disjoint χ
      obtain ⟨α', β', hC', hm⟩ := hfinger α β hC j χ.chart hχ
      exact ⟨_, ⟨α', β', hC', rfl⟩,
        { alpha_eq := funext fun i => hm.range_alpha i
          base_eq := rfl
          beta_iff := fun x hx => by
            show x ∈ circleSet β' ↔ χ.chart x 1 = fingerHeight (χ.chart x 0)
            simp only [circleSet, mem_iUnion, hm.mem_range_iff_of_mem hx, exists_eq_left]
          eventually_beta_iff := fun x hx => hm.eventually_mem_range_iff hx }⟩)
    (by
      rintro _ ⟨α, β, hC, rfl⟩ site
      obtain ⟨α', β', hC', hm⟩ :=
        hslide α β hC site.src site.over site.width _ (isSlideSite_of_slideSite site)
      refine ⟨α', β', hC', Prod.ext (funext fun i => (hm.range_alpha i).symm)
        (Prod.ext (funext fun i => ?_) rfl)⟩
      show Function.update (fun i => range (β i)) site.src _ i = range (β' i)
      rcases eq_or_ne i site.src with rfl | hi
      · rw [Function.update_self, hm.range_slid]
        simp only [comp_apply, pairEquiv_slideLoop]
      · rw [Function.update_of_ne hi]
        exact (hm.range_beta i hi).symm)
    ⟨α₀, β₀, hmem, rfl⟩
  exact ⟨α, β, hC, hn α β rfl rfl⟩

end Export
