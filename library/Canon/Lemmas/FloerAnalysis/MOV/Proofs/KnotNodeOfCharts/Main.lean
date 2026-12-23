/-
A side over which both arcs of a knot have normal charts is a side of the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.ChartMove
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.DiameterChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.KnotSlide
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.TwistedNode
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds

/-!
# Knot sides from normal charts

A knot which is cut by a middle surface into an arc below and an arc above, each with a normal
chart, is carried by a node with an equivalent side below.  The node is the given one twisted
above its surface, so that a pair of orbits from the source and a pair to the sink join to a
circle, moved by an isotopy which keeps the sides and carries this circle onto the knot.

## Main results

* `FloerAnalysis.MOV.isKnotSide_of_normalCharts`.
-/

noncomputable section

open Set Function Filter Metric Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

/-- The plane of Euclidean coordinates. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Space of Euclidean coordinates. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- The interior of the closed side below is the side below. -/
theorem interior_closure_lowSide (m : H.MiddleSurface) :
    interior (closure m.lowSide) = m.lowSide := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal subset_closure m.isOpen_lowSide)
  by_contra hn
  rcases (m.compl_lowSide ▸ hn : x ∈ m.collar '' (univ ×ˢ {0}) ∪ m.highSide) with h | h
  · obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := h
    have hc : ContinuousAt (fun s => m.collar (p, s)) 0 :=
      (m.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hc (isOpen_interior.mem_nhds hx))
    have := (Bridge.collar_mem_closure_lowSide_iff m p (ε / 2)).1 (interior_subset (hball (by
      rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos (by linarith)]; linarith)))
    linarith
  · exact (m.closure_lowSide.2.symm ▸ h : x ∈ (closure m.lowSide)ᶜ) (interior_subset hx)

/-- The closed side below of the reversed surface is the complement of the side below. -/
theorem closure_lowSide_reverse (m : H.MiddleSurface) :
    closure m.reverse.lowSide = m.lowSideᶜ := by
  refine compl_injective ?_
  rw [compl_compl]
  refine m.reverse.closure_lowSide.2.trans ?_
  rw [HeegaardFlow.MiddleSurface.highSide, HeegaardFlow.MiddleSurface.lowSide,
    show H.reverse.highGraph = H.lowGraph from H.toLinearZeroFlow.highGraph_reverse]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht : 0 < t⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, neg_lt_zero.2 ht⟩, rfl⟩
  · rintro ⟨⟨p, t⟩, ⟨-, ht : t < 0⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, neg_pos.2 ht⟩, (m.reverse_collar p _).trans (by rw [neg_neg])⟩

/-- A diffeomorphism which fixes every point off `L` keeps every set missing `L`. -/
private theorem image_eq_of_disjoint {Φ : M.carrier → M.carrier} {L U : Set M.carrier}
    (hfix : ∀ x ∉ L, Φ x = x) (hU : ∀ x ∈ U, x ∉ L) : Φ '' U = U := by
  rw [image_congr fun x hx => hfix x (hU x hx), image_id']

/-- **A side over which the two arcs of a knot have normal charts is a side of the knot.**  The
arc below has its chart over `σ₁`, the arc above over `σ₂` for the reversed collar, and the two
parametrisations have the same ends of their segments. -/
theorem isKnotSide_of_normalCharts [ConnectedSpace M.carrier] (m : H.MiddleSurface)
    {K : Circle → M.carrier} (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {σ₁ σ₂ : E2 → m.surface.carrier} (hσ₁ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ₁)
    (hσ₁i : Injective σ₁) (hσ₂ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ₂) (hσ₂i : Injective σ₂)
    (hpos : σ₂ !₂[1, 0] = σ₁ !₂[1, 0]) (hneg : σ₂ !₂[-1, 0] = σ₁ !₂[-1, 0]) {η₁ η₂ : ℝ}
    {a₁ a₂ : Set M.carrier} {ψ₁ ψ₂ : E3 → M.carrier}
    (h₁ : IsNormalChart m.collar (closure m.lowSide) σ₁ η₁ a₁ ψ₁)
    (h₂ : IsNormalChart m.reverse.collar m.lowSideᶜ σ₂ η₂ a₂ ψ₂)
    (hrange : range K = a₁ ∪ a₂) : IsKnotSide K m.lowSide := by
  have := m.connectedSpace
  obtain ⟨σ, η, ψ, hσ, hσi, hψ, hlimσ⟩ := exists_normalChart_source m
  obtain ⟨σ', η', ψ', hσ', hσ'i, hψ', hlimσ'⟩ :
      ∃ (σ' : E2 → m.surface.carrier) (η' : ℝ) (ψ' : E3 → M.carrier),
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ' ∧ Injective σ' ∧
        IsNormalChart m.reverse.collar (closure m.reverse.lowSide) σ' η'
          (insert H.reverse.source
            (m.reverse.collar '' ({σ' !₂[1, 0], σ' !₂[-1, 0]} ×ˢ Iic 0))) ψ' ∧
        ∀ p ∈ ({σ' !₂[1, 0], σ' !₂[-1, 0]} : Set m.surface.carrier),
          Tendsto (fun t => m.reverse.collar (p, t)) atBot (𝓝 H.reverse.source) :=
    exists_normalChart_source m.reverse
  obtain ⟨φ₁, L₁, hφ₁, hL₁, hφσ₁⟩ := exists_isotopy_disc hσ hσi hσ₁ hσ₁i
  obtain ⟨φ₂, L₂, hφ₂, hL₂, hφσ₂⟩ := exists_isotopy_disc hσ' hσ'i hσ₂ hσ₂i
  have hends : ∀ {L : E2 ≃L[ℝ] E2}, (L = ContinuousLinearEquiv.refl ℝ E2 ∨ L = flipAxis) →
      ∀ x : ℝ, L !₂[x, 0] = !₂[x, 0] := fun {L} hL x => by
    rcases hL with rfl | rfl
    · rfl
    · ext l; fin_cases l <;> simp
  have hball : ∀ x : ℝ, |x| ≤ 2 → (!₂[x, 0] : E2) ∈ closedBall (0 : E2) 2 := fun x hx => by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_zero]
    nlinarith [abs_nonneg x]
  set Ψ := φ₂.trans φ₁.symm
  set P : Set m.surface.carrier := {σ !₂[1, 0], σ !₂[-1, 0]}
  set P' : Set m.surface.carrier := {σ' !₂[1, 0], σ' !₂[-1, 0]}
  have hΨP : Ψ '' P' = P := by
    have he : ∀ x : ℝ, |x| ≤ 2 → σ₂ !₂[x, 0] = σ₁ !₂[x, 0] → Ψ (σ' !₂[x, 0]) = σ !₂[x, 0] :=
      fun x hx h => by
        show φ₁.symm (φ₂ _) = _
        rw [hφσ₂ _ (hball x hx), hends hL₂, h]
        exact (congrArg φ₁.symm ((hφσ₁ _ (hball x hx)).trans
          (congrArg σ₁ (hends hL₁ x))).symm).trans (φ₁.symm_apply_apply _)
    simp only [P', image_insert_eq, image_singleton]
    rw [he 1 (by norm_num) hpos, he (-1) (by norm_num) hneg]
  obtain ⟨N, c, S, hzeros, hNlow, hflow, hclow, hchigh, hS, hSfix, hSlow, hSi⟩ :=
    exists_twistedNode m (hφ₂.trans hφ₁.symm)
  obtain ⟨-, c', D, -, -, -, hclow', -, hD, -, hDlow, hDi⟩ := exists_twistedNode m hφ₁
  have hD' : ∀ q t, |t| ≤ 1 / 2 → D (m.collar (q, t)) = m.collar (φ₁ q, t) := fun q t ht => by
    rw [hD q t (by linarith [neg_abs_le t]), hclow' _ _ ((le_abs_self t).trans ht)]
  have hkeep : ∀ {Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}, Φ '' m.lowSide = m.lowSide →
      (∀ x, Φ x ∈ m.lowSideᶜ ↔ x ∈ m.lowSideᶜ) ∧
        ∀ x, Φ x ∈ closure m.lowSide ↔ x ∈ closure m.lowSide := fun {Φ} h => by
    have h' : Φ '' closure m.lowSide = closure m.lowSide := by
      rw [← Φ.coe_toHomeomorph, Φ.toHomeomorph.image_closure, Φ.coe_toHomeomorph, h]
    constructor <;> intro x
    · simp only [mem_compl_iff]
      exact not_congr ((iff_of_eq (congrArg (Φ x ∈ ·) h.symm)).trans
        (Injective.mem_set_image (f := ⇑Φ) Φ.injective))
    · exact (iff_of_eq (congrArg (Φ x ∈ ·) h'.symm)).trans
        (Injective.mem_set_image (f := ⇑Φ) Φ.injective)
  -- the charts of the two halves of the circle
  set b := D '' insert H.source (m.collar '' (P ×ˢ Iic 0))
  set b' := (S.trans D) '' insert H.reverse.source (m.reverse.collar '' (P' ×ˢ Iic 0))
  obtain ⟨ε, χ, hχ⟩ := hψ.exists_move D (hkeep hDlow).2 hD' hL₁ hφσ₁
  have hSD : (S.trans D) '' m.lowSide = m.lowSide := by
    rw [Diffeomorph.coe_trans, image_comp, hSlow, hDlow]
  obtain ⟨ε', χ', hχ'⟩ := (closure_lowSide_reverse m ▸ hψ').exists_move (S.trans D)
    (hkeep hSD).1 (u' := m.reverse.collar) (φ := φ₂) (fun (q : m.surface.carrier) t ht => by
      show D (S (m.collar (q, -t))) = m.collar (φ₂ q, -t)
      have ht' : |(-t)| ≤ 1 / 2 := (abs_neg t).trans_le ht
      rw [hS _ _ (by linarith [le_abs_self t]),
        hclow _ _ (by linarith [neg_abs_le t]), hD' _ _ ht']
      show m.collar (φ₁ (φ₁.symm (φ₂ q)), -t) = _
      rw [φ₁.apply_symm_apply]) hL₂ hφσ₂
  -- the isotopies onto the arcs of the knot
  obtain ⟨F₁, l₁, hF₁, hF₁0, -, hl₁, -, hF₁out, hF₁b⟩ := hχ.exists_isotopy h₁
  obtain ⟨F₂, l₂, hF₂, hF₂0, -, hl₂, -, hF₂out, hF₂b⟩ := hχ'.exists_isotopy h₂
  rw [interior_closure_lowSide m] at hl₁
  rw [interior_compl] at hl₂
  set Φ₁ := F₁ 1
  set Φ₂ := F₂ 1
  have hΦ₁low : Φ₁ '' m.lowSide = m.lowSide := by
    have hc : Φ₁ '' m.lowSideᶜ = m.lowSideᶜ :=
      image_eq_of_disjoint (hF₁out 1) fun x hx h => hx (hl₁ h)
    rwa [image_compl_eq (f := ⇑Φ₁) Φ₁.bijective, compl_inj_iff] at hc
  have hΦ₂low : Φ₂ '' m.lowSide = m.lowSide :=
    image_eq_of_disjoint (hF₂out 1) fun x hx h => hl₂ h (subset_closure hx)
  set Δ := D.trans (Φ₁.trans Φ₂)
  have hΔlow : Δ '' m.lowSide = m.lowSide := by
    simp only [Δ, Diffeomorph.coe_trans, image_comp, hDlow, hΦ₁low, hΦ₂low]
  have hΔi : Manifold.IsSmoothlyIsotopicRefl Δ :=
    hDi.trans ((Manifold.IsSmoothlyIsotopicRefl.of_family hF₁ hF₁0 fun _ => rfl).trans
      (.of_family hF₂ hF₂0 fun _ => rfl))
  -- the circle of orbits
  set C : Set M.carrier := insert H.source (insert H.reverse.source (c '' (P ×ˢ univ)))
  have hsink : H.reverse.source ∈ H.zeros 3 := by
    have h : H.reverse.source ∈ H.reverse.zeros 0 := H.reverse.mem_zeros_zero_iff.2 rfl
    exact (H.toLinearZeroFlow.reverse_zeros (show 0 ≤ 3 by omega)) ▸ h
  have hsource : H.source ∈ H.zeros 0 := H.mem_zeros_zero_iff.2 rfl
  have hCeq : insert H.source (m.collar '' (P ×ˢ Iic 0)) ∪
      S '' insert H.reverse.source (m.reverse.collar '' (P' ×ˢ Iic 0)) = C := by
    have hlo : m.collar '' (P ×ˢ Iic (0 : ℝ)) = c '' (P ×ˢ Iic 0) :=
      image_congr fun z hz => (hclow z.1 z.2 (by linarith [(show z.2 ≤ 0 from hz.2)])).symm
    have hhi : S '' (m.reverse.collar '' (P' ×ˢ Iic (0 : ℝ))) = c '' (P ×ˢ Ici 0) := by
      rw [← hΨP]
      ext x
      constructor
      · rintro ⟨_, ⟨⟨p, t⟩, ⟨hp, ht : t ≤ 0⟩, rfl⟩, rfl⟩
        exact ⟨(Ψ p, -t), ⟨mem_image_of_mem _ hp, (neg_nonneg.2 ht : (0 : ℝ) ≤ -t)⟩,
          (hS p (-t) (by linarith)).symm⟩
      · rintro ⟨⟨_, t⟩, ⟨⟨p, hp, rfl⟩, ht : 0 ≤ t⟩, rfl⟩
        refine ⟨_, ⟨(p, -t), ⟨hp, (neg_nonpos.2 ht : -t ≤ (0 : ℝ))⟩, rfl⟩, ?_⟩
        rw [m.reverse_collar, neg_neg, hS p t (by linarith)]
    rw [image_insert_eq, hhi, hlo, hSfix _ (.inl hsink), insert_union, union_insert, ← image_union,
      ← prod_union, Iic_union_Ici]
  have hΔC : Δ '' C = range K := by
    rw [← hCeq, image_union, hrange]
    simp only [Δ, Diffeomorph.coe_trans, image_comp]
    congr 1
    · change Φ₂ '' (Φ₁ '' b) = a₁
      rw [hF₁b]
      exact image_eq_of_disjoint (hF₂out 1) fun x hx h => hl₂ h (h₁.subset_side hx)
    · rw [← image_comp D S, ← Diffeomorph.coe_trans]
      change Φ₂ '' (Φ₁ '' b') = a₂
      refine (congrArg (Φ₂ '' ·) (image_eq_of_disjoint (U := b') (hF₁out 1)
        fun x hx h => hχ'.subset_side hx (hl₁ h))).trans ?_
      exact hF₂b
  -- the slide and the node
  have hne : H.source ≠ H.reverse.source := fun e =>
    LinearZeroFlow.notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by omega) hsource (e ▸ hsink)
  obtain ⟨z₀, hz₀⟩ : Δ H.source ∈ range K := hΔC ▸ mem_image_of_mem _ (.inl rfl)
  obtain ⟨z₃, hz₃⟩ : Δ H.reverse.source ∈ range K := hΔC ▸ mem_image_of_mem _ (.inr (.inl rfl))
  obtain ⟨T, hTK, hT0, hT3, hTmov, hTi⟩ := exists_slide_knot hK
    (show z₀ ≠ z₃ from fun e => hne (Δ.injective (hz₀.symm.trans (e ▸ hz₃))))
  set W := Δ.trans T
  obtain ⟨F, hF, hF0, hF1⟩ := (hΔi.trans hTi).exists_family
  have hor : IsOrientationPreserving M.orientation M.orientation W := by
    rw [show W = F 1 from Diffeomorph.ext fun x => (hF1 x).symm]
    exact isOrientationPreserving_of_family hF hF0
  have hW0 : W H.source = K 1 := by
    show T (Δ _) = _
    rw [← hz₀, hT0]
  have hW3 : W H.reverse.source = K (-1) := by
    show T (Δ _) = _
    rw [← hz₃, hT3]
  have hWC : W '' C = range K := by
    rw [Diffeomorph.coe_trans, image_comp, hΔC, hTK]
  have hN0 : H.source ∈ N.flow.zeros 0 := hzeros ▸ hsource
  have hN3 : H.reverse.source ∈ N.flow.zeros 3 := hzeros ▸ hsink
  have hinv : ∀ t, ∀ y ∈ C, N.flow.flow t y ∈ C := by
    rintro t y (rfl | rfl | ⟨⟨p, s⟩, ⟨hp, -⟩, rfl⟩)
    · exact .inl (N.flow.flow_zero_eq hN0 t)
    · exact .inr (.inl (N.flow.flow_zero_eq hN3 t))
    · exact .inr (.inr ⟨(p, t + s), ⟨hp, mem_univ _⟩, (hflow p s t).symm⟩)
  have hbot : ∀ y ∈ C, y ≠ H.reverse.source →
      Tendsto (fun t => N.flow.flow t y) atBot (𝓝 H.source) := by
    rintro y (rfl | rfl | ⟨⟨p, s⟩, ⟨hp, -⟩, rfl⟩) hy
    · exact tendsto_const_nhds.congr fun t => (N.flow.flow_zero_eq hN0 t).symm
    · exact absurd rfl hy
    · refine ((hlimσ p hp).comp (tendsto_atBot_add_const_right _ s tendsto_id)).congr' ?_
      filter_upwards [eventually_le_atBot (-s)] with t ht
      simp only [comp_apply, id, hflow]
      exact (hclow p (t + s) (by linarith)).symm
  have htop : ∀ y ∈ C, y ≠ H.source →
      Tendsto (fun t => N.flow.flow t y) atTop (𝓝 H.reverse.source) := by
    rintro y (rfl | rfl | ⟨⟨p, s⟩, ⟨hp, -⟩, rfl⟩) hy
    · exact absurd rfl hy
    · exact tendsto_const_nhds.congr fun t => (N.flow.flow_zero_eq hN3 t).symm
    · obtain ⟨p', hp', rfl⟩ := hΨP.symm ▸ hp
      refine ((hlimσ' p' hp').comp (tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_const_right _ s tendsto_id))).congr' ?_
      filter_upwards [eventually_ge_atTop (1 - s)] with t ht
      simp only [comp_apply, id, hflow, m.reverse_collar, neg_neg]
      rw [hchigh _ (t + s) (by linarith), Ψ.symm_apply_apply]
  have hback : ∀ z, W.symm (K z) ∈ C := fun z => by
    obtain ⟨y, hy, e⟩ := hWC.symm ▸ mem_range_self (f := K) z
    rwa [← e, W.symm_apply_apply]
  refine ⟨N.map W hor,
    { continuous := hK.isEmbedding.continuous
      injective := hK.isEmbedding.injective
      source_mem := ?_
      sink_mem := ?_
      flow_mem := fun t z => hWC ▸ mem_image_of_mem W (hinv t _ (hback z))
      tendsto_atBot := fun z hz => ?_
      tendsto_atTop := fun z hz => ?_ }, ?_⟩
  · refine (LinearZeroFlow.mem_zeros_map _ W).2 ?_
    rwa [← hW0, W.symm_apply_apply]
  · refine (LinearZeroFlow.mem_zeros_map _ W).2 ?_
    rwa [← hW3, W.symm_apply_apply]
  · refine (tendsto_conjugate_iff W).2 ?_
    rw [← hW0, W.symm_apply_apply]
    refine hbot _ (hback z) fun e => hz (hK.isEmbedding.injective ?_)
    rw [← hW3, ← e, W.apply_symm_apply]
  · refine (tendsto_conjugate_iff W).2 ?_
    rw [← hW3, W.symm_apply_apply]
    refine htop _ (hback z) fun e => hz (hK.isEmbedding.injective ?_)
    rw [← hW0, ← e, W.apply_symm_apply]
  · rw [N.lowSide_map hor, hNlow, Diffeomorph.coe_trans, image_comp, hΔlow]
    exact (hTmov _).symm

end FloerAnalysis.MOV

end
