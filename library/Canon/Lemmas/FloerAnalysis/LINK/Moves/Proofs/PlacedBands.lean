/-
The successor and the numbering of a placed diagram are read off its axes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor
import Canon.Lemmas.FloerAnalysis.LINK.Renumber

/-!
# Bands of a placed diagram

Every component off the circles of one family holds exactly one basepoint.  So the shadows and
the axes of a placed diagram say the same about which points are joined in a side: the successor
along the link is the permutation of any upper axes.  Renumbering the pairs keeps a diagram
placed.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.comp_of_upperAxes`: the components from the axes.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.of_renumber`: renumbered pairs.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- Two numbered basepoints in one component off the upper circles are one. -/
theorem eq_of_mem_component_upper {i j : Fin k} {C : Set P.D.Surface} (hC : IsPreconnected C)
    (hd : Disjoint C (⋃ m, range (P.D.upper m))) (hi : P.w i ∈ C) (hj : P.w j ∈ C) : i = j := by
  obtain ⟨a, ha⟩ := P.range_w.le (mem_range_self i)
  obtain ⟨b, hb⟩ := P.range_w.le (mem_range_self j)
  obtain ⟨m, -, huniq⟩ := P.D.upper_component (P.w i) (disjoint_left.1 hd hi)
  have hsub : C ⊆ connectedComponentIn (⋃ m, range (P.D.upper m))ᶜ (P.w i) :=
    hC.subset_connectedComponentIn hi fun x hx => disjoint_left.1 hd hx
  have hab : a = b := (huniq a (by beta_reduce; rw [ha]; exact hsub hi)).trans
    (huniq b (by beta_reduce; rw [hb]; exact hsub hj)).symm
  exact P.w_injective (ha.symm.trans ((congrArg P.D.w hab).trans hb))

/-- Two numbered basepoints in one component off the lower circles are one. -/
theorem eq_of_mem_component_lower {i j : Fin k} {C : Set P.D.Surface} (hC : IsPreconnected C)
    (hd : Disjoint C (⋃ m, range (P.D.lower m))) (hi : P.w i ∈ C) (hj : P.w j ∈ C) : i = j := by
  obtain ⟨a, ha⟩ := P.range_w.le (mem_range_self i)
  obtain ⟨b, hb⟩ := P.range_w.le (mem_range_self j)
  obtain ⟨m, -, huniq⟩ := P.D.lower_component (P.w i) (disjoint_left.1 hd hi)
  have hsub : C ⊆ connectedComponentIn (⋃ m, range (P.D.lower m))ᶜ (P.w i) :=
    hC.subset_connectedComponentIn hi fun x hx => disjoint_left.1 hd hx
  have hab : a = b := (huniq a (by beta_reduce; rw [ha]; exact hsub hi)).trans
    (huniq b (by beta_reduce; rw [hb]; exact hsub hj)).symm
  exact P.w_injective (ha.symm.trans ((congrArg P.D.w hab).trans hb))

/-- The ends of a shadow lie in a preconnected set off the circles it avoids. -/
theorem exists_preconnected_of_hasShadow (he : Injective e) {K : Circle → M.carrier}
    {A : Set M.carrier} {avoid : Set P.D.Surface} {θ θ' : ℝ} {x y : P.D.Surface}
    (h : BP.HasShadow K A e avoid θ θ') (hx : e x = K (Circle.exp θ))
    (hy : e y = K (Circle.exp θ')) :
    ∃ C, IsPreconnected C ∧ Disjoint C avoid ∧ x ∈ C ∧ y ∈ C := by
  obtain ⟨σ, G, hσ, -, hav, hedge, hends, -, -⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨σ '' Icc 0 1, isPreconnected_Icc.image σ hσ,
    disjoint_left.2 fun p ⟨s, hs, hp⟩ hm => hav s hs (hp ▸ hm), ⟨0, h0, he ?_⟩, 1, h1, he ?_⟩
  · rw [← (hedge 0 h0).1, (hends 0 h0).1, hx]
  · rw [← (hedge 1 h1).1, (hends 0 h0).2, hy]

/-- An axis is preconnected. -/
theorem isPreconnected_image_axisSeg {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) (hO : axisSeg ⊆ O) :
    IsPreconnected (ψ '' axisSeg) :=
  (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image ψ
    (h.contMDiffOn.continuousOn.mono hO)

/-- **The components of a placed diagram from upper axes**: the permutation of the upper axes
keeps the component of every pair and its cycles are the pairs of the components. -/
theorem IsPlacedFor.comp_of_upperAxes (h : P.IsPlacedFor L comp U e) {π : Equiv.Perm (Fin k)}
    {η : Fin k → ℂ → P.D.Surface} (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η) :
    (∀ i, comp (π i) = comp i) ∧ ∀ i j, comp j = comp i → π.SameCycle i j := by
  obtain ⟨π₀, harc, hc, hcyc⟩ := h.exists_successor
  suffices π₀ = π by subst this; exact ⟨hc, hcyc⟩
  refine Equiv.ext fun i => ?_
  obtain ⟨θ, θ', -, hz, hw, -, hsh⟩ := harc i
  obtain ⟨C, hC, hCd, hwC, hzC⟩ :=
    exists_preconnected_of_hasShadow h.isEmbedding.injective hsh hw.symm hz.symm
  -- the upper axis which ends at the same further point
  obtain ⟨O, hO, hsub⟩ := hη.isDisc (π.symm (π₀ i))
  have hend : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → η (π.symm (π₀ i)) s ∈ η (π.symm (π₀ i)) '' axisSeg :=
    fun s hs => mem_image_of_mem _ (mem_image_of_mem _ hs)
  have hzB : P.z (π₀ i) ∈ η (π.symm (π₀ i)) '' axisSeg := by
    have h1 := hend 1 ⟨by norm_num, le_rfl⟩
    rw [Complex.ofReal_one, hη.right, comp_apply, Equiv.apply_symm_apply] at h1
    exact h1
  have hwB : P.w (π.symm (π₀ i)) ∈ η (π.symm (π₀ i)) '' axisSeg := by
    have h1 := hend (-1) ⟨le_rfl, by norm_num⟩
    rw [Complex.ofReal_neg, Complex.ofReal_one, hη.left] at h1
    exact h1
  have hij := eq_of_mem_component_upper (hC.union _ hzC hzB (isPreconnected_image_axisSeg hO hsub))
    (hCd.union_left (hη.avoids _)) (Or.inl hwC) (Or.inr hwB)
  exact ((Equiv.eq_symm_apply π).1 hij).symm

/-- The points of a pair lie in one band of the lower circles only. -/
theorem IsPlacedFor.eq_of_mem_band (h : P.IsPlacedFor L comp U e) {i j : Fin k}
    {C : Set P.D.Surface} (hC : IsPreconnected C) (hd : Disjoint C (⋃ m, range (P.D.lower m)))
    (hi : P.z i ∈ C) (hj : P.w j ∈ C) : i = j := by
  obtain ⟨θ, θ', -, hz, hw, -, hsh⟩ := h.lower_arc i
  obtain ⟨B, hB, hBd, hzB, hwB⟩ :=
    exists_preconnected_of_hasShadow h.isEmbedding.injective hsh hz.symm hw.symm
  exact eq_of_mem_component_lower (hB.union _ hzB hi hC) (hBd.union_left hd) (Or.inl hwB)
    (Or.inr hj)

/-- **A placed diagram with other numbers** is placed, each pair keeping its component. -/
theorem IsPlacedFor.of_renumber {σ : Equiv.Perm (Fin k)}
    (h : (P.renumber σ).IsPlacedFor L comp U e) : P.IsPlacedFor L (comp ∘ σ) U e where
  toIsPlaced := h.toIsPlaced
  isSide := h.isSide
  crossesOut i := by simpa using h.crossesOut (σ i)
  crossesIn i := by simpa using h.crossesIn (σ i)
  inter_eq := by
    have := h.inter_eq
    rwa [σ.symm.surjective.range_comp, σ.symm.surjective.range_comp] at this
  z_injective := by simpa [comp_assoc] using h.z_injective.comp σ.injective
  lower_arc i := by simpa using h.lower_arc (σ i)
  upper_arc i := by simpa [σ.symm.surjective.range_comp] using h.upper_arc (σ i)

end FloerAnalysis.Link.LinkPointed

end
