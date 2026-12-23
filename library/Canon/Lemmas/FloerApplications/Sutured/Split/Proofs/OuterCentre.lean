/-
Room for a bend in an outer region.
-/
import Canon.Bridge.Proofs.Sutured.Moves.FreeCentre
import Canon.Lemmas.FloerApplications.Sutured.Split.OuterPosition
import Canon.Lemmas.Sutured.OuterRegions

/-!
# Room for a bend in an outer region

As in `Sutured.Moves.exists_isBendReady`, the height is flattened at a point of the surface off
the circles and the diagram is moved so that the room of a bend is free.  Here the upper circles
are first isotoped so that this point lies in an outer region, and the room is moved so close to
it that its points of the surface are outer too.

## Main results

* `FarFloer.Sutured.exists_isBendReady_outer`: the diagrams.
-/

open Set Metric Filter Function Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves Sutured.EndFlow

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M} {V : Set P}

/-- **Free room in an outer region.**  A bend of the lower side of an admissible diagram finds,
after an isotopy, a diffeomorphic admissible diagram with the same surface and sides in which its
room is free and meets the surface in outer points only. -/
theorem exists_isBendReady_outer (hι : IsInteriorModel (n := 3) ι) (D : BalancedDiagram γ)
    (hD : D.IsAdmissible) (h : Bridge.Stable.IsBend (lowerSide ι D.height) V) :
    ∃ (E D₁ : BalancedDiagram γ) (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞) (a : ℝ),
      E.IsAdmissible ∧ D.IsIsotopy E ∧ D₁.IsAdmissible ∧ E.AreDiffeomorphic D₁ ∧
      range D₁.inclusion = range D.inclusion ∧ IsBendReady D₁ Φ a ∧
      (∀ z ∈ bendRoom, flat 1 (-1) z = 0 → Φ.symm z ∈ D₁.inclusion '' D₁.outerRegions) ∧
      ∀ y, (ι y ∈ Φ.symm '' bendRoom → (y ∈ V ↔ height 1 (-1) 0 (Φ (ι y)) < 0)) ∧
        (ι y ∉ Φ.symm '' bendRoom → (y ∈ V ↔ D₁.height (ι y) < 0)) := by
  classical
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := h
  have : Nonempty P := ⟨ψ.symm 0⟩
  obtain ⟨Φ, hΦs, hΦt, hΦι, hΦsymm⟩ := exists_flatChart_of_model hι ψ hψ
  have hroom : bendRoom ⊆ Φ.target := fun z hz => hΦt ▸ hball
    (mem_closedBall_zero_iff.2 ((norm_lt_of_mem_bendRoom hz).le.trans (by norm_num)))
  have hsign : ∀ z ∈ Φ.target, D.height (Φ.symm z) < 0 ↔ flat 1 (-1) z < 0 := fun z hz => by
    rw [hΦt] at hz
    have h1 := (hin _ (ψ.map_target hz)).1
    rw [ψ.right_inv hz] at h1
    rw [hΦsymm]
    exact h1
  have hint : ∀ q ∈ Φ.source, q ∈ (𝓡∂ 3).interior M := fun q hq =>
    isInteriorPoint_of_mem_flat_source hq
  -- an outer point of the surface after an isotopy
  obtain ⟨r, hr, hrO, hmove⟩ := exists_centreMove Φ.open_target (hΦt ▸ hball)
  set T := flatCoord 1 (-1)
  set Ω := Φ.source ∩ Φ ⁻¹' (T ⁻¹' ball 0 r)
  have hΩ : IsOpen Ω := Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source
    (isOpen_ball.preimage T.continuous)
  have h0T : (0 : Space) ∈ Φ.target := hΦt ▸ hball (mem_closedBall_self (by norm_num))
  obtain ⟨p₁, hp₁⟩ : Φ.symm 0 ∈ range D.inclusion := by
    rw [D.range_inclusion]
    exact ⟨hint _ (Φ.map_target' h0T),
      (sign_reading D.isGradientLike hsign h0T).2 (by simp [flat])⟩
  have hne : (D.inclusion ⁻¹' Ω).Nonempty := ⟨p₁, by
    rw [mem_preimage, hp₁]
    refine ⟨Φ.map_target' h0T, ?_⟩
    rw [mem_preimage, mem_preimage, show Φ (Φ.symm 0) = 0 from Φ.right_inv' h0T, flatCoord_zero]
    exact mem_ball_self hr⟩
  obtain ⟨E, hE, hiso, hrange, hheight, p₀, hp₀, p', hp', hpp'⟩ :=
    exists_isotopy_mem_outerRegions D hD (hΩ.preimage D.isEmbedding.continuous) hne
  have hpΩ : E.inclusion p₀ ∈ Ω := hpp' ▸ hp'
  rw [← hheight] at hsign hin hout
  have hgl := E.isGradientLike
  set CL : Set M := ⋃ i, range (E.lowerInM i)
  set CU : Set M := ⋃ j, range (E.upperInM j)
  set q₀ := E.inclusion p₀
  have hq₀L : q₀ ∉ CL := fun hq => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hq
    exact hp₀.1 (Or.inl (mem_iUnion.2 ⟨i, s, E.isEmbedding.injective hs⟩))
  have hq₀U : q₀ ∉ CU := fun hq => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hq
    exact hp₀.1 (Or.inr (mem_iUnion.2 ⟨i, s, E.isEmbedding.injective hs⟩))
  have hcl : ∀ {n : ℕ} (c : Fin n → Circle → E.Surface), (∀ i, Continuous (c i)) →
      IsClosed (⋃ i, range (E.inclusion ∘ c i)) := fun c hc => isClosed_iUnion_of_finite fun i =>
    (isCompact_range (E.isEmbedding.continuous.comp (hc i))).isClosed
  have hCL : IsClosed CL := hcl E.lower fun i => E.isCurveFamily_lower.continuous i
  have hCU : IsClosed CU := hcl E.upper fun i => E.isCurveFamily_upper.continuous i
  have houter : IsOpen E.outerRegions := E.isOpen_outerRegions
  obtain ⟨O, hO, hOeq⟩ := E.isEmbedding.isInducing.isOpen_iff.1 houter
  have hq₀O : q₀ ∈ O := show p₀ ∈ E.inclusion ⁻¹' O from hOeq.symm ▸ hp₀
  obtain ⟨hq₀s, hq₀b⟩ := hpΩ
  set z₀ := Φ q₀
  have hz₀ : z₀ ∈ Φ.target := Φ.map_source' hq₀s
  have hz₀q : Φ.symm z₀ = q₀ := Φ.left_inv' hq₀s
  obtain ⟨hq₀i, hq₀0⟩ := E.range_inclusion.subset (mem_range_self p₀)
  have hflat₀ : flat 1 (-1) z₀ = 0 := (sign_reading hgl hsign hz₀).1 (by rw [hz₀q]; exact hq₀0)
  -- the flattened height
  obtain ⟨g, m, N, hglg, hm, hN, hz₀N, hNt, hgN, hgneg, hgzero, hgev⟩ :=
    exists_flattened hgl hsign hz₀ hflat₀
  obtain ⟨s, hs0, hs1, hsL, hsU⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (∀ i, |g (E.lowerZero i)| ≤ s) ∧
      ∀ j, |g (E.upperZero j)| ≤ s := by
    have hfin : ((range fun i => |g (E.lowerZero i)|) ∪
        range fun j => |g (E.upperZero j)|).Finite := (finite_range _).union (finite_range _)
    obtain ⟨s, hs, hmax⟩ := (hfin.insert 0).exists_maximal (insert_nonempty _ _)
    have hle : ∀ x ∈ insert 0 ((range fun i => |g (E.lowerZero i)|) ∪
        range fun j => |g (E.upperZero j)|), x ≤ s := fun x hx =>
      (le_total x s).elim id fun hsx => hmax hx hsx
    refine ⟨s, hle 0 (mem_insert _ _), ?_, fun i => hle _ (.inr (.inl ⟨i, rfl⟩)),
      fun j => hle _ (.inr (.inr ⟨j, rfl⟩))⟩
    rcases hs with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact one_pos
    · exact hglg.abs_lt_one_of_zero ((hglg.2.2.2.1 _).2 (.inl ⟨i, rfl⟩))
    · exact hglg.abs_lt_one_of_zero ((hglg.2.2.2.1 _).2 (.inr ⟨j, rfl⟩))
  obtain ⟨v, Θ, hflow, hvw, -⟩ := hglg.exists_heightFlow E.tori_eq_empty hs0 hs1
    fun q hq => hglg.abs_lt_one_of_zero hq
  have hg₀ : g q₀ = 0 := (hgzero q₀).2 hq₀0
  have hw₀ : E.field q₀ ≠ 0 := fun h0 => by
    rcases (hgl.2.2.2.1 _).1 h0 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have := (hgl.2.2.2.2.1 i).2
      rw [hi, hq₀0] at this; exact lt_irrefl _ this
    · have := (hgl.2.2.2.2.2.1 j).2
      rw [hj, hq₀0] at this; exact lt_irrefl _ this
  have hv₀ : v q₀ ≠ 0 := by rwa [hvw q₀ (by simpa [hg₀] using hs0)]
  have hsurf : ∀ q ∈ (𝓡∂ 3).interior M, g q = 0 → q ∈ range E.inclusion := fun q hqi hq =>
    E.range_inclusion.symm.subset ⟨hqi, (hgzero q).1 hq⟩
  have hL := eventually_notMem_disc hflow hs0 hvw (fun c t hc => hglg.mfderiv_nonneg_of_curve hc)
    hsL hCL (fun i q hq => mem_iUnion.2 ⟨i, by
      obtain ⟨hqi, hq0, hcurve⟩ := hq
      show q ∈ range (E.inclusion ∘ E.lower i)
      rw [range_comp, E.range_lower]
      exact ⟨hsurf q hqi hq0, hcurve⟩⟩) hq₀i hg₀ hv₀ hq₀L
  have hU := eventually_notMem_disc hflow.neg hs0
    (fun q hq => congrArg (fun x => -x) (hvw q (by simpa using hq)))
    (fun c t hc => hglg.mfderiv_nonneg_of_curve_neg hc) (p := E.upperZero)
    (fun j => by simpa using hsU j) hCU (fun j q hq => mem_iUnion.2 ⟨j, by
      obtain ⟨hqi, hq0, hcurve⟩ := mem_ascendingTrace_neg.1 hq
      show q ∈ range (E.inclusion ∘ E.upper j)
      rw [range_comp, E.range_upper]
      exact ⟨hsurf q hqi hq0, hcurve⟩⟩) hq₀i (neg_eq_zero.2 hg₀) (neg_ne_zero.2 hv₀) hq₀U
  -- the move
  have hN' : N ∩ Φ.symm ⁻¹' ({q | (∀ (i : Fin E.size) (c : ℝ → M),
      IsMIntegralCurveOn c E.field (Iic 0) → Tendsto c atBot (𝓝 (E.lowerZero i)) → c 0 = q →
        0 < g q) ∧ ∀ (j : Fin E.size) (c : ℝ → M),
      IsMIntegralCurveOn c (fun q => -E.field q) (Iic 0) →
        Tendsto c atBot (𝓝 (E.upperZero j)) → c 0 = q → 0 < -g q} ∩ O) ∈
      𝓝 (T.symm (T z₀)) := by
    rw [T.symm_apply_apply]
    refine inter_mem (hN.mem_nhds hz₀N) ?_
    refine (Φ.symm.contMDiffOn.continuousOn.continuousAt
      (Φ.open_target.mem_nhds hz₀)).preimage_mem_nhds ?_
    rw [show (Φ.symm : Space → M) z₀ = q₀ from hz₀q]
    exact inter_mem (hL.and hU) (hO.mem_nhds hq₀O)
  obtain ⟨k, l, C, hC, hCO, hk, hl, hk0, hkl, hlk, hkfix, hksign, κ, hκ, hκδ, hk1⟩ :=
    hmove (T z₀) ((flatCoord_apply_zero z₀).trans hflat₀) (mem_ball_zero_iff.1 hq₀b) _ hN'
      (1 / (100000 * m)) (by positivity)
  have hl0 : ∀ z, l 0 z = z := fun z => by
    conv_lhs => rw [← hk0 z]
    exact hlk 0 z
  have hlfix : ∀ σ, ∀ z ∉ C, l σ z = z := fun σ z hz => by
    conv_lhs => rw [← hkfix σ z hz]
    exact hlk σ z
  obtain ⟨H, hH, hH0, hHz, hHout⟩ :=
    exists_diffeomorph_family_flat Φ hC hCO hl hk hlk hkl hl0 hlfix
  have hKs : Φ.symm '' C ⊆ Φ.source := fun q ⟨z, hz, hzq⟩ => hzq ▸ Φ.map_target' (hCO hz)
  have hKb : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ Φ.symm '' C := fun q hq h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hint q (hKs h)) hq
  have hbd : ∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q := fun τ q hq => hHout τ q (hKb q hq)
  have hfix1 : ∀ q ∉ Φ.symm '' C, (H 1).symm q = q := fun q hq => by
    conv_lhs => rw [← hHout 1 q hq]
    exact (H 1).symm_apply_apply q
  -- the signs are kept
  have hsg : ∀ q, (g ((H 1).symm q) < 0 ↔ E.height q < 0) ∧
      (g ((H 1).symm q) = 0 ↔ E.height q = 0) := fun q => by
    rw [hgneg, hgzero]
    by_cases hq : q ∈ Φ.source
    · set q' := (H 1).symm q
      have hq' : q' ∈ Φ.source := by
        by_contra hn
        have e : H 1 q' = q' := hHout 1 q' fun hmem => hn (hKs hmem)
        rw [(H 1).apply_symm_apply] at e
        exact hn (e ▸ hq)
      set z := Φ q'
      have hzq : Φ.symm z = q' := Φ.left_inv' hq'
      obtain ⟨hlt, heq⟩ := hHz 1 z (Φ.map_source' hq')
      rw [hzq, (H 1).apply_symm_apply] at heq
      obtain ⟨h1, h2⟩ := hksign 1 (l 1 z)
      rw [hkl] at h1 h2
      rw [← hzq, heq, hsign z (Φ.map_source' hq'), hsign _ hlt,
        sign_reading hgl hsign (Φ.map_source' hq'), sign_reading hgl hsign hlt]
      exact ⟨h1, h2⟩
    · rw [hfix1 q fun hmem => hq (hKs hmem)]
      exact ⟨Iff.rfl, Iff.rfl⟩
  -- the moved diagram
  let D₀ : BalancedDiagram γ :=
    { E with
      height := g
      isGradientLike := hglg
      range_inclusion := by simp only [E.range_inclusion, hgzero] }
  let D₁ := D₀.pushforward (H 1) (hbd 1) (BalancedDiagram.preserves_of_isotopy H hH hH0)
  have hroomH : ∀ z ∈ bendRoom, (H 1).symm (Φ.symm z) = Φ.symm (k 1 z) := fun z hz => by
    obtain ⟨hkN, -⟩ := hk1 z (mem_closedBall_zero_iff.2 (norm_lt_of_mem_bendRoom hz).le)
    have e := (hHz 1 (k 1 z) (hNt hkN.1)).2
    rw [hlk] at e
    rw [← e, (H 1).symm_apply_apply]
  have hcurve : ∀ {c : ℝ → M} {I : Set ℝ}, IsMIntegralCurveOn c D₁.field I →
      IsMIntegralCurveOn ((H 1).symm ∘ c) E.field I := fun {c I} hc => by
    have h := isMIntegralCurveOn_pushField (H 1).symm hc
    rwa [show D₁.field = pushField (𝓡∂ 3) (𝓡∂ 3) (H 1) E.field from rfl,
      pushField_symm_pushField] at h
  refine ⟨E, D₁, Φ, m * κ, hE, hiso,
    (BalancedDiagram.isAdmissible_pushforward_iff (H 1) (hbd 1) D₀
      (BalancedDiagram.preserves_of_isotopy H hH hH0)).2 hE,
    D₀.areDiffeomorphic_pushforward H hH hH0 hbd, ?_,
    ⟨mul_pos hm hκ, ?_, hroom, fun z hz => ?_, fun i c hc hct hc0 hmem => ?_,
      fun j c hc hct hc0 hmem => ?_⟩, fun z hz hz0 => ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rw [← hrange, D₁.range_inclusion, E.range_inclusion]
    exact Set.ext fun q => and_congr_right fun _ => (hsg q).2
  · rw [lt_div_iff₀ (by positivity)] at hκδ
    linarith
  · obtain ⟨hkN, hkflat⟩ := hk1 z (mem_closedBall_zero_iff.2 (norm_lt_of_mem_bendRoom hz).le)
    show g ((H 1).symm (Φ.symm z)) = _
    rw [hroomH z hz, hgN _ hkN.1, hkflat]
    ring
  · obtain ⟨z, hz, hzc⟩ := hmem
    obtain ⟨hkN, -⟩ := hk1 z (mem_closedBall_zero_iff.2 (norm_lt_of_mem_bendRoom hz).le)
    have e : ((H 1).symm ∘ c) 0 = Φ.symm (k 1 z) := by
      rw [comp_apply, ← hzc, hroomH z hz]
    have hlim : Tendsto ((H 1).symm ∘ c) atBot (𝓝 (E.lowerZero i)) := by
      have h := ((H 1).symm.continuous.tendsto (H 1 (E.lowerZero i))).comp hct
      rwa [(H 1).symm_apply_apply] at h
    have hpos := hkN.2.1.1 i _ (hcurve hc) hlim e
    rw [← e] at hpos
    exact hc0.not_gt hpos
  · obtain ⟨z, hz, hzc⟩ := hmem
    obtain ⟨hkN, -⟩ := hk1 z (mem_closedBall_zero_iff.2 (norm_lt_of_mem_bendRoom hz).le)
    have e : ((H 1).symm ∘ c) 0 = Φ.symm (k 1 z) := by
      rw [comp_apply, ← hzc, hroomH z hz]
    have hrev : IsMIntegralCurveOn (((H 1).symm ∘ c) ∘ fun t => t * (-1))
        (fun q => -E.field q) (Iic 0) := by
      intro t ht
      have h1 := ((hcurve hc).comp_mul (-1)) t (show t * (-1) ∈ Ici (0 : ℝ) by simpa using ht)
      simp only [Pi.smul_apply, neg_one_smul] at h1
      exact h1.mono fun u hu => show u * (-1) ∈ Ici (0 : ℝ) by simpa using hu
    have hlim : Tendsto ((H 1).symm ∘ c) atTop (𝓝 (E.upperZero j)) := by
      have h := ((H 1).symm.continuous.tendsto (H 1 (E.upperZero j))).comp hct
      rwa [(H 1).symm_apply_apply] at h
    have hpos := hkN.2.1.2 j _ hrev
      (hlim.comp (by simpa using tendsto_neg_atBot_atTop (G := ℝ))) (by simpa using e)
    rw [← e] at hpos
    exact hc0.not_gt (neg_pos.1 hpos)
  · obtain ⟨hkN, hkflat⟩ := hk1 z (mem_closedBall_zero_iff.2 (norm_lt_of_mem_bendRoom hz).le)
    obtain ⟨x, hx⟩ : Φ.symm (k 1 z) ∈ range E.inclusion :=
      hsurf _ (hint _ (Φ.map_target' (hNt hkN.1))) (by rw [hgN _ hkN.1, hkflat, hz0]; ring)
    refine ⟨x, ?_, ?_⟩
    · rw [show D₁.outerRegions = D₀.outerRegions from D₀.outerRegions_pushforward (H 1) (hbd 1)
        (BalancedDiagram.preserves_of_isotopy H hH hH0)]
      show x ∈ E.outerRegions
      rw [← hOeq, mem_preimage, hx]
      exact hkN.2.2
    · show H 1 (E.inclusion x) = _
      rw [hx, ← hroomH z hz, (H 1).apply_symm_apply]
  · obtain ⟨z, hz, hzy⟩ := hy
    rw [hΦι]
    refine (hin y ?_).2
    obtain ⟨y', hy', hy''⟩ := hΦs.subset (show ι y ∈ Φ.source by
      rw [← hzy]; exact Φ.map_target' (hroom hz))
    rwa [← hι.isOpenEmbedding.injective hy'']
  · rw [Bridge.Stable.mem_iff_of_notMem_core hin hout fun hys => ?_]
    · exact (hsg (ι y)).1.symm
    · by_contra! hlt
      refine hy ⟨ψ y, interior_subset (mem_interior_bendRoom (hlt.le.trans (by norm_num))), ?_⟩
      rw [hΦsymm, ψ.left_inv hys]

end FarFloer.Sutured

end
