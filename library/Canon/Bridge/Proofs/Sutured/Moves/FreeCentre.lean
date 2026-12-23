/-
A diagram moved so that a bend happens next to a point of the surface off the circles.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Basic
import Canon.Bridge.Proofs.Sutured.Moves.BendModel
import Canon.Bridge.Proofs.Sutured.Moves.FlattenHeight
import Canon.Bridge.Proofs.Sutured.Moves.ShrinkMove
import Canon.Bridge.Proofs.Sutured.Moves.TraceModel
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.DiagramOfField.LevelTime
import Canon.Lemmas.Sutured.DiagramPushforward
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# Room for a bend

Given a bend of the lower side of a balanced diagram, the height is flattened at a point of the
surface off the circles and the diagram is moved by an isotopy, so that in the chart of the bend
the height is a small multiple of the model and the discs of the zeros miss the room of the bend.

## Main definitions

* `Sutured.Moves.IsBendReady D Φ a`: the room is free and the height there is the model times `a`.

## Main results

* `Sutured.Moves.exists_isBendReady`.
-/

open Set Metric Filter Function Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- A trajectory of the field that runs from below level zero backwards to a point of the band is
an orbit of the height flow. -/
theorem tendsto_flow_atBot {v w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
    (h : IsHeightFlow v g Θ) {s : ℝ} (hs : 0 ≤ s) (hvw : ∀ q, |g q| ≤ s → v q = w q)
    (hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (w (c t))))
    {p : M} (hp : |g p| ≤ s) {c : ℝ → M} (hc : IsMIntegralCurveOn c w (Iic 0))
    (hct : Tendsto c atBot (𝓝 p)) (h0 : g (c 0) ≤ 0) :
    Tendsto (fun t => Θ t (c 0)) atBot (𝓝 p) := by
  have hgc := h.contMDiff_height.continuous
  have hgm := monotoneOn_height h.contMDiff_height hmono hc
  have hband : ∀ t ≤ 0, |g (c t)| ≤ s := fun t ht =>
    abs_le.2 ⟨(abs_le.1 hp).1.trans (le_of_tendsto ((hgc.tendsto p).comp hct)
      ((eventually_le_atBot t).mono fun u hu => hgm (hu.trans ht) ht hu)),
      ((hgm ht self_mem_Iic ht).trans h0).trans hs⟩
  refine hct.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have hcv : IsMIntegralCurveOn c v (Icc t 0) := fun u hu => by
    rw [hvw _ (hband u hu.2)]
    exact (hc u hu.2).mono Icc_subset_Iic_self
  have h1 := h.eq_flow_of_Icc hcv (right_mem_Icc.2 ht)
  rw [h1, zero_sub, h.flow_flow_neg]

/-- Near a point of level zero off the circles no trajectory from below level zero runs backwards
to a zero. -/
theorem eventually_notMem_disc {v w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
    (h : IsHeightFlow v g Θ) {s : ℝ} (hs : 0 ≤ s) (hvw : ∀ q, |g q| ≤ s → v q = w q)
    (hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (w (c t))))
    {d : ℕ} {p : Fin d → M} (hp : ∀ i, |g (p i)| ≤ s) {C : Set M} (hC : IsClosed C)
    (htr : ∀ i, ascendingTrace w g (p i) ⊆ C) {q₀ : M} (hq₀ : q₀ ∈ (𝓡∂ 3).interior M)
    (hg₀ : g q₀ = 0) (hv₀ : v q₀ ≠ 0) (hqC : q₀ ∉ C) :
    ∀ᶠ q in 𝓝 q₀, ∀ (i : Fin d) (c : ℝ → M), IsMIntegralCurveOn c w (Iic 0) →
      Tendsto c atBot (𝓝 (p i)) → c 0 = q → 0 < g q := by
  have hex : ∃ t, g (Θ t q₀) = 0 := ⟨0, by rw [h.map_zero, hg₀]⟩
  have ht0 : levelTime g Θ 0 q₀ = 0 := h.levelTime_eq hv₀ (by rw [h.map_zero, hg₀])
  have hnear : ∀ᶠ q in 𝓝 q₀, Θ (levelTime g Θ 0 q) q ∉ C :=
    (h.continuousAt_flow_levelTime hv₀ hex).eventually
      (hC.isOpen_compl.mem_nhds (show Θ (levelTime g Θ 0 q₀) q₀ ∈ Cᶜ by
        rw [ht0, h.map_zero]; exact hqC))
  filter_upwards [hnear, h.eventually_levelTime_mem hv₀ hex one_pos,
    (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hq₀] with q hqn hqt hqi i c hc hct hcq
  by_contra! hq
  subst hcq
  refine hqn (htr i ?_)
  rw [h.ascendingTrace_eq hs hvw hmono (hp i)]
  refine ⟨(h.mem_interior_iff _ _).2 hqi, IsHeightFlow.apply_levelTime hqt.1, ?_⟩
  simp only [← h.map_add]
  exact (tendsto_flow_atBot h hs hvw hmono (hp i) hc hct hq).comp
    (tendsto_atBot_add_const_right _ _ tendsto_id)

variable [CompactSpace M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- In the chart the room of a bend is free: the height is a small multiple of the model and the
discs of the zeros miss it. -/
structure IsBendReady (D : BalancedDiagram γ)
    (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞) (a : ℝ) : Prop where
  /-- The multiple is positive. -/
  pos : 0 < a
  /-- The multiple is small. -/
  small : a * 100000 ≤ 1
  /-- The chart covers the room. -/
  subset_target : bendRoom ⊆ Φ.target
  /-- The height in the room. -/
  height_eq : ∀ z ∈ bendRoom, D.height (Φ.symm z) = a * flat 1 (-1) z
  /-- The ascending discs miss the room up to level zero. -/
  lower_disc : ∀ (i : Fin D.size) (c : ℝ → M), IsMIntegralCurveOn c D.field (Iic 0) →
    Tendsto c atBot (𝓝 (D.lowerZero i)) → D.height (c 0) ≤ 0 → c 0 ∉ Φ.symm '' bendRoom
  /-- The descending discs miss the room down to level zero. -/
  upper_disc : ∀ (j : Fin D.size) (c : ℝ → M), IsMIntegralCurveOn c D.field (Ici 0) →
    Tendsto c atTop (𝓝 (D.upperZero j)) → 0 ≤ D.height (c 0) → c 0 ∉ Φ.symm '' bendRoom

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {ι : P → M} {V : Set P}

omit [T2Space M] [CompactSpace M] in
/-- A chart of an interior model is a flat chart of the manifold. -/
theorem exists_flatChart_of_model [Nonempty P]
    (hι : IsInteriorModel (n := 3) ι) (ψ : OpenPartialHomeomorph P Space)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P) :
    ∃ Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞, Φ.source = ι '' ψ.source ∧
      Φ.target = ψ.target ∧ (∀ y, Φ (ι y) = ψ y) ∧ ∀ z, Φ.symm z = ι (ψ.symm z) := by
  have hinj := hι.isOpenEmbedding.injective
  refine ⟨{
    toFun := fun q => ψ (invFun ι q)
    invFun := fun z => ι (ψ.symm z)
    source := ι '' ψ.source
    target := ψ.target
    map_source' := ?_
    map_target' := fun z hz => mem_image_of_mem ι (ψ.map_target hz)
    left_inv' := ?_
    right_inv' := fun z hz => by rw [leftInverse_invFun hinj (ψ.symm z)]; exact ψ.right_inv hz
    open_source := hι.isOpenEmbedding.isOpenMap _ ψ.open_source
    open_target := ψ.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := hι.contMDiff.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hψ) }, rfl, rfl,
    fun y => congrArg ψ (leftInverse_invFun hinj y), fun z => rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [leftInverse_invFun hinj y]
    exact ψ.map_source hy
  · rintro _ ⟨y, hy, rfl⟩
    rw [leftInverse_invFun hinj y, ψ.left_inv hy]
  · refine (contMDiffOn_of_mem_maximalAtlas hψ).comp ((contMDiffOn_invFun_of_isOpenEmbedding
      hι.isOpenEmbedding hι.contMDiff fun p => (hι.derivEquiv p).bijective).mono
        (image_subset_range _ _)) ?_
    rintro _ ⟨y, hy, rfl⟩
    rwa [mem_preimage, leftInverse_invFun hinj y]

/-- A bend of the lower side of a diagram finds a diffeomorphic diagram with the same surface and
sides in which its room is free. -/
theorem exists_isBendReady (hι : IsInteriorModel (n := 3) ι) (D : BalancedDiagram γ)
    (h : Bridge.Stable.IsBend (lowerSide ι D.height) V) :
    ∃ (D₁ : BalancedDiagram γ) (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞) (a : ℝ),
      D.AreDiffeomorphic D₁ ∧ range D₁.inclusion = range D.inclusion ∧
      D₁.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] D.height ∧ IsBendReady D₁ Φ a ∧
      ∀ y, (ι y ∈ Φ.symm '' bendRoom → (y ∈ V ↔ height 1 (-1) 0 (Φ (ι y)) < 0)) ∧
        (ι y ∉ Φ.symm '' bendRoom → (y ∈ V ↔ D₁.height (ι y) < 0)) := by
  classical
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := h
  have : Nonempty P := ⟨ψ.symm 0⟩
  obtain ⟨Φ, hΦs, hΦt, hΦι, hΦsymm⟩ := exists_flatChart_of_model hι ψ hψ
  have hroom : bendRoom ⊆ Φ.target := fun z hz => hΦt ▸ hball
    (mem_closedBall_zero_iff.2 ((norm_lt_of_mem_bendRoom hz).le.trans (by norm_num)))
  have hgl := D.isGradientLike
  have hsign : ∀ z ∈ Φ.target, D.height (Φ.symm z) < 0 ↔ flat 1 (-1) z < 0 := fun z hz => by
    rw [hΦt] at hz
    have h1 := (hin _ (ψ.map_target hz)).1
    rw [ψ.right_inv hz] at h1
    rw [hΦsymm]
    exact h1
  have hint : ∀ q ∈ Φ.source, q ∈ (𝓡∂ 3).interior M := fun q hq =>
    isInteriorPoint_of_mem_flat_source hq
  -- a point of the surface off the circles
  obtain ⟨r, hr, hrO, hmove⟩ := exists_centreMove Φ.open_target (hΦt ▸ hball)
  set T := flatCoord 1 (-1)
  set Ω := Φ.source ∩ Φ ⁻¹' (T ⁻¹' ball 0 r)
  have hΩ : IsOpen Ω := Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source
    (isOpen_ball.preimage T.continuous)
  have h0T : (0 : Space) ∈ Φ.target := hΦt ▸ hball (mem_closedBall_self (by norm_num))
  obtain ⟨p₁, hp₁⟩ : Φ.symm 0 ∈ range D.inclusion := by
    rw [D.range_inclusion]
    exact ⟨hint _ (Φ.map_target' h0T), (sign_reading hgl hsign h0T).2 (by simp [flat])⟩
  have hne : (D.inclusion ⁻¹' Ω).Nonempty := ⟨p₁, by
    rw [mem_preimage, hp₁]
    refine ⟨Φ.map_target' h0T, ?_⟩
    rw [mem_preimage, mem_preimage, show Φ (Φ.symm 0) = 0 from Φ.right_inv' h0T, flatCoord_zero]
    exact mem_ball_self hr⟩
  set CL : Set M := ⋃ i, range (D.lowerInM i)
  set CU : Set M := ⋃ j, range (D.upperInM j)
  obtain ⟨p₀, hpΩ, hpc⟩ := ((FloerAnalysis.dense_compl_iUnion_range
    D.isCurveFamily_lower).inter_of_isOpen_left
      (FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_upper)
      (isClosed_iUnion_of_finite fun i => (isCompact_range
        (D.isCurveFamily_lower.continuous i)).isClosed).isOpen_compl).inter_open_nonempty _
          (hΩ.preimage D.contMDiff.continuous) hne
  set q₀ := D.inclusion p₀
  have hq₀L : q₀ ∉ CL := fun hq => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hq
    exact hpc.1 (mem_iUnion.2 ⟨i, s, D.isEmbedding.injective hs⟩)
  have hq₀U : q₀ ∉ CU := fun hq => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hq
    exact hpc.2 (mem_iUnion.2 ⟨i, s, D.isEmbedding.injective hs⟩)
  obtain ⟨hq₀s, hq₀b⟩ := hpΩ
  set z₀ := Φ q₀
  have hz₀ : z₀ ∈ Φ.target := Φ.map_source' hq₀s
  have hz₀q : Φ.symm z₀ = q₀ := Φ.left_inv' hq₀s
  obtain ⟨hq₀i, hq₀0⟩ := D.range_inclusion.subset (mem_range_self p₀)
  have hflat₀ : flat 1 (-1) z₀ = 0 := (sign_reading hgl hsign hz₀).1 (by rw [hz₀q]; exact hq₀0)
  -- the flattened height
  obtain ⟨g, m, N, hglg, hm, hN, hz₀N, hNt, hgN, hgneg, hgzero, hgev⟩ :=
    exists_flattened hgl hsign hz₀ hflat₀
  obtain ⟨s, hs0, hs1, hsL, hsU⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (∀ i, |g (D.lowerZero i)| ≤ s) ∧
      ∀ j, |g (D.upperZero j)| ≤ s := by
    have hfin : ((range fun i => |g (D.lowerZero i)|) ∪
        range fun j => |g (D.upperZero j)|).Finite := (finite_range _).union (finite_range _)
    obtain ⟨s, hs, hmax⟩ := (hfin.insert 0).exists_maximal (insert_nonempty _ _)
    have hle : ∀ x ∈ insert 0 ((range fun i => |g (D.lowerZero i)|) ∪
        range fun j => |g (D.upperZero j)|), x ≤ s := fun x hx =>
      (le_total x s).elim id fun hsx => hmax hx hsx
    refine ⟨s, hle 0 (mem_insert _ _), ?_, fun i => hle _ (.inr (.inl ⟨i, rfl⟩)),
      fun j => hle _ (.inr (.inr ⟨j, rfl⟩))⟩
    rcases hs with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact one_pos
    · exact hglg.abs_lt_one_of_zero ((hglg.2.2.2.1 _).2 (.inl ⟨i, rfl⟩))
    · exact hglg.abs_lt_one_of_zero ((hglg.2.2.2.1 _).2 (.inr ⟨j, rfl⟩))
  obtain ⟨v, Θ, hflow, hvw, hv0⟩ := hglg.exists_heightFlow D.tori_eq_empty hs0 hs1
    fun q hq => hglg.abs_lt_one_of_zero hq
  have hg₀ : g q₀ = 0 := (hgzero q₀).2 hq₀0
  have hw₀ : D.field q₀ ≠ 0 := fun h0 => by
    rcases (hgl.2.2.2.1 _).1 h0 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have := (hgl.2.2.2.2.1 i).2
      rw [hi, hq₀0] at this; exact lt_irrefl _ this
    · have := (hgl.2.2.2.2.2.1 j).2
      rw [hj, hq₀0] at this; exact lt_irrefl _ this
  have hv₀ : v q₀ ≠ 0 := by rwa [hvw q₀ (by simpa [hg₀] using hs0)]
  have hCL : IsClosed CL := isClosed_iUnion_of_finite fun i => (isCompact_range
    (D.contMDiff.continuous.comp (D.isCurveFamily_lower.continuous i))).isClosed
  have hCU : IsClosed CU := isClosed_iUnion_of_finite fun i => (isCompact_range
    (D.contMDiff.continuous.comp (D.isCurveFamily_upper.continuous i))).isClosed
  have hsurf : ∀ q ∈ (𝓡∂ 3).interior M, g q = 0 → q ∈ range D.inclusion := fun q hqi hq =>
    D.range_inclusion.symm.subset ⟨hqi, (hgzero q).1 hq⟩
  have hL := eventually_notMem_disc hflow hs0 hvw (fun c t hc => hglg.mfderiv_nonneg_of_curve hc)
    hsL hCL (fun i q hq => mem_iUnion.2 ⟨i, by
      obtain ⟨hqi, hq0, hcurve⟩ := hq
      show q ∈ range (D.inclusion ∘ D.lower i)
      rw [range_comp, D.range_lower]
      exact ⟨hsurf q hqi hq0, hcurve⟩⟩) hq₀i hg₀ hv₀ hq₀L
  have hU := eventually_notMem_disc hflow.neg hs0
    (fun q hq => congrArg (fun x => -x) (hvw q (by simpa using hq)))
    (fun c t hc => hglg.mfderiv_nonneg_of_curve_neg hc) (p := D.upperZero)
    (fun j => by simpa using hsU j) hCU (fun j q hq => mem_iUnion.2 ⟨j, by
      obtain ⟨hqi, hq0, hcurve⟩ := mem_ascendingTrace_neg.1 hq
      show q ∈ range (D.inclusion ∘ D.upper j)
      rw [range_comp, D.range_upper]
      exact ⟨hsurf q hqi hq0, hcurve⟩⟩) hq₀i (neg_eq_zero.2 hg₀) (neg_ne_zero.2 hv₀) hq₀U
  -- the move
  have hN' : N ∩ Φ.symm ⁻¹' {q | (∀ (i : Fin D.size) (c : ℝ → M),
      IsMIntegralCurveOn c D.field (Iic 0) → Tendsto c atBot (𝓝 (D.lowerZero i)) → c 0 = q →
        0 < g q) ∧ ∀ (j : Fin D.size) (c : ℝ → M),
      IsMIntegralCurveOn c (fun q => -D.field q) (Iic 0) →
        Tendsto c atBot (𝓝 (D.upperZero j)) → c 0 = q → 0 < -g q} ∈
      𝓝 (T.symm (T z₀)) := by
    rw [T.symm_apply_apply]
    refine inter_mem (hN.mem_nhds hz₀N) ?_
    refine (Φ.symm.contMDiffOn.continuousOn.continuousAt
      (Φ.open_target.mem_nhds hz₀)).preimage_mem_nhds ?_
    rw [show (Φ.symm : Space → M) z₀ = q₀ from hz₀q]
    exact hL.and hU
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
  have hKc : IsCompact (Φ.symm '' C) :=
    hC.image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono hCO)
  have hKs : Φ.symm '' C ⊆ Φ.source := fun q ⟨z, hz, hzq⟩ => hzq ▸ Φ.map_target' (hCO hz)
  have hKb : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ Φ.symm '' C := fun q hq h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hint q (hKs h)) hq
  have hbd : ∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q := fun τ q hq => hHout τ q (hKb q hq)
  have hfix1 : ∀ q ∉ Φ.symm '' C, (H 1).symm q = q := fun q hq => by
    conv_lhs => rw [← hHout 1 q hq]
    exact (H 1).symm_apply_apply q
  -- the signs are kept
  have hsg : ∀ q, (g ((H 1).symm q) < 0 ↔ D.height q < 0) ∧
      (g ((H 1).symm q) = 0 ↔ D.height q = 0) := fun q => by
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
    { D with
      height := g
      isGradientLike := hglg
      range_inclusion := by simp only [D.range_inclusion, hgzero] }
  let D₁ := D₀.pushforward (H 1) (hbd 1) (BalancedDiagram.preserves_of_isotopy H hH hH0)
  have hroomH : ∀ z ∈ bendRoom, (H 1).symm (Φ.symm z) = Φ.symm (k 1 z) := fun z hz => by
    obtain ⟨hkN, -⟩ := hk1 z (mem_closedBall_zero_iff.2 (norm_lt_of_mem_bendRoom hz).le)
    have e := (hHz 1 (k 1 z) (hNt hkN.1)).2
    rw [hlk] at e
    rw [← e, (H 1).symm_apply_apply]
  have hcurve : ∀ {c : ℝ → M} {I : Set ℝ}, IsMIntegralCurveOn c D₁.field I →
      IsMIntegralCurveOn ((H 1).symm ∘ c) D.field I := fun {c I} hc => by
    have h := isMIntegralCurveOn_pushField (H 1).symm hc
    rwa [show D₁.field = pushField (𝓡∂ 3) (𝓡∂ 3) (H 1) D.field from rfl,
      pushField_symm_pushField] at h
  refine ⟨D₁, Φ, m * κ, D₀.areDiffeomorphic_pushforward H hH hH0 hbd, ?_, ?_,
    ⟨mul_pos hm hκ, ?_, hroom, fun z hz => ?_, fun i c hc hct hc0 hmem => ?_,
      fun j c hc hct hc0 hmem => ?_⟩, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rw [D₁.range_inclusion, D.range_inclusion]
    exact Set.ext fun q => and_congr_right fun _ => (hsg q).2
  · refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds (hKb q hq),
      (eventually_nhdsSet_iff_forall.1 hgev) q hq] with x hx hx'
    show g ((H 1).symm x) = _
    rw [hfix1 x hx, hx']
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
    have hlim : Tendsto ((H 1).symm ∘ c) atBot (𝓝 (D.lowerZero i)) := by
      have h := ((H 1).symm.continuous.tendsto (H 1 (D.lowerZero i))).comp hct
      rwa [(H 1).symm_apply_apply] at h
    have hpos := hkN.2.1 i _ (hcurve hc) hlim e
    rw [← e] at hpos
    exact hc0.not_gt hpos
  · obtain ⟨z, hz, hzc⟩ := hmem
    obtain ⟨hkN, -⟩ := hk1 z (mem_closedBall_zero_iff.2 (norm_lt_of_mem_bendRoom hz).le)
    have e : ((H 1).symm ∘ c) 0 = Φ.symm (k 1 z) := by
      rw [comp_apply, ← hzc, hroomH z hz]
    have hrev : IsMIntegralCurveOn (((H 1).symm ∘ c) ∘ fun t => t * (-1))
        (fun q => -D.field q) (Iic 0) := by
      intro t ht
      have h1 := ((hcurve hc).comp_mul (-1)) t (show t * (-1) ∈ Ici (0 : ℝ) by simpa using ht)
      simp only [Pi.smul_apply, neg_one_smul] at h1
      exact h1.mono fun u hu => show u * (-1) ∈ Ici (0 : ℝ) by simpa using hu
    have hlim : Tendsto ((H 1).symm ∘ c) atTop (𝓝 (D.upperZero j)) := by
      have h := ((H 1).symm.continuous.tendsto (H 1 (D.upperZero j))).comp hct
      rwa [(H 1).symm_apply_apply] at h
    have hpos := hkN.2.2 j _ hrev
      (hlim.comp (by simpa using tendsto_neg_atBot_atTop (G := ℝ))) (by simpa using e)
    rw [← e] at hpos
    exact hc0.not_gt (neg_pos.1 hpos)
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

end Sutured.Moves

end
