/-
Motions of the boundary of a three-manifold supported in plane charts extend inwards.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Shallow motions

A homeomorphism of the plane that rests off a compact set shrinks linearly to the identity along
a half line.  So a motion of the boundary of a compact three-manifold in a plane chart extends to
the manifold by a motion that rests at all deep points.

## Main results

* `Sutured.GoodSurface.exists_shallowMoves`: a deep set and the extensions.
* `Sutured.GoodSurface.isOpenEmbedding_plane_boundary`: plane charts of the boundary.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.GoodSurface

/-- A plane motion shrunk by the factor `l`. -/
def shrunk (r : ℝ × ℝ → ℝ × ℝ) (l : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  x + l • (r (l⁻¹ • x) - l⁻¹ • x)

theorem continuous_shrunk {r : ℝ × ℝ → ℝ × ℝ} (hr : Continuous r) {C : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hout : ∀ x ∉ C, r x = x) :
    Continuous fun p : ℝ × ℝ × ℝ => shrunk r p.1 p.2 := by
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn ((hr.sub continuous_id).continuousOn)
  have hD' : ∀ y, ‖r y - y‖ ≤ max D 0 := fun y => by
    by_cases hy : y ∈ C
    · exact (hD y hy).trans (le_max_left _ _)
    · simp [hout y hy]
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 = 0
  · have h2 : Tendsto (fun q : ℝ × ℝ × ℝ => q.1 • (r (q.1⁻¹ • q.2) - q.1⁻¹ • q.2)) (𝓝 p) (𝓝 0) := by
      refine squeeze_zero_norm (fun q => (norm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hD' _) (norm_nonneg _))) ?_
      have h : Continuous fun q : ℝ × ℝ × ℝ => ‖q.1‖ * max D 0 := by fun_prop
      simpa [hp] using h.tendsto p
    have h3 := (continuous_snd.tendsto p).add h2
    rw [add_zero] at h3
    show Tendsto _ (𝓝 p) (𝓝 (shrunk r p.1 p.2))
    simpa [shrunk, hp] using h3
  · have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1⁻¹ • q.2) p :=
      (continuousAt_fst.inv₀ hp).smul continuousAt_snd
    exact continuousAt_snd.add (continuousAt_fst.smul ((hr.continuousAt.comp h1).sub h1))

theorem shrunk_shrunk {r s : ℝ × ℝ → ℝ × ℝ} (h : ∀ x, s (r x) = x) (l : ℝ) (x : ℝ × ℝ) :
    shrunk s l (shrunk r l x) = x := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [shrunk]
  · have e : ∀ (q : ℝ × ℝ → ℝ × ℝ) y, shrunk q l y = l • q (l⁻¹ • y) := fun q y => by
      rw [shrunk, smul_sub, smul_inv_smul₀ hl]
      abel
    rw [e, e, inv_smul_smul₀ hl, h, smul_inv_smul₀ hl]

/-- A compactly supported homeomorphism of the plane extends to the half space by one that rests
at depth one and beyond. -/
theorem exists_planeCone (r : ℝ × ℝ ≃ₜ ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hout : ∀ x ∉ C, r x = x) :
    ∃ (R : EuclideanHalfSpace 1 × (ℝ × ℝ) ≃ₜ EuclideanHalfSpace 1 × (ℝ × ℝ))
      (K : Set (EuclideanHalfSpace 1 × (ℝ × ℝ))), IsCompact K ∧
      (∀ p ∈ K, halfLineCoord p.1 ≤ 1) ∧ (∀ p ∉ K, R p = p) ∧
      (∀ x, R (halfLineMk 0, x) = (halfLineMk 0, r x)) ∧ ∀ p, (R p).1 = p.1 := by
  let l : EuclideanHalfSpace 1 → ℝ := fun t => max (1 - halfLineCoord t) 0
  have hl : Continuous l := (continuous_const.sub continuous_halfLineCoord).max continuous_const
  have hout' : ∀ x ∉ C, r.symm x = x := fun x hx => r.injective (by simp [hout x hx])
  let R : EuclideanHalfSpace 1 × (ℝ × ℝ) ≃ₜ EuclideanHalfSpace 1 × (ℝ × ℝ) :=
    { toFun := fun p => (p.1, shrunk r (l p.1) p.2)
      invFun := fun p => (p.1, shrunk r.symm (l p.1) p.2)
      left_inv := fun p => Prod.ext rfl (shrunk_shrunk r.symm_apply_apply _ _)
      right_inv := fun p => Prod.ext rfl (shrunk_shrunk r.apply_symm_apply _ _)
      continuous_toFun := continuous_fst.prodMk
        ((continuous_shrunk r.continuous hC hout).comp ((hl.comp continuous_fst).prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk ((continuous_shrunk r.symm.continuous hC hout').comp
        ((hl.comp continuous_fst).prodMk continuous_snd)) }
  obtain ⟨ρ, hρ⟩ := hC.isBounded.subset_closedBall 0
  refine ⟨R, (halfLineMk '' Icc 0 1) ×ˢ Metric.closedBall 0 (max ρ 0),
    (isCompact_Icc.image continuous_halfLineMk).prod (isCompact_closedBall _ _), ?_, ?_, ?_,
    fun _ => rfl⟩
  · rintro ⟨_, x⟩ ⟨⟨τ, hτ, rfl⟩, -⟩
    simpa [halfLineCoord_mk_of_nonneg hτ.1] using hτ.2
  · rintro ⟨t, x⟩ hp
    refine Prod.ext rfl ?_
    show shrunk r (l t) x = x
    have hl0 : 0 ≤ l t := le_max_right _ _
    rcases hl0.eq_or_lt with h0 | h0
    · simp [shrunk, ← h0]
    · have hl1 : l t ≤ 1 := max_le (by linarith [halfLineCoord_nonneg t]) zero_le_one
      have ht : t ∈ halfLineMk '' Icc 0 1 := ⟨halfLineCoord t, ⟨halfLineCoord_nonneg t, by
        have := (lt_max_iff.1 h0).resolve_right (lt_irrefl 0); linarith⟩, halfLineMk_coord t⟩
      have hx : (l t)⁻¹ • x ∉ C := fun hxC => hp ⟨ht, mem_closedBall_zero_iff.2 <| by
        have h := mem_closedBall_zero_iff.1 (hρ hxC)
        calc ‖x‖ = l t * ‖(l t)⁻¹ • x‖ := by
              rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, mul_inv_cancel_left₀ h0.ne']
          _ ≤ 1 * max ρ 0 := mul_le_mul hl1 (h.trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
          _ = max ρ 0 := one_mul _⟩
      simp [shrunk, hout _ hx]
  · intro x
    refine Prod.ext rfl ?_
    show shrunk r (l (halfLineMk 0)) x = r x
    simp [shrunk, l, halfLineCoord_mk_of_nonneg le_rfl]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- A continuous injection of the plane into the boundary is an open embedding. -/
theorem isOpenEmbedding_plane_boundary {f : ℝ × ℝ → (𝓡∂ 3).boundary M} (hf : Continuous f)
    (hfi : Injective f) : IsOpenEmbedding f := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  exact .of_continuous_injective_isOpenMap hf hfi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := ℝ × ℝ) (by simp) continuous_id injective_id
      (fun p => ⟨(Homeomorph.refl _).toOpenPartialHomeomorph, mem_univ p⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩) hf hfi)

/-- **Shallow motions.**  Given a compact set `Y` of interior points there are an open set `V`
and a closed set `P ⊆ V` which is a neighbourhood of `Y` and of a point in every component of
the interior, and every motion of the boundary in a plane chart extends to a homeomorphism of the
manifold that rests on `V`. -/
theorem exists_shallowMoves {Y : Set M} (hY : IsCompact Y) (hYi : Y ⊆ (𝓡∂ 3).interior M) :
    ∃ V P : Set M, IsOpen V ∧ IsClosed P ∧ P ⊆ V ∧ (∀ y ∈ Y, P ∈ 𝓝 y) ∧
      (∀ x ∈ (𝓡∂ 3).interior M, ∃ y ∈ connectedComponentIn ((𝓡∂ 3).interior M) x, P ∈ 𝓝 y) ∧
      ∀ (f : ℝ × ℝ → (𝓡∂ 3).boundary M), Continuous f → Injective f →
        ∀ (r : ℝ × ℝ ≃ₜ ℝ × ℝ) (C : Set (ℝ × ℝ)), IsCompact C → (∀ x ∉ C, r x = x) →
          ∃ T : M ≃ₜ M, EqOn T id V ∧ (∀ x, T (f x) = f (r x)) ∧
            ∀ b ∈ (𝓡∂ 3).boundary M, b ∉ (fun x => (f x : M)) '' C → T b = b := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  obtain ⟨c, -, hco, hc0, hcint⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  change EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M at c
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  -- the shallow layers
  let low : ℝ → Set M := fun a => c '' ((halfLineMk '' Icc 0 a) ×ˢ univ)
  have hlowc : ∀ a, IsClosed (low a) := fun a =>
    (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
      hco.continuous).isClosed
  have hmem : ∀ {a : ℝ} {q}, c q ∈ low a ↔ halfLineCoord q.1 ≤ a := by
    intro a q
    constructor
    · rintro ⟨q', ⟨⟨τ, hτ, hq'⟩, -⟩, he⟩
      rw [hco.injective he] at hq'
      rw [← hq', halfLineCoord_mk_of_nonneg hτ.1]
      exact hτ.2
    · intro h
      exact ⟨q, ⟨⟨halfLineCoord q.1, ⟨halfLineCoord_nonneg _, h⟩, halfLineMk_coord _⟩, mem_univ _⟩,
        rfl⟩
  -- the depth of `Y`
  obtain ⟨ε, hε, hε'⟩ : ∃ ε, 0 < ε ∧ ∀ y ∈ Y, y ∉ low ε := by
    by_contra hcon
    push Not at hcon
    have hne : ∀ n : ℕ, (Y ∩ low (1 / (n + 1))).Nonempty := fun n => by
      obtain ⟨y, hy, hy'⟩ := hcon (1 / (n + 1)) (by positivity)
      exact ⟨y, hy, hy'⟩
    have hanti : ∀ n : ℕ, Y ∩ low (1 / ((n + 1 : ℕ) + 1)) ⊆ Y ∩ low (1 / (n + 1)) := fun n => by
      refine inter_subset_inter_right _ (image_mono (prod_mono ?_ subset_rfl))
      refine image_mono (Icc_subset_Icc_right ?_)
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n : ℕ => Y ∩ low (1 / (n + 1))) hanti hne (hY.inter_right (hlowc _))
      fun n => hY.isClosed.inter (hlowc _)
    rw [mem_iInter] at hy
    obtain ⟨q, -, rfl⟩ := (hy 0).2
    have h0 : halfLineCoord q.1 ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      linarith [hmem.1 (hy n).2]
    have hq1 : q.1 = halfLineMk 0 := by
      rw [← halfLineMk_coord q.1, le_antisymm h0 (halfLineCoord_nonneg _)]
    have hint : (𝓡∂ 3).IsInteriorPoint (c q) := hYi (hy 0).1
    rw [show c q = q.2 from by rw [← hc0 q.2, ← hq1]] at hint
    exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 q.2.2 hint
  -- collar coordinates of depth one at `ε / 3`
  let sc : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun t =>
    halfLineMk (ε / 3 * halfLineCoord t)
  refine ⟨(low (ε / 3))ᶜ, (c '' {q | halfLineCoord q.1 < ε / 2})ᶜ, (hlowc _).isOpen_compl,
    (hco.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).isClosed_compl, ?_, ?_, ?_, fun f hf hfi r C hC hout => ?_⟩
  · rintro x hx ⟨q, hq, rfl⟩
    exact hx ⟨q, show halfLineCoord q.1 < ε / 2 by
      linarith [hmem.1 (mem_image_of_mem c hq)], rfl⟩
  · intro y hy
    refine mem_of_superset ((hlowc ε).isOpen_compl.mem_nhds (hε' y hy)) ?_
    rintro x hx ⟨q, hq, rfl⟩
    exact hx (hmem.2 (by linarith [show halfLineCoord q.1 < ε / 2 from hq]))
  · intro x hx
    by_cases h : x ∈ low ε
    · obtain ⟨⟨t, b⟩, -, rfl⟩ := h
      have ht : 0 < halfLineCoord t := by
        by_contra hn
        have h1 : t = halfLineMk 0 := by
          rw [← halfLineMk_coord t, le_antisymm (not_lt.1 hn) (halfLineCoord_nonneg _)]
        have hint : (𝓡∂ 3).IsInteriorPoint (c (t, b)) := hx
        rw [h1, hc0] at hint
        exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 b.2 hint
      have hmin : 0 < min (halfLineCoord t) (2 * ε) := lt_min ht (by linarith)
      have hpc : IsPreconnected ((fun τ => c (halfLineMk τ, b)) '' Ici (min (halfLineCoord t) (2 * ε))) :=
        isPreconnected_Ici.image _ (hco.continuous.comp
          ((continuous_halfLineMk).prodMk continuous_const)).continuousOn
      refine ⟨c (halfLineMk (2 * ε), b), ?_, ?_⟩
      · refine hpc.subset_connectedComponentIn ⟨halfLineCoord t, mem_Ici.2 (min_le_left _ _), by
          simp [halfLineMk_coord]⟩ ?_ ⟨2 * ε, mem_Ici.2 (min_le_right _ _), rfl⟩
        rintro _ ⟨τ, hτ, rfl⟩
        refine hcint _ _ ?_
        rw [halfLineCoord_mk_of_nonneg (le_trans hmin.le hτ)]
        exact hmin.trans_le hτ
      · refine mem_of_superset ((hlowc ε).isOpen_compl.mem_nhds fun h' => ?_) ?_
        · have := hmem.1 h'
          rw [halfLineCoord_mk_of_nonneg (by linarith)] at this
          linarith
        · rintro z hz ⟨q, hq, rfl⟩
          exact hz (hmem.2 (by linarith [show halfLineCoord q.1 < ε / 2 from hq]))
    · refine ⟨x, mem_connectedComponentIn hx, mem_of_superset ((hlowc ε).isOpen_compl.mem_nhds h) ?_⟩
      rintro z hz ⟨q, hq, rfl⟩
      exact hz (hmem.2 (by linarith [show halfLineCoord q.1 < ε / 2 from hq]))
  · obtain ⟨R, K, hK, hK1, hKout, hR0, -⟩ := exists_planeCone r hC hout
    have hsc : IsOpenEmbedding sc := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_halfLineMk.comp (continuous_const.mul continuous_halfLineCoord))
        (fun s t h => ?_) ?_
      · have h' := congrArg halfLineCoord h
        simp only [sc] at h'
        rw [halfLineCoord_mk_of_nonneg (mul_nonneg (by positivity) (halfLineCoord_nonneg _)),
          halfLineCoord_mk_of_nonneg (mul_nonneg (by positivity) (halfLineCoord_nonneg _))] at h'
        rw [← halfLineMk_coord s, ← halfLineMk_coord t, mul_left_cancel₀ (by positivity) h']
      · refine IsOpenMap.of_inverse (f' := fun t => halfLineMk ((ε / 3)⁻¹ * halfLineCoord t))
          (continuous_halfLineMk.comp (continuous_const.mul continuous_halfLineCoord)) ?_ ?_
        · intro t
          simp only [sc]
          rw [halfLineCoord_mk_of_nonneg (mul_nonneg (by positivity) (halfLineCoord_nonneg _)),
            mul_inv_cancel_left₀ (by positivity), halfLineMk_coord]
        · intro t
          simp only [sc]
          rw [halfLineCoord_mk_of_nonneg (mul_nonneg (by positivity) (halfLineCoord_nonneg _)),
            inv_mul_cancel_left₀ (by positivity), halfLineMk_coord]
    have hj : IsOpenEmbedding fun p : EuclideanHalfSpace 1 × (ℝ × ℝ) => c (sc p.1, f p.2) :=
      hco.comp (hsc.prodMap (isOpenEmbedding_plane_boundary hf hfi))
    obtain ⟨T, hT, hTout⟩ := Canon.exists_homeomorph_extend hj R hK hKout
    have hsc0 : sc (halfLineMk 0) = halfLineMk 0 := by
      simp [sc, halfLineCoord_mk_of_nonneg le_rfl]
    have hf0 : ∀ x, (f x : M) = c (sc (halfLineMk 0), f x) := fun x => by rw [hsc0, hc0]
    refine ⟨T, fun x hx => hTout x ?_, fun x => ?_, fun b hb hbC => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      refine hx (hmem.2 ?_)
      simp only [sc]
      rw [halfLineCoord_mk_of_nonneg (mul_nonneg (by positivity) (halfLineCoord_nonneg _))]
      exact mul_le_of_le_one_right (by positivity) (hK1 p hp)
    · have h := hT (halfLineMk 0, x)
      rw [hR0] at h
      rwa [hf0 x, hf0 (r x)]
    · by_cases hr : ∃ x, (f x : M) = b
      · obtain ⟨x, rfl⟩ := hr
        have h := hT (halfLineMk 0, x)
        rw [hR0, hout x fun hxC => hbC ⟨x, hxC, rfl⟩] at h
        simpa [← hf0] using h
      · refine hTout b ?_
        rintro ⟨⟨t, x⟩, -, he⟩
        have he' : c (sc t, f x) = c (halfLineMk 0, ⟨b, hb⟩) := he.trans (hc0 ⟨b, hb⟩).symm
        exact hr ⟨x, congrArg Subtype.val (Prod.ext_iff.1 (hco.injective he')).2⟩

end Sutured.GoodSurface
