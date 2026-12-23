/-
A band of the boundary raised to the edge of the cut side.
-/
import Canon.Bridge.Proofs.AnnulusLemma.DualSurface
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.FrameLifts
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.LiftedJoins

/-!
# A band raised to the edge of the cut side

Off the slab the edge of the cut side in the collar is the height three quarters of the depth. A
band of the boundary off the slab, raised to this height, is a band in the boundary of a piece of
the cut side, and its loops give the deck transformations of the loops under them.

## Main results

* `Canon.CutFrame.exists_lift_raised`
* `Canon.CutFrame.exists_raised_band`
* `Canon.CutFrame.exists_raised_across`
-/

noncomputable section

open Set Function Topology unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open AnnulusLemma (bandArc)
open scoped Manifold ContDiff

namespace Canon

/-- Up to the depth the profile is one half only at three quarters of it. -/
theorem collarProfile_eq_half_iff {T t : ℝ} (hT : 0 < T) (ht : t ≤ T) :
    collarProfile T t = 1 / 2 ↔ t = 3 * T / 4 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine le_antisymm (le_of_not_gt fun hlt => ?_) ((half_le_collarProfile_iff hT).1 h.ge)
    have h1 : (1 / 2 : ℝ) < 2 * t / T - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hT]; linarith
    have h2 : 2 * t / T - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hT]; linarith
    have := smoothTransition_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h2⟩ h1
    rw [smoothTransition_half] at this
    exact this.ne' (h.trans (by norm_num))
  · rw [← smoothTransition_half, collarProfile, h]
    congr 1
    field_simp
    ring

namespace CutFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  (D : CutFrame S) [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Off the slab the cut function is the profile up to the depth of the collar. -/
theorem cutFunction_collar_of_notMem {q : manifoldBoundary 3 M} {t : Ico (0 : ℝ) 1}
    (hq : (q : M) ∉ range D.slab) (ht : (t : ℝ) ≤ D.depth) :
    D.cutFunction (D.collar (q, t)) = collarProfile D.depth t := by
  rw [cutFunction, D.collarFactor_collar, D.slabFactor_collar (p := (q, t)) ht, slabFactor,
    if_neg hq, mul_one]

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Off the slab the point at three quarters of the depth is on the edge of the cut side. -/
theorem cutFunction_collar_eq_half {q : manifoldBoundary 3 M} {c : Ico (0 : ℝ) 1}
    (hq : (q : M) ∉ range D.slab) (hc : (c : ℝ) = 3 * D.depth / 4) :
    D.cutFunction (D.collar (q, c)) = 1 / 2 := by
  have hcT : (c : ℝ) ≤ D.depth := by rw [hc]; linarith [D.depth_pos]
  rw [D.cutFunction_collar_of_notMem hq hcT]
  exact (collarProfile_eq_half_iff D.depth_pos hcT).2 hc

variable {W : Type} [TopologicalSpace W] {p : W → M}

/-- **Raising to three quarters of the depth, lifted**: it commutes with the deck transformations,
avoids the surface from points of the boundary off it, and carries points of the boundary off the
slab that are joined in the core to a point above the depth to points joined to it in the cut
side. -/
theorem exists_lift_raised (hp : IsUniversalCover p) {c : Ico (0 : ℝ) 1}
    (hc : (c : ℝ) = 3 * D.depth / 4) :
    ∃ r : C(W, W), (∀ (δ : deckTransformations p) w, r (δ • w) = δ • r w) ∧
      (∀ w (hw : p w ∈ manifoldBoundary 3 M), p (r w) = D.collar (⟨p w, hw⟩, c)) ∧
      (∀ w, p w ∈ manifoldBoundary 3 M → p w ∉ S → JoinedIn (p ⁻¹' Sᶜ) w (r w)) ∧
      ∀ w v, p w ∈ manifoldBoundary 3 M → p w ∉ range D.slab →
        JoinedIn (p ⁻¹' D.cutCore) w v → p v ∉ D.collar '' {q | (q.2 : ℝ) ≤ D.depth} →
        JoinedIn (p ⁻¹' {q | 1 / 2 ≤ D.cutFunction q}) (r w) v := by
  obtain ⟨G, hG0, hGeq, hGp, hGfix, hGcore⟩ := D.exists_lift_raise hp
  have hT := D.depth_pos
  let c₃ : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have hz : ∀ {w} (hw : p w ∈ manifoldBoundary 3 M), D.collar (⟨p w, hw⟩, ⟨0, by simp⟩) = p w :=
    fun _ => D.isCollar.apply_zero _
  refine ⟨⟨fun w => G (c₃, w), by fun_prop⟩, fun δ w => hGeq δ (c₃, w), fun w hw => ?_,
    fun w hw hwS => ?_, fun w v hw hwD hj hv => ?_⟩
  · obtain ⟨t, ht, hpt⟩ := hGp c₃ w _ (hz hw)
    rw [ContinuousMap.coe_mk, hpt]
    refine congrArg D.collar (Prod.ext rfl (Subtype.ext ?_))
    rw [ht, hc]
    show max (0 : ℝ) (3 / 4 * D.depth) = 3 * D.depth / 4
    rw [max_eq_right (by positivity)]
    ring
  · let τ : I → I := fun s => ⟨3 / 4 * s, by linarith [s.2.1], by linarith [s.2.2]⟩
    refine ⟨⟨⟨fun s => G (τ s, w), G.continuous.comp (by fun_prop)⟩, ?_, ?_⟩, fun s => ?_⟩
    · show G (τ 0, w) = w
      rw [show τ 0 = 0 from Subtype.ext (by simp [τ]), hG0]
    · exact congrArg (fun v => G (v, w)) (Subtype.ext (by simp [τ, c₃]))
    · show p (G (τ s, w)) ∉ S
      obtain ⟨t, -, hpt⟩ := hGp (τ s) w _ (hz hw)
      rw [hpt, D.isCollar.mem_iff]
      exact hwS
  · let τ : I → I := fun s => ⟨3 / 4 + s / 4, by linarith [s.2.1], by linarith [s.2.2]⟩
    have hseg : JoinedIn (p ⁻¹' {q | 1 / 2 ≤ D.cutFunction q}) (G (c₃, w)) (G (1, w)) := by
      refine ⟨⟨⟨fun s => G (τ s, w), G.continuous.comp (by fun_prop)⟩, ?_, ?_⟩, fun s => ?_⟩
      · exact congrArg (fun v => G (v, w)) (Subtype.ext (by simp [τ, c₃]))
      · exact congrArg (fun v => G (v, w)) (Subtype.ext (by norm_num [τ]))
      · obtain ⟨t, ht, hpt⟩ := hGp (τ s) w _ (hz hw)
        have ht' : (t : ℝ) = (3 / 4 + s / 4) * D.depth :=
          ht.trans (max_eq_right (mul_nonneg (τ s).2.1 hT.le))
        show 1 / 2 ≤ D.cutFunction (p (G (τ s, w)))
        rw [hpt, D.cutFunction_collar_of_notMem hwD (by
          rw [ht']; nlinarith [mul_le_mul_of_nonneg_right s.2.2 hT.le])]
        exact (half_le_collarProfile_iff hT).2 (by rw [ht']; nlinarith [mul_nonneg s.2.1 hT.le])
    obtain ⟨γ, hγ⟩ := hj
    refine hseg.trans ⟨(γ.map (f := fun v => G (1, v)) (by fun_prop)).cast rfl (hGfix 1 v hv).symm,
      fun s => hGcore _ (hγ s)⟩

variable [LocallyPathConnectedSpace W] {Y : Type} [TopologicalSpace Y]

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A raised loop gives the deck transformation of the loop under it. -/
theorem loopDeck_raised (hp : IsUniversalCover p) {c : Ico (0 : ℝ) 1} {r : C(W, W)}
    (hrδ : ∀ (δ : deckTransformations p) w, r (δ • w) = δ • r w)
    (hrp : ∀ w (hw : p w ∈ manifoldBoundary 3 M), p (r w) = D.collar (⟨p w, hw⟩, c))
    (ι : C(Y, M)) {q : M} {y : Y} {u : W} (hu : q = p u) (hy : ι y = p (r u)) (γ : Path q q)
    (γY : Path y y) (hγ : ∀ s, γ s ∈ manifoldBoundary 3 M)
    (h : ∀ s, ι (γY s) = D.collar (⟨γ s, hγ s⟩, c)) :
    hp.loopDeck ι hy (FundamentalGroup.fromPath (qmk γY)) =
      hp.loopDeck (ContinuousMap.id M) hu (FundamentalGroup.fromPath (qmk γ)) := by
  obtain ⟨δ, Γ, hΓ, hδ⟩ := hp.exists_lift_loop (ContinuousMap.id M) hu γ
  refine (hp.loopDeck_of_lift ι hy γY ((Γ.map r.continuous).cast rfl (hrδ δ u).symm)
    fun s => ?_).trans hδ.symm
  show p (r (Γ s)) = _
  rw [hrp _ (show p (Γ s) ∈ _ by rw [hΓ]; exact hγ s), h]
  exact congrArg D.collar (Prod.ext (Subtype.ext (hΓ s)) rfl)

variable {ι : C(Y, M)} {ρ : M → Y}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [LocallyPathConnectedSpace W] in
/-- **The raised band** in a piece of the cut side. -/
theorem exists_raised_band (hρι : LeftInverse ρ ι)
    (hρ : ContinuousOn ρ (range ι))
    (hbd : ∀ y, y ∈ manifoldBoundary 3 Y ↔ D.cutFunction (ι y) = 1 / 2)
    {η₀ : C(Circle × ℝ, M)} (hη₀ : IsEmbedding η₀) (hη₀B : ∀ w, η₀ w ∈ manifoldBoundary 3 M)
    (hη₀o : IsOpen (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 M)))
    (hoff : ∀ w, η₀ w ∉ range D.slab) {c : Ico (0 : ℝ) 1} (hc : (c : ℝ) = 3 * D.depth / 4)
    (hmem : ∀ w, D.collar (⟨η₀ w, hη₀B w⟩, c) ∈ range ι) :
    ∃ η : C(Circle × ℝ, Y), (∀ w, ι (η w) = D.collar (⟨η₀ w, hη₀B w⟩, c)) ∧ IsEmbedding η ∧
      range η ⊆ manifoldBoundary 3 Y ∧
      IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 Y)) := by
  have hco := D.isCollar.isOpenEmbedding
  have hcb : Continuous fun w => D.collar (⟨η₀ w, hη₀B w⟩, c) := hco.continuous.comp (by fun_prop)
  let η : C(Circle × ℝ, Y) :=
    ⟨fun w => ρ (D.collar (⟨η₀ w, hη₀B w⟩, c)), hρ.comp_continuous hcb hmem⟩
  have hιη : ∀ w, ι (η w) = D.collar (⟨η₀ w, hη₀B w⟩, c) := fun w => by
    obtain ⟨y, hy⟩ := hmem w
    show ι (ρ _) = _
    rw [← hy, hρι]
  refine ⟨η, hιη, IsEmbedding.of_comp η.continuous ι.continuous ?_, ?_, ?_⟩
  · rw [show ι ∘ η = _ from funext hιη]
    exact hco.isEmbedding.comp ((isEmbedding_prodMkLeft c).comp (hη₀.codRestrict _ hη₀B))
  · rintro _ ⟨w, rfl⟩
    rw [hbd, hιη]
    exact D.cutFunction_collar_eq_half (hoff w) hc
  set U := D.collar '' {q | q.1 ∈ (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 M)) ∧
    (q.2 : ℝ) < D.depth}
  have hU : IsOpen U := hco.isOpenMap _
    ((hη₀o.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  convert hU.preimage (ι.continuous.comp continuous_subtype_val) using 1
  ext ⟨y, hy⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine ⟨(⟨η₀ w, hη₀B w⟩, c), ⟨mem_range_self w, ?_⟩, (hιη w).symm.trans (congrArg ι hw)⟩
    show (c : ℝ) < D.depth
    rw [hc]
    linarith [D.depth_pos]
  · rintro ⟨⟨q, t⟩, ⟨⟨w, hw⟩, ht⟩, he⟩
    replace ht : (t : ℝ) < D.depth := ht
    refine ⟨w, hρι.injective ((hιη w).trans (Eq.trans ?_ he))⟩
    have hq : (q : M) ∉ range D.slab := fun h => hoff w (hw.symm ▸ h)
    have hv : D.cutFunction (ι y) = 1 / 2 := (hbd y).1 hy
    rw [← show D.collar (q, t) = ι y from he, D.cutFunction_collar_of_notMem hq ht.le,
      collarProfile_eq_half_iff D.depth_pos ht.le] at hv
    exact congrArg D.collar (Prod.ext (Subtype.ext hw) (Subtype.ext (hc.trans hv.symm)))

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- **The element across the raised band**: a way round the band off the slab is raised into the
piece. -/
theorem exists_raised_across (hp : IsUniversalCover p) (hρι : LeftInverse ρ ι)
    (hρ : ContinuousOn ρ (range ι)) {x₀ : M}
    (hrange : range ι = connectedComponentIn {q | 1 / 2 ≤ D.cutFunction q} x₀)
    (hbd : ∀ y, y ∈ manifoldBoundary 3 Y ↔ D.cutFunction (ι y) = 1 / 2)
    {c : Ico (0 : ℝ) 1} (hc : (c : ℝ) = 3 * D.depth / 4) {r : C(W, W)}
    (hrδ : ∀ (δ : deckTransformations p) w, r (δ • w) = δ • r w)
    (hrp : ∀ w (hw : p w ∈ manifoldBoundary 3 M), p (r w) = D.collar (⟨p w, hw⟩, c))
    {η₀ : C(Circle × ℝ, M)} (hη₀B : ∀ w, η₀ w ∈ manifoldBoundary 3 M) {η : C(Circle × ℝ, Y)}
    (hιη : ∀ w, ι (η w) = D.collar (⟨η₀ w, hη₀B w⟩, c))
    {u : W} (hu : η₀ (1, 0) = p u) (hη : ι (η (1, 0)) = p (r u))
    {b : FundamentalGroup M (η₀ (1, 0))}
    (hb : (∃ ξ : Path (η₀ (1, -1)) (η₀ (1, 1)),
      (∀ s, ξ s ∈ manifoldBoundary 3 M \ (range D.slab ∪ η₀ '' {q | q.2 = 0})) ∧
      b = FundamentalGroup.fromPath (((qmk (bandArc η₀ (-1))).trans (qmk ξ)).trans
        (qmk (bandArc η₀ 1)).symm)) ∨ b = 1) :
    ∃ bY : FundamentalGroup Y (η (1, 0)),
      ((∃ ξ : Path (η (1, -1)) (η (1, 1)),
        (∀ s, ξ s ∈ manifoldBoundary 3 Y \ (ι ⁻¹' range D.slab ∪ η '' {q | q.2 = 0})) ∧
        bY = FundamentalGroup.fromPath (((qmk (bandArc η (-1))).trans (qmk ξ)).trans
          (qmk (bandArc η 1)).symm)) ∨ bY = 1) ∧
      hp.loopDeck ι hη bY = hp.loopDeck (ContinuousMap.id M) hu b := by
  rcases hb with ⟨ξ, hξ, rfl⟩ | rfl
  swap
  · exact ⟨1, Or.inr rfl, by rw [map_one, map_one]⟩
  have hco := D.isCollar.isOpenEmbedding
  have hξB : ∀ s, ξ s ∈ manifoldBoundary 3 M := fun s => (hξ s).1
  have hξD : ∀ s, ξ s ∉ range D.slab := fun s h => (hξ s).2 (Or.inl h)
  let cξ : I → M := fun s => D.collar (⟨ξ s, hξB s⟩, c)
  have hcξc : Continuous cξ := hco.continuous.comp (by fun_prop)
  have hcξ : range cξ ⊆ range ι := by
    rw [hrange]
    refine subset_connectedComponentIn_of_inter_nonempty (isPreconnected_range hcξc) ?_
      ⟨ι (η (1, -1)), ⟨0, ?_⟩, hrange ▸ mem_range_self _⟩
    · rintro _ ⟨s, rfl⟩
      exact (D.cutFunction_collar_eq_half (hξD s) hc).ge
    · rw [hιη]
      exact congrArg D.collar (Prod.ext (Subtype.ext ξ.source) rfl)
  let ξY : Path (η (1, -1)) (η (1, 1)) :=
    ⟨⟨fun s => ρ (cξ s), hρ.comp_continuous hcξc fun s => hcξ (mem_range_self s)⟩,
      by rw [← hρι (η (1, -1)), hιη]
         exact congrArg ρ (congrArg D.collar (Prod.ext (Subtype.ext ξ.source) rfl)),
      by rw [← hρι (η (1, 1)), hιη]
         exact congrArg ρ (congrArg D.collar (Prod.ext (Subtype.ext ξ.target) rfl))⟩
  have hιξ : ∀ s, ι (ξY s) = cξ s := fun s => by
    obtain ⟨y, hy⟩ := hcξ (mem_range_self s)
    show ι (ρ (cξ s)) = _
    rw [← hy, hρι]
  refine ⟨FundamentalGroup.fromPath (((qmk (bandArc η (-1))).trans (qmk ξY)).trans
    (qmk (bandArc η 1)).symm), Or.inl ⟨ξY, fun s => ⟨(hbd _).2 ?_, ?_⟩, rfl⟩, ?_⟩
  · rw [hιξ]
    exact D.cutFunction_collar_eq_half (hξD s) hc
  · rintro (h | ⟨w, hw, hwe⟩)
    · rw [mem_preimage, hιξ] at h
      exact hξD s ((D.collar_mem_slab _ (by rw [hc]; linarith [D.depth_pos])).1 h)
    · have h' := (congrArg ι hwe).symm.trans (hιη w)
      rw [hιξ] at h'
      exact (hξ s).2 (Or.inr ⟨w, hw, (congrArg (fun q => (q.1 : M)) (hco.injective h')).symm⟩)
  have h₀B : ∀ s, (((bandArc η₀ (-1)).trans ξ).trans (bandArc η₀ 1).symm) s ∈
      manifoldBoundary 3 M := fun s => by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [hη₀B _, hξB _, hη₀B _]
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine D.loopDeck_raised hp hrδ hrp ι hu hη _ _ h₀B fun s => ?_
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs with h1 h2
  · exact (hιη _).trans (congrArg D.collar (Prod.ext (Subtype.ext rfl) rfl))
  · exact (hιξ _).trans rfl
  · exact (hιη _).trans (congrArg D.collar (Prod.ext (Subtype.ext rfl) rfl))

end CutFrame

end Canon

end
