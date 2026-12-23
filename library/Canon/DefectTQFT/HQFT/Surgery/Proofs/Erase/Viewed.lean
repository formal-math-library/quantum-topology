/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Viewed

/-!
# The viewed map behind erased parts of a graph

A map carries the graph of a filling into a graph that is presented without link components.
Off the larger graph the map of the smaller filling is that of the larger one, so the homotopy
to the map seen by the viewer acts on it, cut off near the larger graph.  Along a curve that
misses the larger graph both homotopies are images of one square, so give homotopic paths.

## Main results

* `ShortProofs.SurgeryHQFT.exists_viewed_erased`: the map seen by the viewer.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Topology FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The points of a ribbon graph form a compact set. -/
theorem isCompact_graph_support {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) :
    IsCompact Γ.support := by
  have hc : ∀ (e : ℝ × ℝ × ℝ → W.W), IsBoxEmbedding W e → ∀ K ⊆ box, IsCompact K →
      IsCompact (e '' K) := by
    rintro e ⟨U, -, hU, hs, -⟩ K hK hKc
    exact hKc.image_of_continuousOn (hs.continuousOn.mono (hK.trans hU))
  refine (isCompact_iUnion fun c => hc _ (Γ.isBoxEmbedding_coupon c) _ ?_ ?_).union
    (isCompact_iUnion fun a => hc _ (Γ.isBoxEmbedding_arc a) _ ?_ ?_)
  · exact prod_mono subset_rfl (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num)))
  · exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  · exact prod_mono (singleton_subset_iff.2 (by norm_num))
      (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num)))
  · exact isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)

/-- A graph drawn by a presentation is below the closed cap of height `1`. -/
theorem exists_capHeight_lt_of_mem_support {P : Filling S φ} (Q : SurgeryPresentation P)
    {z : P.bare.W} (hz : z ∈ P.graph.support) :
    ∃ y, Q.surgery y = z ∧ capHeight (y : EuclideanSpace ℝ (Fin 4)) < 1 := by
  have low : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 < 1 → capHeight (Knot.stereoInv p) < 1 :=
    fun p hp => by
      rw [capHeight_stereoInv, add_lt_iff_neg_left]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  rcases hz with hz | hz <;> simp only [mem_iUnion, mem_image] at hz <;>
    obtain ⟨c, ⟨s, t, r⟩, hq, rfl⟩ := hz
  · obtain ⟨hs, ht, rfl : r = 0⟩ := hq
    refine ⟨_, (Q.coupon_eq c _ ⟨hs, ht, by norm_num⟩).symm, low _ ?_⟩
    simp [drawnCoupon, spacePoint_apply_two]
  · obtain ⟨rfl : s = 1 / 2, ht, rfl : r = 0⟩ := hq
    refine ⟨_, (Q.arc_eq c _ ⟨⟨by norm_num, by norm_num⟩, ht, by norm_num⟩).symm, low _ ?_⟩
    have := (abs_le.1 (abs_im_drawnPoint_le Q.word (Q.slot c)
      (drawnAngle (Q.turns c) (1 - t)))).1
    simp [drawnArc, spacePoint_apply_two]
    linarith

/-- **The map seen by the viewer behind erased parts of a graph**: along curves from high points
that miss the larger graph it gives the paths that the larger presentation gives. -/
theorem exists_viewed_erased {P Pu : Filling S φ} {j : P.bare.W → Pu.bare.W}
    (hG : P.GraphImage Pu j) (hj : Continuous j) (Qu : SurgeryPresentation Pu)
    (hQu : Qu.components = 0)
    (τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.bare.W)
    (hτ : ∀ y, j (τ y) = Qu.surgery y) :
    ∃ (g : C(↥P.graph.supportᶜ, X)) (H : P.map.Homotopy g),
      (∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
        ∀ h, g ⟨τ (Knot.stereoInv p), h⟩ = x) ∧
      ∀ l : ℝ → EuclideanSpace ℝ (Fin 3), Continuous l → 1 ≤ l 0 2 →
        (∀ s ∈ unitInterval, Qu.surgery (Knot.stereoInv (l s)) ∈ Pu.graph.supportᶜ) →
        ∀ (z : ↥P.graph.supportᶜ) (zu : ↥Pu.graph.supportᶜ),
          (z : P.bare.W) = τ (Knot.stereoInv (l 1)) →
          (zu : Pu.bare.W) = Qu.surgery (Knot.stereoInv (l 1)) →
          ∀ (e : P.map z = Pu.map zu) (p : Path x (Qu.viewed zu)) (p₁ : Path x (g z)),
            LiesAlong Qu.viewed (fun s => Qu.surgery (Knot.stereoInv (l s))) p →
            LiesAlong g (fun s => τ (Knot.stereoInv (l s))) p₁ →
            (p₁.trans (H.evalAt z).symm).Homotopic
              ((p.trans (Qu.homotopy.evalAt zu).symm).cast rfl e) := by
  classical
  have he : IsEmpty (Fin Qu.components) := hQu ▸ inferInstance
  have hcompl : ∀ y, y ∈ Qu.link.toSphere.complement := fun y => by
    rw [Knot.Link.mem_complement]
    exact fun i => isEmptyElim i
  obtain ⟨_, -, _, _, _, hemb, -⟩ := Qu.isSurgeryMap
  have hsc : Continuous Qu.surgery :=
    hemb.continuous.comp (continuous_id.subtype_mk hcompl)
  have hsi : Function.Injective Qu.surgery := fun y y' h =>
    congrArg Subtype.val (hemb.injective (a₁ := ⟨y, hcompl y⟩) (a₂ := ⟨y', hcompl y'⟩) h)
  -- a weight that is `1` above the drawing and `0` near it
  let A : Set Pu.bare.W := Qu.surgery '' {y | 1 ≤ capHeight (y : EuclideanSpace ℝ (Fin 4))}
  have hA : IsCompact A :=
    (isClosed_le continuous_const (by unfold capHeight; fun_prop)).isCompact.image hsc
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_graph_support Pu.graph).isClosed hA.isClosed <| by
      rw [disjoint_left]
      rintro z hz ⟨y, hy, rfl⟩
      obtain ⟨y', hy', hlow⟩ := exists_capHeight_lt_of_mem_support Qu hz
      exact (not_lt.2 hy) (hsi hy' ▸ hlow)
  let μ : Pu.bare.W → I := fun z => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * f z - 1)
  have hμc : Continuous μ := by fun_prop
  have hμ1 : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
      μ (Qu.surgery (Knot.stereoInv p)) = 1 := fun p hp => by
    have : f (Qu.surgery (Knot.stereoInv p)) = 1 := hf1 ⟨_, by
      show 1 ≤ capHeight _
      rw [capHeight_stereoInv, le_add_iff_nonneg_right]
      exact div_nonneg (by linarith) (by positivity), rfl⟩
    exact Set.projIcc_of_right_le _ (by rw [this]; norm_num)
  -- the homotopy cut off near the larger graph
  let F : I × ↥P.graph.supportᶜ → X := fun q =>
    if h : j q.2 ∈ Pu.graph.supportᶜ then Qu.homotopy (q.1 * μ (j q.2), ⟨_, h⟩) else P.map q.2
  have hnear : ∀ q : I × ↥P.graph.supportᶜ, f (j q.2) < 1 / 2 → F q = P.map q.2 := fun q hq => by
    by_cases h : j q.2 ∈ Pu.graph.supportᶜ
    · have h0 : μ (j q.2) = 0 := Set.projIcc_of_le_left _ (by linarith)
      simp only [F, dif_pos h, h0, mul_zero]
      exact (Qu.homotopy.apply_zero _).trans (hG.map_eq q.2 q.2.2 h)
    · simp only [F, dif_neg h]
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun q => by
    have hjq : Continuous fun q : I × ↥P.graph.supportᶜ => j q.2 :=
      hj.comp (continuous_subtype_val.comp continuous_snd)
    by_cases h : j q.2 ∈ Pu.graph.supportᶜ
    · have ho : IsOpen {q : I × ↥P.graph.supportᶜ | j q.2 ∈ Pu.graph.supportᶜ} :=
        (isCompact_graph_support Pu.graph).isClosed.isOpen_compl.preimage hjq
      refine ContinuousOn.continuousAt ?_ (ho.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have : (fun r : {q : I × ↥P.graph.supportᶜ | j q.2 ∈ Pu.graph.supportᶜ} => F r) =
          fun r => Qu.homotopy (r.1.1 * μ (j r.1.2), ⟨_, r.2⟩) := funext fun r => dif_pos r.2
      show Continuous fun r : {q : I × ↥P.graph.supportᶜ | j q.2 ∈ Pu.graph.supportᶜ} => F r
      rw [this]
      fun_prop
    · refine (P.map.continuous.comp continuous_snd).continuousAt.congr
        (Filter.eventuallyEq_of_mem ((isOpen_lt (f.continuous.comp hjq) continuous_const).mem_nhds
          (show f (j q.2) < 1 / 2 from ?_)) fun r hr => (hnear r hr).symm)
      rw [hf0 (not_not.1 h)]
      norm_num
  have hF0 : ∀ z, F (0, z) = P.map z := fun z => by
    by_cases h : j z ∈ Pu.graph.supportᶜ
    · simp only [F, dif_pos h, zero_mul]
      exact (Qu.homotopy.apply_zero _).trans (hG.map_eq z z.2 h)
    · simp only [F, dif_neg h]
  let g : C(↥P.graph.supportᶜ, X) := ⟨fun z => F (1, z), by fun_prop⟩
  let H : P.map.Homotopy g := ⟨⟨F, hFc⟩, hF0, fun _ => rfl⟩
  have hFin : ∀ t (z : ↥P.graph.supportᶜ) (zu : ↥Pu.graph.supportᶜ), j z = zu →
      F (t, z) = Qu.homotopy (t * μ zu, zu) := fun t z zu h => by
    obtain ⟨w, hw⟩ := zu
    change j z = w at h
    subst h
    exact dif_pos hw
  refine ⟨g, H, fun p hp h => ?_, fun l hl hl0 hlu z zu hz hzu e p p₁ hp hp₁ => ?_⟩
  · have hu : Qu.surgery (Knot.stereoInv p) ∈ Pu.graph.supportᶜ := fun hs => by
      obtain ⟨y, hy, hlow⟩ := exists_capHeight_lt_of_mem_support Qu hs
      rw [hsi hy, capHeight_stereoInv, add_lt_iff_neg_left] at hlow
      exact (not_lt.2 (div_nonneg (by linarith) (by positivity))) hlow
    show F (1, _) = x
    rw [hFin _ _ ⟨_, hu⟩ (hτ _), hμ1 p hp, one_mul]
    exact (Qu.homotopy.apply_one _).trans (Qu.viewed_high p hp hu)
  -- both paths are images of paths in one square
  let c : ℝ → ↥Pu.graph.supportᶜ := fun s =>
    ⟨_, hlu (Set.projIcc (0 : ℝ) 1 zero_le_one s) (Subtype.coe_prop _)⟩
  have hcc : Continuous c := (hsc.comp (Knot.isOpenEmbedding_stereoInv.continuous.comp
    (hl.comp (continuous_subtype_val.comp continuous_projIcc)))).subtype_mk _
  have hcs : ∀ s : I, (c s : Pu.bare.W) = Qu.surgery (Knot.stereoInv (l s)) := fun s => by
    simp [c, Set.projIcc_val]
  have hc1 : c 1 = zu := Subtype.ext (by simpa [hzu] using hcs 1)
  let K : C(ℝ × ℝ, X) :=
    ⟨fun a => Qu.homotopy (Set.projIcc (0 : ℝ) 1 zero_le_one a.2, c a.1), by fun_prop⟩
  have hK : ∀ (s t : I), K ((s : ℝ), (t : ℝ)) = Qu.homotopy (t, c s) := fun s t => by
    simp [K, Set.projIcc_val]
  let m : I := μ (c 1)
  let a₀ : Path ((0 : ℝ), (1 : ℝ)) (1, 1) := ⟨⟨fun s => ((s : ℝ), 1), by fun_prop⟩, rfl, rfl⟩
  let a₁ : Path ((1 : ℝ), (1 : ℝ)) (1, 0) :=
    ⟨⟨fun s => (1, 1 - (s : ℝ)), by fun_prop⟩, by simp, by simp⟩
  let b₀ : Path ((0 : ℝ), (1 : ℝ)) (1, (m : ℝ)) :=
    ⟨⟨fun s => ((s : ℝ), (μ (c s) : ℝ)), by fun_prop⟩, Prod.ext rfl (by
      have h1 := hμ1 (l 0) hl0
      have h2 := hcs 0
      simp only [Icc.coe_zero] at h2
      simp [h2, h1]), rfl⟩
  let b₁ : Path ((1 : ℝ), (m : ℝ)) (1, 0) :=
    ⟨⟨fun s => (1, (1 - (s : ℝ)) * m), by fun_prop⟩, by simp, by simp⟩
  have hA0 : ∀ s, p s = K (a₀ s) := fun s => by
    obtain ⟨h, hs⟩ := hp s
    refine hs.trans ((Qu.homotopy.apply_one _).symm.trans ?_)
    rw [show K (a₀ s) = Qu.homotopy (1, c s) from hK s 1]
    congr 2
    exact Subtype.ext (hcs s).symm
  have hA1 : ∀ s, (Qu.homotopy.evalAt zu).symm s = K (a₁ s) := fun s => by
    rw [← hc1]
    exact (hK 1 (unitInterval.symm s)).symm
  have hjz : ∀ s : I, j (τ (Knot.stereoInv (l s))) = c s := fun s => (hτ _).trans (hcs s).symm
  have hB0 : ∀ s, p₁ s = K (b₀ s) := fun s => by
    obtain ⟨h, hs⟩ := hp₁ s
    refine hs.trans ?_
    show F (1, _) = _
    rw [hFin _ _ (c s) (hjz s), one_mul]
    exact (hK s _).symm
  have hB1 : ∀ s, (H.evalAt z).symm s = K (b₁ s) := fun s => by
    show F (unitInterval.symm s, z) = _
    rw [hFin _ _ zu (by rw [hz, hzu, hτ]), ← hc1]
    exact (hK 1 (unitInterval.symm s * m)).symm
  -- paths with pointwise these values are the images, up to the names of their ends
  have image : ∀ {u₀ u₁ u₂ : X} {r₀ r₁ r₂ : ℝ × ℝ} (q : Path u₀ u₁) (q' : Path u₁ u₂)
      (d : Path r₀ r₁) (d' : Path r₁ r₂), (∀ s, q s = K (d s)) → (∀ s, q' s = K (d' s)) →
      ∀ (h₀ : u₀ = K r₀) (h₂ : u₂ = K r₂),
        q.trans q' = ((d.trans d').map K.continuous).cast h₀ h₂ := by
    intro u₀ u₁ u₂ r₀ r₁ r₂ q q' d d' h h' h₀ h₂
    ext s
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · exact h _
    · exact h' _
  have ha : x = K (0, 1) := by simpa using hA0 0
  have hb : P.map z = K (1, 0) := by simpa using hB1 1
  rw [image p₁ _ b₀ b₁ hB0 hB1 ha hb,
    show (p.trans (Qu.homotopy.evalAt zu).symm).cast rfl e =
      ((a₀.trans a₁).map K.continuous).cast ha hb by
        rw [image p _ a₀ a₁ hA0 hA1 ha (e.symm.trans hb)]; rfl]
  exact ((SimplyConnectedSpace.paths_homotopic _ _).map K).pathCast ha hb

end ShortProofs.SurgeryHQFT

end
