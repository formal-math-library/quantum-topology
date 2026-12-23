/-
Two balls joined through a slab, and components cut out by clopen pieces.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.CutBalls
import Canon.Lemmas.SkeinStructure.Guts.BallSplit

/-!
# Joining balls through a slab

Two disjoint balls at the two sides of a disc of a disc system make a ball together with the
closed slab between them.  A piece that is clopen in a set has the same components.

## Main results

* `SkeinStructure.Guts.DiscSystem.nonempty_homeomorph_join`.
* `SkeinStructure.Guts.connectedComponentIn_eq_piece`.
-/

open Set Metric Topology Filter TopManifold BallCut

noncomputable section

namespace SkeinStructure.Guts

/-- A preconnected piece clopen in a set is the component of each of its points. -/
theorem connectedComponentIn_eq_piece {Y : Type*} [TopologicalSpace Y] {s K : Set Y} (hKs : K ⊆ s)
    (hKc : IsPreconnected K) (hK : IsClosed K) (hKo : ∀ y ∈ K, K ∈ 𝓝[s] y) {x : Y} (hx : x ∈ K) :
    connectedComponentIn s x = K := by
  refine Subset.antisymm ?_ (hKc.subset_connectedComponentIn hx hKs)
  set C := connectedComponentIn s x
  intro y hy
  refine (isPreconnected_connectedComponentIn.induction₂
    (fun a b => a ∈ K ↔ b ∈ K) (fun a ha => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm) (mem_connectedComponentIn (hKs hx)) hy).1 hx
  by_cases h : a ∈ K
  · filter_upwards [nhdsWithin_mono a (connectedComponentIn_subset s x) (hKo a h)] with b hb
    exact iff_of_true h hb
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds h)] with b hb
    exact iff_of_false h hb

/-- The components of a part of a set inside a clopen piece are those of the piece. -/
theorem connectedComponentIn_inter_piece {Y : Type*} [TopologicalSpace Y] {A s K : Set Y}
    (hKs : K ⊆ s) (hK : IsClosed K) (hKo : ∀ y ∈ K, K ∈ 𝓝[s] y) {x : Y} (hx : x ∈ A ∩ K) :
    connectedComponentIn (A ∩ s) x = connectedComponentIn (A ∩ K) x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ (inter_subset_inter_right A hKs))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hx.1, hKs hx.2⟩) ?_
  intro y hy
  refine ⟨(connectedComponentIn_subset _ _ hy).1, ?_⟩
  refine (isPreconnected_connectedComponentIn.induction₂
    (fun a b => a ∈ K ↔ b ∈ K) (fun a ha => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm)
    (mem_connectedComponentIn (show x ∈ A ∩ s from ⟨hx.1, hKs hx.2⟩)) hy).1 hx.2
  by_cases h : a ∈ K
  · filter_upwards [nhdsWithin_mono a ((connectedComponentIn_subset (A ∩ s) x).trans
      inter_subset_right) (hKo a h)] with b hb
    exact iff_of_true h hb
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds h)] with b hb
    exact iff_of_false h hb

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The closed slab of a disc is a ball. -/
theorem nonempty_homeomorph_slab (i : Fin m) :
    Nonempty (↥(D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1)) ≃ₜ closedBall (0 : ℂ × ℝ) 1) := by
  have hmem : ∀ p : closedBall (0 : ℂ × ℝ) 1,
      (p : ℂ × ℝ).1 ∈ closedBall (0 : ℂ) 1 ∧ (p : ℂ × ℝ).2 ∈ Icc (-1 : ℝ) 1 := fun p => by
    have h := mem_closedBall_zero_iff.1 p.2
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at h
    exact ⟨mem_closedBall_zero_iff.2 h.1, h.2⟩
  let q : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ) 1 × ℝ :=
    fun p => (⟨_, (hmem p).1⟩, (p : ℂ × ℝ).2)
  have hq : Continuous q := by fun_prop
  have hqi : Function.Injective q := fun p r h => by
    simp only [q, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have hf : IsEmbedding (D.slab i ∘ q) :=
    (D.isOpenEmbedding_slab i).isEmbedding.comp (hq.isClosedEmbedding hqi).isEmbedding
  have hr : range (D.slab i ∘ q) = D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
    rw [range_comp]
    congr 1
    refine Subset.antisymm (range_subset_iff.2 fun p => ⟨mem_univ _, (hmem p).2⟩) ?_
    rintro ⟨z, t⟩ ⟨-, ht⟩
    refine ⟨⟨((z : ℂ), t), ?_⟩, Prod.ext (Subtype.ext rfl) rfl⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    exact ⟨mem_closedBall_zero_iff.1 z.2, ht⟩
  exact ⟨((hf.toHomeomorph).trans (Homeomorph.setCongr hr)).symm⟩

variable [T2Space X]

/-- Two disjoint balls that meet a closed slab exactly in its two sides make a ball with it. -/
theorem nonempty_homeomorph_join (hM : IsTopologicalManifold 3 X) (i : Fin m) {A B : Set X}
    (hA : Nonempty (A ≃ₜ closedBall (0 : ℂ × ℝ) 1)) (hB : Nonempty (B ≃ₜ closedBall (0 : ℂ × ℝ) 1))
    (hAB : Disjoint A B)
    (hAs : A ∩ D.slab i '' (univ ×ˢ Icc (-1) 1) = range (D.side i true))
    (hBs : B ∩ D.slab i '' (univ ×ˢ Icc (-1) 1) = range (D.side i false)) :
    Nonempty (↥(A ∪ D.slab i '' (univ ×ˢ Icc (-1) 1) ∪ B) ≃ₜ closedBall (0 : ℂ × ℝ) 1) := by
  set S := D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1) with hS
  have pA := isBallPair_of_homeomorph hM hA
  have pB := isBallPair_of_homeomorph hM hB
  have pS := isBallPair_of_homeomorph hM (nonempty_homeomorph_slab (D := D) i)
  -- a side is not interior to the slab, nor to a set meeting the slab beyond it in the side only
  have hout : ∀ (c : Bool) (z : closedBall (0 : ℂ) 1) (Z : Set X), IsClosed Z →
      D.side i c z ∉ Z → D.side i c z ∉ interior (Z ∪ S) := by
    intro c z Z hZ hz hint
    have h1 : D.slab i ⁻¹' ((Z ∪ S) ∩ Zᶜ) ∈ 𝓝 (z, height c) :=
      (D.isOpenEmbedding_slab i).continuous.continuousAt.preimage_mem_nhds
        (inter_mem (mem_interior_iff_mem_nhds.1 hint) (hZ.isOpen_compl.mem_nhds hz))
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h1
    have hne : (𝓝[(Icc (-1 : ℝ) 1)ᶜ] (height c)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_compl, interior_Icc]
      cases c <;> simp [height]
    obtain ⟨t, htV, ht⟩ := hne.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hV)
      self_mem_nhdsWithin)
    obtain ⟨h, h'⟩ := hUV (show (z, t) ∈ U ×ˢ V from ⟨mem_of_mem_nhds hU, htV⟩)
    obtain ⟨⟨w, s⟩, ⟨-, hs⟩, e⟩ := h.resolve_left h'
    cases (D.isOpenEmbedding_slab i).injective e
    exact ht hs
  -- a side is not interior to a ball that meets the slab in the side only
  have hnot : ∀ (c : Bool) (Z : Set X), Z ∩ S = range (D.side i c) → ∀ z,
      D.side i c z ∉ interior Z := by
    intro c Z hZ z hint
    have h1 : D.slab i ⁻¹' Z ∈ 𝓝 (z, height c) :=
      (D.isOpenEmbedding_slab i).continuous.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 hint)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h1
    have hne : (𝓝[Ioo (-1 : ℝ) 1] (height c)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
      cases c <;> simp [height]
    obtain ⟨t, htV, ht⟩ := hne.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hV)
      self_mem_nhdsWithin)
    have hin : D.slab i (z, t) ∈ Z ∩ S :=
      ⟨hUV (show (z, t) ∈ U ×ˢ V from ⟨mem_of_mem_nhds hU, htV⟩),
        mem_image_of_mem _ ⟨mem_univ _, Ioo_subset_Icc_self ht⟩⟩
    rw [hZ] at hin
    obtain ⟨w, hw⟩ := hin
    obtain rfl : height c = t := congrArg Prod.snd ((D.isOpenEmbedding_slab i).injective hw)
    cases c <;> simp [height] at ht
  have hsideS : ∀ c z, D.side i c z ∈ S := fun c z =>
    ⟨(z, height c), ⟨mem_univ _, by cases c <;> simp [height]⟩, rfl⟩
  have hSS : ∀ c z, D.side i c z ∉ interior S := fun c z => by
    simpa using hout c z ∅ isClosed_empty (notMem_empty _)
  classical
  let e : Bool → ℂ → X := fun c z =>
    D.side i c (if h : z ∈ closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩)
  have he : ∀ c, ContinuousOn (e c) (closedBall 0 1) := fun c => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_side (D := D) i c).congr fun z => ?_
    simp only [Set.domRestrict_apply, e, dif_pos z.2]
  have hei : ∀ c, InjOn (e c) (closedBall 0 1) := fun c z hz w hw h => by
    simp only [e, dif_pos hz, dif_pos hw] at h
    exact congrArg Subtype.val (congrArg Prod.fst ((D.isOpenEmbedding_slab i).injective h) :)
  have her : ∀ c, e c '' closedBall 0 1 = range (D.side i c) := fun c => by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ⟨⟨z, hz⟩, ?_⟩) ?_
    · simp only [e, dif_pos hz]
    · rintro _ ⟨z, rfl⟩
      exact ⟨z, z.2, by simp only [e, dif_pos z.2]⟩
  have h1 := nonempty_homeomorph_union pA pS (he true) (hei true) (by rw [hAs, her])
    (hAs ▸ fun x => by rintro ⟨z, rfl⟩; exact Or.inr (hnot true A hAs z))
    (hAs ▸ fun x => by rintro ⟨z, rfl⟩; exact Or.inr (hSS true z))
  have h2 : (A ∪ S) ∩ B = range (D.side i false) := by
    rw [union_inter_distrib_right, hAB.inter_eq, empty_union, inter_comm, hBs]
  refine nonempty_homeomorph_union (isBallPair_of_homeomorph hM h1) pB (he false) (hei false)
    (by rw [h2, her]) (h2 ▸ fun x => by
      rintro ⟨z, rfl⟩
      refine Or.inr (hout false z A pA.isClosed fun hz => ?_)
      have hzS : D.side i false z ∈ A ∩ S := ⟨hz, hsideS false z⟩
      rw [hAs] at hzS
      obtain ⟨w, hw⟩ := hzS
      have h := congrArg Prod.snd ((D.isOpenEmbedding_slab i).injective hw)
      norm_num [height] at h)
    (h2 ▸ fun x => by rintro ⟨z, rfl⟩; exact Or.inr (hnot false B hBs z))

end DiscSystem

end SkeinStructure.Guts

end
