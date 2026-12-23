/-
Between a lower level and the level zero a height flow is a product off the slabs of its saddles.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SaddleSlab

/-!
# The product outside the slabs

Let slabs be set about the saddles of a height flow between the levels `β` and `0`.  What lies
between the levels outside the open slabs is the product of the lower level and an interval: over
each point of the lower level it is the segment of the orbit up to the face that the orbit meets,
or up to the level zero.  Off the landings of the faces the segments miss the slabs.

## Main definitions

* `Sutured.slabFree`: the points between the levels outside the open slabs.
* `Sutured.faceHeight`: where the segment over a point of the lower level ends.

## Main results

* `Sutured.IsSaddleTube.mem_slabFree_iff`.
* `Sutured.IsSaddleTube.continuousOn_faceHeight`.
* `Sutured.IsSaddleTube.exists_homeomorph_slabFree`: **the product**.
* `Sutured.IsSaddleTube.notMem_range_of_notMem`: columns off the landings miss the slabs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Sutured

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M]
  {m : ℕ} {g : M → ℝ} {Θ : ℝ → M → M} {β c : ℝ}
  {k : Fin m → Fin 3} {Φ : Fin m → OpenPartialHomeomorph M E3} {r η : ℝ}

/-- The points between the levels `β` and `0` outside the open slabs `e i`. -/
def slabFree (g : M → ℝ) (β : ℝ) (e : Fin m → SlabPoint → M) : Set M :=
  {x | g x ∈ Icc β 0 ∧ ∀ i, x ∉ e i '' {w | |(w.2 : ℝ)| < 1}}

/-- The faces of the slabs, as pairs of a slab and a point of it. -/
def slabFaces (m : ℕ) : Set (Fin m × SlabPoint) := {a | |(a.2.2 : ℝ)| = 1}

/-- The landings on the level `β` of the faces of the slabs. -/
def faceLanding (g : M → ℝ) (Θ : ℝ → M → M) (β : ℝ) (e : Fin m → SlabPoint → M) : Set M :=
  (fun a : Fin m × SlabPoint => levelPoint g Θ β (e a.1 a.2)) '' slabFaces m

open Classical in
/-- The height of the face over a point of the level `β`, zero if there is none. -/
def faceHeight (g : M → ℝ) (Θ : ℝ → M → M) (β : ℝ) (e : Fin m → SlabPoint → M) (y : M) : ℝ :=
  if hy : y ∈ faceLanding g Θ β e then g (e hy.choose.1 hy.choose.2) else 0

omit [TopologicalSpace M] in
/-- Off the landings of the faces the height is zero. -/
theorem faceHeight_of_notMem {e : Fin m → SlabPoint → M} {y : M}
    (hy : y ∉ faceLanding g Θ β e) : faceHeight g Θ β e y = 0 :=
  dif_neg hy

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {p : Fin m → M}

namespace IsSaddleTube

variable (h : IsSaddleTube v g Θ β c p k Φ r η)

include h

omit [T2Space M] in
/-- The points of the lower level are not zeros. -/
theorem field_ne_zero_of_eq_lower {y : M} (hy : g y = β) : v y ≠ 0 := fun hv => by
  have h1 := h.height_eq_of_field ⟨hy.ge, hy.trans_le (h.lower_lt.trans h.neg).le⟩ hv
  linarith [h.lower_lt]

variable [CompactSpace M]

/-- An orbit descends to the lower level or comes from a saddle. -/
theorem exists_time_lower {q : M} (hq : g q ∈ Icc β 0) :
    (∃ t, g (Θ t q) = β) ∨ ∃ i, Tendsto (fun t => Θ t q) atBot (𝓝 (p i)) := by
  by_cases hv : v q = 0
  · obtain ⟨i, rfl⟩ := h.zeros q hq hv
    exact .inr ⟨i, by simp [h.flow.flow_of_eq_zero hv]⟩
  refine (h.flow.exists_time_or_tendsto_atBot hv hq.1
    ((finite_range p).subset fun x hx => h.zeros x ⟨hx.2.1, hx.2.2.trans hq.2⟩ hx.1)).imp_right ?_
  rintro ⟨x, hx, hgx, hlim⟩
  obtain ⟨i, rfl⟩ := h.zeros x ⟨hgx.1, hgx.2.trans hq.2⟩ hx
  exact ⟨i, hlim⟩

/-- An orbit rises to the level zero or runs into a saddle. -/
theorem exists_time_upper {q : M} (hq : g q ∈ Icc β 0) (hv : v q ≠ 0) :
    (∃ t, g (Θ t q) = 0) ∨ ∃ i, Tendsto (fun t => Θ t q) atTop (𝓝 (p i)) := by
  have hmem : ∀ x, -g x ∈ Icc (0 : ℝ) (-g q) → g x ∈ Icc β 0 := fun x hx =>
    ⟨by linarith [hq.1, hx.2], by linarith [hx.1]⟩
  rcases h.flow.neg.exists_time_or_tendsto_atBot (neg_ne_zero.2 hv) (c := 0)
    (neg_nonneg.2 hq.2) ((finite_range p).subset fun x hx =>
      h.zeros x (hmem x hx.2) (neg_eq_zero.1 hx.1)) with ⟨t, ht⟩ | ⟨x, hx, hgx, hlim⟩
  · exact .inl ⟨-t, neg_eq_zero.1 ht⟩
  · obtain ⟨i, rfl⟩ := h.zeros x (hmem x hgx) (neg_eq_zero.1 hx)
    refine .inr ⟨i, ?_⟩
    simpa [comp_def] using hlim.comp tendsto_neg_atTop_atBot

omit [CompactSpace M] in
/-- An orbit from a saddle stays above the lower level. -/
theorem not_exists_time_of_tendsto {q : M} {i : Fin m}
    (hq : Tendsto (fun t => Θ t q) atBot (𝓝 (p i))) : ¬∃ t, g (Θ t q) = β := fun ⟨t, ht⟩ =>
  absurd (ht ▸ h.le_of_tendsto_atBot hq t) (not_le.2 h.lower_lt)

/-- A slab point is between the levels. -/
theorem slab_mem (i : Fin m) (w : SlabPoint) : g (saddleSlab g Θ k Φ r η i w) ∈ Icc β 0 :=
  Ioc_subset_Icc_self (h.saddleSlab_height i w).1

/-- A face is not on an ascending disc. -/
theorem not_tendsto_face {i j : Fin m} {w : SlabPoint} (hw : |(w.2 : ℝ)| = 1) :
    ¬Tendsto (fun t => Θ t (saddleSlab g Θ k Φ r η i w)) atBot (𝓝 (p j)) := fun hlim => by
  obtain ⟨w', hw', he⟩ := h.exists_slab_eq_of_tendsto j (h.slab_mem i w).2 hlim
  obtain ⟨-, rfl⟩ := h.saddleSlab_injective he
  simp [hw'] at hw

/-- A face descends to the lower level. -/
theorem exists_time_face {i : Fin m} {w : SlabPoint} (hw : |(w.2 : ℝ)| = 1) :
    ∃ t, g (Θ t (saddleSlab g Θ k Φ r η i w)) = β :=
  (h.exists_time_lower (h.slab_mem i w)).resolve_right fun ⟨_, hlim⟩ => h.not_tendsto_face hw hlim

/-- A face is not a zero. -/
theorem field_face {i : Fin m} {w : SlabPoint} (hw : |(w.2 : ℝ)| = 1) :
    v (saddleSlab g Θ k Φ r η i w) ≠ 0 :=
  fun hv => by
  obtain ⟨t, ht⟩ := h.exists_time_face (i := i) hw
  rw [h.flow.flow_of_eq_zero hv] at ht
  exact (h.saddleSlab_height i w).1.1.ne' ht

/-- An orbit meets the faces once. -/
theorem face_inj {i j : Fin m} {w w' : SlabPoint} (hw : |(w.2 : ℝ)| = 1) (hw' : |(w'.2 : ℝ)| = 1)
    (he : levelPoint g Θ β (saddleSlab g Θ k Φ r η i w) =
        levelPoint g Θ β (saddleSlab g Θ k Φ r η j w')) : i = j ∧ w = w' := by
  have key : ∀ {i j : Fin m} {w w' : SlabPoint}, |(w'.2 : ℝ)| = 1 →
      ∀ t, 0 ≤ t → Θ t (saddleSlab g Θ k Φ r η i w) = saddleSlab g Θ k Φ r η j w' →
        i = j ∧ w = w' := by
    intro i j w w' hw' t ht he
    rcases ht.eq_or_lt with rfl | hlt
    · exact h.saddleSlab_injective (by rwa [h.flow.map_zero] at he)
    obtain ⟨w'', hw'', -, h1⟩ := h.exists_slab_eq_flow i w ht
      (by rw [he]; exact (h.slab_mem j w').2)
    obtain ⟨-, rfl⟩ := h.saddleSlab_injective (hw''.trans he)
    exact absurd hw' (h1 hlt).ne
  set a := levelTime g Θ β (saddleSlab g Θ k Φ r η i w)
  set b := levelTime g Θ β (saddleSlab g Θ k Φ r η j w')
  have h1 : Θ (-b + a) (saddleSlab g Θ k Φ r η i w) = saddleSlab g Θ k Φ r η j w' := by
    rw [h.flow.map_add, show Θ a (saddleSlab g Θ k Φ r η i w) =
        Θ b (saddleSlab g Θ k Φ r η j w') from he, h.flow.flow_neg_flow]
  rcases le_total 0 (-b + a) with ht | ht
  · exact key hw' _ ht h1
  · obtain ⟨e1, e2⟩ := key hw (-(-b + a)) (neg_nonneg.2 ht) (by rw [← h1, h.flow.flow_neg_flow])
    exact ⟨e1.symm, e2.symm⟩

/-- The face height over the landing of a face is the height of the face. -/
theorem faceHeight_face {i : Fin m} {w : SlabPoint} (hw : |(w.2 : ℝ)| = 1) :
    faceHeight g Θ β (saddleSlab g Θ k Φ r η) (levelPoint g Θ β (saddleSlab g Θ k Φ r η i w)) =
        g (saddleSlab g Θ k Φ r η i w) := by
  have hy : levelPoint g Θ β (saddleSlab g Θ k Φ r η i w) ∈
      faceLanding g Θ β (saddleSlab g Θ k Φ r η) := ⟨(i, w), hw, rfl⟩
  rw [faceHeight, dif_pos hy]
  obtain ⟨e1, e2⟩ := h.face_inj hy.choose_spec.1 hw hy.choose_spec.2
  rw [e1, e2]

/-- The face height lies between the levels. -/
theorem faceHeight_mem (y : M) : faceHeight g Θ β (saddleSlab g Θ k Φ r η) y ∈ Ioc β 0 := by
  rw [faceHeight]
  split_ifs with hy
  · exact (h.saddleSlab_height _ _).1
  · exact ⟨h.lower_lt.trans h.neg, le_rfl⟩

/-- A slab point off the ascending disc comes from a face below it on its orbit. -/
theorem exists_face_of_slab {i : Fin m} {w : SlabPoint} (hw : (w.2 : ℝ) ≠ 0) :
    ∃ w' : SlabPoint, |(w'.2 : ℝ)| = 1 ∧ (∃ t, g (Θ t (saddleSlab g Θ k Φ r η i w)) = β) ∧
      levelPoint g Θ β (saddleSlab g Θ k Φ r η i w) =
          levelPoint g Θ β (saddleSlab g Θ k Φ r η i w') ∧
      (|(w.2 : ℝ)| < 1 → g (saddleSlab g Θ k Φ r η i w') < g (saddleSlab g Θ k Φ r η i w)) := by
  obtain ⟨t, ht, w', hw', he⟩ := h.exists_flow_face_eq i hw
  have hx : saddleSlab g Θ k Φ r η i w = Θ t (saddleSlab g Θ k Φ r η i w') := by
    rw [he, h.flow.flow_flow_neg]
  obtain ⟨s, hs⟩ := h.exists_time_face (i := i) hw'
  refine ⟨w', hw', ⟨s - t, by rw [hx, ← h.flow.map_add, sub_add_cancel]; exact hs⟩,
    by rw [hx, h.flow.levelPoint_flow (h.field_face hw') ⟨s, hs⟩], fun h1 => ?_⟩
  rcases ht.eq_or_lt with rfl | hlt
  · rw [h.flow.map_zero] at hx
    obtain ⟨-, rfl⟩ := h.saddleSlab_injective hx
    exact absurd hw' h1.ne
  · conv_rhs => rw [hx]
    simpa [h.flow.map_zero] using h.flow.strictMono_height (h.field_face hw') hlt

/-- **The segments.** -/
theorem mem_slabFree_iff {x : M} (hx : g x ∈ Icc β 0) :
    x ∈ slabFree g β (saddleSlab g Θ k Φ r η) ↔
      (∃ t, g (Θ t x) = β) ∧
        g x ≤ faceHeight g Θ β (saddleSlab g Θ k Φ r η) (levelPoint g Θ β x) := by
  constructor
  · intro hfree
    have hex : ∃ t, g (Θ t x) = β := (h.exists_time_lower hx).resolve_right fun ⟨i, hlim⟩ => by
      obtain ⟨w, hw, he⟩ := h.exists_slab_eq_of_tendsto i hx.2 hlim
      exact hfree.2 i ⟨w, by simp [hw], he⟩
    refine ⟨hex, not_lt.1 fun hlt => ?_⟩
    by_cases hy : levelPoint g Θ β x ∈ faceLanding g Θ β (saddleSlab g Θ k Φ r η)
    swap
    · rw [faceHeight_of_notMem hy] at hlt; exact absurd hlt (not_lt.2 hx.2)
    obtain ⟨⟨i, w⟩, hw, he⟩ := hy
    rw [← he, h.faceHeight_face hw] at hlt
    set a := levelTime g Θ β x
    set b := levelTime g Θ β (saddleSlab g Θ k Φ r η i w)
    have h1 : Θ (-a + b) (saddleSlab g Θ k Φ r η i w) = x := by
      rw [h.flow.map_add, show Θ b (saddleSlab g Θ k Φ r η i w) = Θ a x from he,
          h.flow.flow_neg_flow]
    have ht : 0 < -a + b := (h.flow.strictMono_height (h.field_face hw)).lt_iff_lt.1
      (show g (Θ 0 (saddleSlab g Θ k Φ r η i w)) < g (Θ (-a + b) (saddleSlab g Θ k Φ r η i w)) by
          rwa [h1, h.flow.map_zero])
    obtain ⟨w', hw', -, hlt'⟩ := h.exists_slab_eq_flow i w ht.le (h1.symm ▸ hx.2)
    exact hfree.2 i ⟨w', hlt' ht, hw'.trans h1⟩
  · rintro ⟨hex, hle⟩
    refine ⟨hx, ?_⟩
    rintro i ⟨w, hw, rfl⟩
    by_cases hw0 : (w.2 : ℝ) = 0
    · exact h.not_exists_time_of_tendsto (h.tendsto_atBot_slab i hw0) hex
    obtain ⟨w', hw', -, he, hlt⟩ := h.exists_face_of_slab (i := i) hw0
    rw [he, h.faceHeight_face hw'] at hle
    exact (hlt hw).not_ge hle

/-- The segment over a point of the lower level reaches every height up to its end. -/
theorem exists_time_segment {y : M} (hy : g y = β) {b : ℝ}
    (hb : b ∈ Icc β (faceHeight g Θ β (saddleSlab g Θ k Φ r η) y)) : ∃ t, g (Θ t y) = b := by
  have hyI : g y ∈ Icc β 0 := ⟨hy.ge, hy.trans_le (h.lower_lt.trans h.neg).le⟩
  have hyv := h.field_ne_zero_of_eq_lower hy
  have hcont : Continuous fun t => g (Θ t y) :=
    h.flow.contMDiff_height.continuous.comp (h.flow.continuous_orbit y)
  suffices ∃ T, faceHeight g Θ β (saddleSlab g Θ k Φ r η) y ≤ g (Θ T y) by
    obtain ⟨T, hT⟩ := this
    rcases le_or_gt 0 T with h0 | h0
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc h0 hcont.continuousOn
        ⟨by rw [h.flow.map_zero, hy]; exact hb.1, hb.2.trans hT⟩
      exact ⟨t, ht⟩
    · refine ⟨0, ?_⟩
      have := h.flow.strictMono_height hyv h0
      simp only [h.flow.map_zero] at this ⊢
      linarith [hb.1, hb.2]
  rcases h.exists_time_upper hyI hyv with ⟨T, hT⟩ | ⟨i, hlim⟩
  · exact ⟨T, (h.faceHeight_mem y).2.trans_eq hT.symm⟩
  obtain ⟨T, w, -, hw0, he⟩ := h.exists_axis_eq_of_tendsto i hyv hlim
  obtain ⟨s, -, w', hw', he'⟩ := h.exists_flow_face_eq i hw0
  rw [he, ← h.flow.map_add] at he'
  have hl : levelPoint g Θ β (saddleSlab g Θ k Φ r η i w') = y := by
    rw [he', h.flow.levelPoint_flow hyv ⟨0, by rw [h.flow.map_zero, hy]⟩,
      h.flow.levelPoint_self hyv hy]
  exact ⟨-s + T, by rw [← he', ← hl, h.faceHeight_face hw']⟩

/-- The slabs together are continuous. -/
theorem continuous_slabs : Continuous fun a : Fin m × SlabPoint => saddleSlab g Θ k Φ r η a.1 a.2 :=
  continuous_prod_of_discrete_left.2 fun i => h.continuous_saddleSlab i

/-- The landing of a face is continuous. -/
theorem continuousOn_landing :
    ContinuousOn (fun a : Fin m × SlabPoint => levelPoint g Θ β (saddleSlab g Θ k Φ r η a.1 a.2))
        (slabFaces m) :=
  fun _ ha => (h.flow.continuousAt_flow_levelTime (h.field_face ha)
    (h.exists_time_face ha)).comp_continuousWithinAt
      (f := fun a : Fin m × SlabPoint => saddleSlab g Θ k Φ r η a.1 a.2)
          h.continuous_slabs.continuousWithinAt

omit h in
/-- The faces form a compact set. -/
theorem isCompact_slabFaces : IsCompact (slabFaces m) :=
  (isClosed_eq (f := fun a : Fin m × SlabPoint => |(a.2.2 : ℝ)|) (by fun_prop)
    continuous_const).isCompact

/-- The landings of the faces form a compact set. -/
theorem isCompact_faceLanding : IsCompact (faceLanding g Θ β (saddleSlab g Θ k Φ r η)) :=
  (isCompact_slabFaces).image_of_continuousOn h.continuousOn_landing

/-- The face height is continuous on the landings. -/
theorem continuousOn_faceHeight_landing :
    ContinuousOn (faceHeight g Θ β (saddleSlab g Θ k Φ r η))
      (faceLanding g Θ β (saddleSlab g Θ k Φ r η)) := by
  have : CompactSpace (slabFaces m) := isCompact_iff_compactSpace.1 isCompact_slabFaces
  set φ : slabFaces m → M := fun a => levelPoint g Θ β (saddleSlab g Θ k Φ r η a.1.1 a.1.2)
  have hφ : Continuous φ := continuousOn_iff_continuous_domRestrict.1 h.continuousOn_landing
  have hφi : Injective φ := fun a b e => Subtype.ext (Prod.ext (h.face_inj a.2 b.2 e).1
    (h.face_inj a.2 b.2 e).2)
  have hemb := (hφ.isClosedEmbedding hφi).isEmbedding
  have hr : faceLanding g Θ β (saddleSlab g Θ k Φ r η) = range φ := by
    rw [faceLanding, image_eq_range]
  rw [hr, continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun a : slabFaces m => g (saddleSlab g Θ k Φ r η a.1.1 a.1.2)) :=
    h.flow.contMDiff_height.continuous.comp
      (h.continuous_slabs.comp continuous_subtype_val)
  refine (h1.comp hemb.toHomeomorph.symm.continuous).congr fun y => ?_
  obtain ⟨a, ha⟩ := hemb.toHomeomorph.surjective y
  subst ha
  simp only [comp_apply, Homeomorph.symm_apply_apply]
  exact (h.faceHeight_face a.2).symm

/-- **The face height is continuous on the lower level.** -/
theorem continuousOn_faceHeight :
    ContinuousOn (faceHeight g Θ β (saddleSlab g Θ k Φ r η)) {y | g y = β} := by
  set Wo := ⋃ i, saddleSlab g Θ k Φ r η i '' {w | ‖(w.1 : E2)‖ < 1 ∧ |(w.2 : ℝ)| < 1} with hWo
  set N := {y : M | v y ≠ 0 ∧ ∃ b, (∃ t, g (Θ t y) = b) ∧ levelPoint g Θ b y ∈ Wo}
  have hN : IsOpen N := isOpen_iff_mem_nhds.2 fun y ⟨hv, b, hb, hmem⟩ => by
    filter_upwards [h.flow.eventually_field_ne_zero hv,
        h.flow.eventually_levelTime_mem hv hb one_pos,
      (h.flow.continuousAt_flow_levelTime hv hb).eventually
        ((isOpen_iUnion fun i => h.isOpen_image_saddleSlab i).mem_nhds hmem)] with x h1 h2 h3
    exact ⟨h1, b, h2.1, h3⟩
  have hcover : {y | g y = β} ⊆
      faceLanding g Θ β (saddleSlab g Θ k Φ r η) ∪ ({y | g y = β} \ N) := fun y hy => by
    by_cases hyN : y ∈ N
    swap
    · exact .inr ⟨hy, hyN⟩
    obtain ⟨hv, b, hb, hmem⟩ := hyN
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hmem
    have hreach : ∃ t, g (Θ t (levelPoint g Θ b y)) = β :=
      ⟨-levelTime g Θ b y, by rw [levelPoint, h.flow.flow_neg_flow]; exact hy⟩
    have hw0 : (w.2 : ℝ) ≠ 0 := fun e =>
      h.not_exists_time_of_tendsto (h.tendsto_atBot_slab i e) (he ▸ hreach)
    obtain ⟨w', hw', -, hl, -⟩ := h.exists_face_of_slab (i := i) hw0
    refine .inl ⟨(i, w'), hw', ?_⟩
    show levelPoint g Θ β (saddleSlab g Θ k Φ r η i w') = y
    rw [← hl, he, h.flow.levelPoint_levelPoint hv ⟨0, by rw [h.flow.map_zero]; exact hy⟩,
      h.flow.levelPoint_self hv hy]
  have hclosed : IsClosed ({y | g y = β} \ N) :=
    (isClosed_eq h.flow.contMDiff_height.continuous continuous_const).sdiff hN
  refine ((h.continuousOn_faceHeight_landing).union_of_isClosed ?_
    h.isCompact_faceLanding.isClosed hclosed).mono hcover
  refine continuousOn_const (c := (0 : ℝ)).congr fun y hy => ?_
  by_cases hyl : y ∈ faceLanding g Θ β (saddleSlab g Θ k Φ r η)
  swap
  · exact faceHeight_of_notMem hyl
  obtain ⟨⟨i, w⟩, hw, rfl⟩ := hyl
  show faceHeight g Θ β (saddleSlab g Θ k Φ r η) (levelPoint g Θ β (saddleSlab g Θ k Φ r η i w)) = 0
  rw [h.faceHeight_face hw]
  by_contra hne
  have hlt : g (saddleSlab g Θ k Φ r η i w) < 0 := lt_of_le_of_ne (h.slab_mem i w).2 hne
  obtain ⟨t, htlt, ht⟩ : ∃ t, g (Θ t (saddleSlab g Θ k Φ r η i w)) < 0 ∧ 0 < t := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (Θ t (saddleSlab g Θ k Φ r η i w)) < 0 := nhdsWithin_le_nhds
      ((h.flow.contMDiff_height.continuous.comp (h.flow.continuous_orbit _)).continuousAt.eventually
        (eventually_lt_nhds (by simpa [h.flow.map_zero] using hlt)))
    exact (hev.and self_mem_nhdsWithin).exists
  obtain ⟨w', hw', -, h1⟩ := h.exists_slab_eq_flow i w ht.le htlt.le
  have hv := h.field_face (i := i) hw
  have hex := h.exists_time_face (i := i) hw
  have hz : ‖(w'.1 : E2)‖ ≠ 1 := fun e => by
    rw [← (h.saddleSlab_height i w').2, hw'] at e; exact htlt.ne e
  have hlt' : ‖(w'.1 : E2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 w'.1.2) hz
  have hty : Θ t (saddleSlab g Θ k Φ r η i w) =
      Θ (t - levelTime g Θ β (saddleSlab g Θ k Φ r η i w))
        (levelPoint g Θ β (saddleSlab g Θ k Φ r η i w)) := by
    rw [levelPoint, ← h.flow.map_add, sub_add_cancel]
  refine hy.2 ⟨h.flow.field_flow_ne_zero hv _, g (Θ t (saddleSlab g Θ k Φ r η i w)), ⟨_,
      by rw [← hty]⟩, ?_⟩
  show levelPoint g Θ _ (levelPoint g Θ β (saddleSlab g Θ k Φ r η i w)) ∈ Wo
  rw [h.flow.levelPoint_levelPoint hv ⟨t, rfl⟩]
  refine mem_iUnion.2 ⟨i, w', ⟨hlt', h1 ht⟩, ?_⟩
  rw [hw', (h.flow.levelPoint_flow hv ⟨t, rfl⟩ t).symm.trans
    (h.flow.levelPoint_self (h.flow.field_flow_ne_zero hv t) rfl)]

/-- **Between the levels the part outside the open slabs is a product**, over each point of the
lower level the segment of its orbit. -/
theorem exists_homeomorph_slabFree :
    ∃ H : {y : M // g y = β} × Icc (0 : ℝ) 1 ≃ₜ slabFree g β (saddleSlab g Θ k Φ r η), ∀ a,
      (H a : M) = levelPoint g Θ
        (β + (a.2 : ℝ) * (faceHeight g Θ β (saddleSlab g Θ k Φ r η) a.1 - β)) a.1 := by
  set b : {y : M // g y = β} × Icc (0 : ℝ) 1 → ℝ := fun a =>
    β + (a.2 : ℝ) * (faceHeight g Θ β (saddleSlab g Θ k Φ r η) a.1 - β)
  have hb : ∀ a, b a ∈ Icc β (faceHeight g Θ β (saddleSlab g Θ k Φ r η) a.1) := fun a => by
    have h1 := (h.faceHeight_mem a.1).1
    have h2 := a.2.2.1
    have h3 := a.2.2.2
    constructor <;> simp only [b] <;> nlinarith
  have hex : ∀ a, ∃ t, g (Θ t a.1) = b a := fun a => h.exists_time_segment a.1.2 (hb a)
  set P : {y : M // g y = β} × Icc (0 : ℝ) 1 → M := fun a => levelPoint g Θ (b a) a.1
  have hv : ∀ y : {y : M // g y = β}, v y.1 ≠ 0 := fun y => h.field_ne_zero_of_eq_lower y.2
  have hgP : ∀ a, g (P a) = b a := fun a => IsHeightFlow.height_levelPoint (hex a)
  have hland : ∀ a, levelPoint g Θ β (P a) = a.1 := fun a => by
    have h0 : ∃ t, g (Θ t (a.1 : M)) = β := ⟨0, by rw [h.flow.map_zero, a.1.2]⟩
    rw [h.flow.levelPoint_levelPoint (hv a.1) h0, h.flow.levelPoint_self (hv a.1) a.1.2]
  have hI : ∀ a, g (P a) ∈ Icc β 0 := fun a =>
    hgP a ▸ ⟨(hb a).1, (hb a).2.trans (h.faceHeight_mem a.1).2⟩
  have hPmem : ∀ a, P a ∈ slabFree g β (saddleSlab g Θ k Φ r η) := fun a =>
    (h.mem_slabFree_iff (hI a)).2
    ⟨⟨-levelTime g Θ (b a) a.1, by
      simp only [P, levelPoint]; rw [h.flow.flow_neg_flow]; exact a.1.2⟩,
      by rw [hland, hgP]; exact (hb a).2⟩
  have hP : Continuous P := continuous_iff_continuousAt.2 fun a => by
    have hbc : Continuous b := continuous_const.add ((continuous_subtype_val.comp
      continuous_snd).mul (((continuousOn_iff_continuous_domRestrict.1
        h.continuousOn_faceHeight).comp continuous_fst).sub continuous_const))
    exact (h.flow.continuous_flow.continuousAt.comp
      ((h.flow.continuousAt_levelTime₂ (hv a.1) (hex a)).prodMk continuousAt_snd)).comp
      (f := fun a : {y : M // g y = β} × Icc (0 : ℝ) 1 => (b a, (a.1 : M)))
      (hbc.continuousAt.prodMk (continuous_subtype_val.comp continuous_fst).continuousAt)
  let f : {y : M // g y = β} × Icc (0 : ℝ) 1 → slabFree g β (saddleSlab g Θ k Φ r η) :=
    fun a => ⟨P a, hPmem a⟩
  have hinj : Injective f := fun a a' e => by
    have e' : P a = P a' := congrArg Subtype.val e
    have h1 : a.1 = a'.1 := Subtype.ext (by rw [← hland a, e', hland])
    have h2 := congrArg g e'
    rw [hgP, hgP] at h2
    simp only [b, h1, add_right_inj] at h2
    exact Prod.ext h1 (Subtype.ext (mul_right_cancel₀
      (sub_pos.2 (h.faceHeight_mem a'.1).1).ne' h2))
  have hsurj : Surjective f := fun ⟨x, hx⟩ => by
    obtain ⟨hex', hle⟩ := (h.mem_slabFree_iff hx.1).1 hx
    set y : {y : M // g y = β} := ⟨levelPoint g Θ β x, IsHeightFlow.height_levelPoint hex'⟩
    have hτ := (h.faceHeight_mem y).1
    set s : ℝ := (g x - β) / (faceHeight g Θ β (saddleSlab g Θ k Φ r η) y - β)
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hx.1.1]) (by linarith),
      (div_le_one (by linarith)).2 
        (by linarith [show g x ≤ faceHeight g Θ β (saddleSlab g Θ k Φ r η) y from hle])⟩
    refine ⟨(y, ⟨s, hs⟩), Subtype.ext ?_⟩
    show levelPoint g Θ (β + s * (faceHeight g Θ β (saddleSlab g Θ k Φ r η) y - β))
      (levelPoint g Θ β x) = x
    rw [div_mul_cancel₀ _ (sub_pos.2 hτ).ne', add_sub_cancel]
    have hxv : v x ≠ 0 := fun h0 => by
      obtain ⟨t, ht⟩ := hex'
      rw [h.flow.flow_of_eq_zero h0] at ht
      exact h.field_ne_zero_of_eq_lower ht h0
    rw [h.flow.levelPoint_levelPoint hxv ⟨0, by rw [h.flow.map_zero]⟩,
        h.flow.levelPoint_self hxv rfl]
  have : CompactSpace {y : M // g y = β} := isCompact_iff_compactSpace.1
    (isClosed_eq h.flow.contMDiff_height.continuous continuous_const).isCompact
  exact ⟨((hP.subtype_mk hPmem).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)), fun a => rfl⟩

/-- **Off the landings of the faces the columns miss the slabs** and reach the level zero. -/
theorem notMem_range_of_notMem {y : M} (hy : g y = β)
    (hyl : y ∉ faceLanding g Θ β (saddleSlab g Θ k Φ r η)) {b : ℝ}
    (hb : b ∈ Icc β 0) :
    (∃ t, g (Θ t y) = b) ∧ ∀ i, levelPoint g Θ b y ∉ range (saddleSlab g Θ k Φ r η i) := by
  have hv := h.field_ne_zero_of_eq_lower hy
  have hex := h.exists_time_segment hy (b := b) (by rwa [faceHeight_of_notMem hyl])
  refine ⟨hex, fun i ⟨w, he⟩ => ?_⟩
  have h0 : ∃ t, g (Θ t y) = β := ⟨0, by rw [h.flow.map_zero, hy]⟩
  by_cases hw0 : (w.2 : ℝ) = 0
  · refine h.not_exists_time_of_tendsto (h.tendsto_atBot_slab i hw0) ⟨-levelTime g Θ b y, ?_⟩
    rw [he, levelPoint, h.flow.flow_neg_flow, hy]
  obtain ⟨w', hw', -, hl, -⟩ := h.exists_face_of_slab (i := i) hw0
  refine hyl ⟨(i, w'), hw', ?_⟩
  show levelPoint g Θ β (saddleSlab g Θ k Φ r η i w') = y
  rw [← hl, he, h.flow.levelPoint_levelPoint hv h0, h.flow.levelPoint_self hv hy]

end IsSaddleTube

end Sutured
