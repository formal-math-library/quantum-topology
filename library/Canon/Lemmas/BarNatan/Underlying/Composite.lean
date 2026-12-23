/-
The cobordism underlying a stack of two surfaces is the composite.
-/
import Canon.Lemmas.BarNatan.Underlying.Euler
import Canon.Lemmas.BarNatan.Underlying.Stack

/-!
# The cobordism underlying a stack is the composite

The Euler characteristic of a component of a stack is the sum of those of its parts in the two
surfaces, minus the number of arcs in the middle.  So the cobordism that underlies a stack is the
composite of the cobordisms that underlie the two surfaces.

## Main results

* `BarNatan.Underlying.eulerCharacteristic_component_stack`
* `BarNatan.Underlying.IsUnderlying.stack`
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism EmbeddedCob3 Cobordism

/-- If a set is a product near a level, so are its components. -/
theorem mem_piece_iff_of_level {F V : Set (ℂ × ℝ)} (hV : V ∈ pieces F) {c ε : ℝ}
    (h : ∀ z t, |t - c| < ε → ((z, t) ∈ F ↔ (z, c) ∈ F)) {z : ℂ} {t : ℝ} (ht : |t - c| < ε) :
    (z, t) ∈ V ↔ (z, c) ∈ V := by
  obtain ⟨x, -, rfl⟩ := hV
  have key : (z, c) ∈ F → connectedComponentIn F (z, t) = connectedComponentIn F (z, c) := by
    intro hc
    refine connectedComponentIn_eq ?_
    refine (isPreconnected_singleton.prod (isPreconnected_uIcc (a := t) (b := c))
      ).subset_connectedComponentIn (s := {z} ×ˢ uIcc t c) ⟨rfl, left_mem_uIcc⟩ ?_
      ⟨rfl, right_mem_uIcc⟩
    rintro ⟨w, s⟩ ⟨rfl, hs⟩
    refine (h _ s ?_).2 hc
    have h1 := abs_sub_right_of_mem_uIcc hs
    rw [abs_sub_comm s c]
    exact h1.trans_lt (by rwa [abs_sub_comm])
  constructor
  · intro h'
    have hc := (h z t ht).1 (connectedComponentIn_subset _ _ h')
    rw [connectedComponentIn_eq h', key hc]
    exact mem_connectedComponentIn hc
  · intro h'
    have hc := connectedComponentIn_subset _ _ h'
    rw [connectedComponentIn_eq h', ← key hc]
    exact mem_connectedComponentIn ((h z t ht).2 hc)

variable {k : ℕ} {b : Fin k → ℂ} {S S' S'' : Set ℂ} {C D : Set (ℂ × ℝ)}
  {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
  {hS' : IsSmoothing (range b) S'} {hS'' : IsSmoothing (range b) S''}

/-- A stack of two surfaces that are vertical near the discs is a product near its middle level. -/
theorem exists_mem_stack_iff (hC : IsCobordism (range b) S' S C) (hCv : IsVertical C)
    (hD : IsCobordism (range b) S'' S' D) (hDv : IsVertical D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z t, |t - 1 / 2| < ε → ((z, t) ∈ stack C D ↔ (z, 1 / 2) ∈ stack C D) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hCv
  obtain ⟨ε₂, hε₂, h₂⟩ := hDv
  have hC0 := hC.2.2.2.2.2.1
  have hD1 := hD.2.2.2.2.2.2.1
  have key : ∀ z t, |t - 1 / 2| < min ε₁ ε₂ / 2 → ((z, t) ∈ stack C D ↔ z ∈ S') := fun z t ht => by
    have ht' := abs_lt.1 ht
    have := min_le_left ε₁ ε₂
    have := min_le_right ε₁ ε₂
    rcases lt_trichotomy t (1 / 2) with h | h | h
    · rw [mem_stack_of_lt hC.2.2.2.1 h, (h₂ z (2 * t)).2 (by linarith) (by linarith), hD1]
    · rw [h, mem_stack]
      norm_num
      rw [hC0, hD1, or_self]
    · rw [mem_stack_of_gt hD.2.2.2.1 h, (h₁ z (2 * t - 1)).1 (by linarith) (by linarith), hC0]
  have h0 : 0 < min ε₁ ε₂ / 2 := half_pos (lt_min hε₁ hε₂)
  exact ⟨_, h0, fun z t ht => (key z t ht).trans (key z _ (by simpa using h0)).symm⟩

variable {X : Cobordism (smoothing hb hS) (smoothing hb hS')}
  {Y : Cobordism (smoothing hb hS') (smoothing hb hS'')} (hC : IsCobordism (range b) S' S C)
  (hCv : IsVertical C) (hD : IsCobordism (range b) S'' S' D) (hDv : IsVertical D)
  (hX : IsUnderlying hb hS hS' C X) (hY : IsUnderlying hb hS' hS'' D Y)
include hC hCv hD hDv hX hY

/-- **The Euler characteristic of a component of a stack** is the sum of the weights of the parts it
is glued from, plus half the number of its boundary points. -/
theorem eulerCharacteristic_component_stack
    (z : Mid (smoothing hb hS) (smoothing hb hS') (smoothing hb hS'')) :
    eulerCharacteristic ↥(component (EmbeddedCob3.stack C D) (cell hb hS hS' hS'' C D z)) =
      X.glueWeight Y (X.glueCls Y z) + (pointCount (X.glueCls Y z) / 2 : ℕ) := by
  have hcells := isCellUnion_stack hC hD hX hY
  set K := X.glueCls Y z with hK
  set Tp := Finset.univ.filter fun p => lowPort (smoothing hb hS'') p ∈ K with hTp
  set Tq := Finset.univ.filter fun q => upPort (smoothing hb hS) q ∈ K with hTq
  set Tm : Finset (Fin k ⊕ (smoothing hb hS').Loop) := Finset.univ.filter fun m =>
    lowPort (smoothing hb hS'') (m.map id Sum.inr : Port (smoothing hb hS) _) ∈ K with hTm
  have mTp : ∀ {p}, p ∈ Tp ↔ lowPort (smoothing hb hS'') p ∈ K := by simp [hTp]
  have mTq : ∀ {q}, q ∈ Tq ↔ upPort (smoothing hb hS) q ∈ K := by simp [hTq]
  have mTm : ∀ {m}, m ∈ Tm ↔ lowPort (smoothing hb hS'')
    (m.map id Sum.inr : Port (smoothing hb hS) _) ∈ K := by simp [hTm]
  set A := ⋃ p ∈ Tp, component C (edge hb hS hS' p) with hA
  set B := ⋃ q ∈ Tq, component D (edge hb hS' hS'' q) with hB
  set M := ⋃ m ∈ Tm, part hb hS' m with hM
  have hpA : ∀ {p}, p ∈ Tp → component C (edge hb hS hS' p) ⊆ A := fun hp =>
    subset_iUnion₂ (s := fun p (_ : p ∈ Tp) => component C (edge hb hS hS' p)) _ hp
  have hqB : ∀ {q}, q ∈ Tq → component D (edge hb hS' hS'' q) ⊆ B := fun hq =>
    subset_iUnion₂ (s := fun q (_ : q ∈ Tq) => component D (edge hb hS' hS'' q)) _ hq
  set V := component (EmbeddedCob3.stack C D) (cell hb hS hS' hS'' C D z) with hVdef
  have hV : V = rescale 1 '' A ∪ rescale 0 '' B := by
    rw [hVdef, hcells.component_cell]
    refine Subset.antisymm (iUnion₂_subset fun w hw => union_subset (iUnion₂_subset fun p hp => ?_)
      (iUnion₂_subset fun q hq => ?_)) (union_subset ?_ ?_)
    · exact subset_union_of_subset_left (image_mono (hpA (mTp.2
        (eq_lowPort_of_mem_asLow hp ▸ (X.mem_glueCls Y).2 hw)))) _
    · exact subset_union_of_subset_right (image_mono (hqB (mTq.2
        (eq_upPort_of_mem_asUp hq ▸ (X.mem_glueCls Y).2 hw)))) _
    · rw [hA, image_iUnion₂]
      exact iUnion₂_subset fun p hp => subset_iUnion₂_of_subset _ ((X.mem_glueCls Y).1 (mTp.1 hp))
        (image_subset_cell_lowPort p)
    · rw [hB, image_iUnion₂]
      exact iUnion₂_subset fun q hq => subset_iUnion₂_of_subset _ ((X.mem_glueCls Y).1 (mTq.1 hq))
        (image_subset_cell_upPort q)
  have hAC : A ⊆ C := iUnion₂_subset fun p _ =>
    subset_of_mem_pieces (component_edge_mem_pieces hb hS hC p)
  have hBD : B ⊆ D := iUnion₂_subset fun q _ =>
    subset_of_mem_pieces (component_edge_mem_pieces hb hS' hD q)
  -- the parts meet in the middle
  have hlow : ∀ {z}, (z, (0 : ℝ)) ∈ A → z ∈ M := fun {z} h => by
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
    obtain ⟨m, hm, h'⟩ := exists_rel_of_mem_lower hC hX h
    exact mem_iUnion₂.2 ⟨m, mTm.2 (X.lowPort_mem_glueCls Y _ (mTp.1 hp) h'), hm⟩
  have hup : ∀ {z}, (z, (1 : ℝ)) ∈ B → z ∈ M := fun {z} h => by
    obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 h
    obtain ⟨m, hm, h'⟩ := exists_rel_of_mem_upper hD hY h
    exact mem_iUnion₂.2 ⟨m, mTm.2 (lowPort_map_eq_upPort_map (hS := hS) (hS'' := hS'') m ▸
      X.upPort_mem_glueCls Y _ (mTq.1 hq) h'), hm⟩
  have hMA : ∀ {z}, z ∈ M → (z, (0 : ℝ)) ∈ A := fun {z} h => by
    obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨_, mTp.2 (mTm.1 hm), part_prod_subset_lower hb hS hC m ⟨h, rfl⟩⟩
  have hMB : ∀ {z}, z ∈ M → (z, (1 : ℝ)) ∈ B := fun {z} h => by
    obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨_, mTq.2 (lowPort_map_eq_upPort_map (hS := hS) (hS'' := hS'') m ▸
      mTm.1 hm), part_prod_subset_upper hb hS' hD m ⟨h, rfl⟩⟩
  have hV1 : V ∩ Prod.snd ⁻¹' Ici (1 / 2) = rescale 1 '' A := by
    rw [hV]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨h | ⟨⟨w, s⟩, h, rfl⟩, ht⟩
      · exact h
      · have ht' : 1 / 2 ≤ (s + 0) / 2 := ht
        obtain rfl : s = 1 := le_antisymm (hD.2.2.2.1 (hBD h)).2.2 (by linarith)
        exact ⟨(w, 0), hMA (hup h), Prod.ext rfl (by simp [rescale])⟩
    · rintro _ ⟨a, h, rfl⟩
      have h1 := (hC.2.2.2.1 (hAC h)).2.1
      exact ⟨Or.inl (mem_image_of_mem _ h), show 1 / 2 ≤ (a.2 + 1) / 2 by linarith⟩
  have hV0 : V ∩ Prod.snd ⁻¹' Iic (1 / 2) = rescale 0 '' B := by
    rw [hV]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨w, s⟩, h, rfl⟩ | h, ht⟩
      · have ht' : (s + 1) / 2 ≤ 1 / 2 := ht
        obtain rfl : s = 0 := le_antisymm (by linarith) (hC.2.2.2.1 (hAC h)).2.1
        exact ⟨(w, 1), hMB (hlow h), Prod.ext rfl (by simp [rescale])⟩
      · exact h
    · rintro _ ⟨a, h, rfl⟩
      have h1 := (hD.2.2.2.1 (hBD h)).2.2
      exact ⟨Or.inr (mem_image_of_mem _ h), show (a.2 + 0) / 2 ≤ 1 / 2 by linarith⟩
  have hVm : V ∩ Prod.snd ⁻¹' {1 / 2} = (fun w => (w, (1 / 2 : ℝ))) '' M := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨w, s⟩ ⟨h, hs⟩
      obtain ⟨⟨w', s'⟩, h', h2⟩ := hV1.subset ⟨h, (mem_singleton_iff.1 hs).ge⟩
      obtain rfl : w' = w := congrArg Prod.fst h2
      have h3 : (s' + 1) / 2 = 1 / 2 := (congrArg Prod.snd h2).trans hs
      obtain rfl : s' = 0 := by linarith
      exact ⟨w', hlow h', Prod.ext rfl (mem_singleton_iff.1 hs).symm⟩
    · rintro _ ⟨w, h, rfl⟩
      exact ⟨hV.symm.subset (Or.inl ⟨(w, 0), hMA h, Prod.ext rfl (by simp [rescale])⟩), rfl⟩
  obtain ⟨⟨N₁, hN₁⟩, hχA⟩ := hX.eulerCharacteristic_iUnion hC Tp fun p hp q h =>
    mTp.2 (X.lowPort_mem_glueCls Y _ (mTp.1 hp) h)
  obtain ⟨⟨N₂, hN₂⟩, hχB⟩ := hY.eulerCharacteristic_iUnion hD Tq fun p hp q h =>
    mTq.2 (X.upPort_mem_glueCls Y _ (mTq.1 hp) h)
  obtain ⟨⟨N₃, hN₃⟩, hχM⟩ := eulerCharacteristic_iUnion_part (hb := hb) (hS := hS') Tm fun i hi =>
    mTm.2 (X.inl_pair'_mem_glueCls Y _ i (mTm.1 hi))
  have eA := (rescale 1).isEmbedding.homeomorphImage A
  have eB := (rescale 0).isEmbedding.homeomorphImage B
  obtain ⟨eM⟩ := nonempty_homeomorph_image (f := fun w : ℂ => (w, (1 / 2 : ℝ))) (g := Prod.fst)
    (F := univ) (F' := range fun w : ℂ => (w, (1 / 2 : ℝ))) (by fun_prop) (by fun_prop)
    (fun w _ => mem_range_self w) ⟨fun w _ => rfl, by rintro _ ⟨w, rfl⟩; rfl⟩ (subset_univ M)
  obtain ⟨ε, hε, hlev⟩ := exists_mem_stack_iff hC hCv hD hDv
  have hcut := eulerCharacteristic_cut (V := V) (c := 1 / 2) (ε := ε)
    (fun w t ht => mem_piece_iff_of_level (component_mem_pieces (hcells.isConnected z)
      (hcells.cell_subset z)) hlev ht) hε
    (by rw [hV1]; exact ⟨N₁, hN₁.of_homeomorph eA⟩) (by rw [hV0]; exact ⟨N₂, hN₂.of_homeomorph eB⟩)
    (by rw [hVm]; exact ⟨N₃, hN₃.of_homeomorph eM⟩)
  rw [hcut, hV1, hV0, hVm, ← eulerCharacteristic_eq_of_homeomorph eA,
    ← eulerCharacteristic_eq_of_homeomorph eB, ← eulerCharacteristic_eq_of_homeomorph eM, hχA, hχB,
    hχM]
  have h1 : pointCount Tp = pointCount K := by simp [pointCount, mTp, lowPort_inl]
  have h2 : pointCount Tq = pointCount K := by simp [pointCount, mTq, upPort_inl]
  have h3 : pointCount Tm = pointCount K := by simp [pointCount, mTm, lowPort_inl]
  rw [h1, h2, h3, glueWeight]
  ring

/-- The component of a stack at a port is glued from the cells at this port. -/
theorem component_stack_edge (x : Port (smoothing hb hS) (smoothing hb hS'')) :
    component (EmbeddedCob3.stack C D) (edge hb hS hS'' x) =
      component (EmbeddedCob3.stack C D) (cell hb hS hS' hS'' C D (keepPort _ x)) := by
  have hcells := isCellUnion_stack hC hD hX hY
  have hCD := isCobordism_stack hC hCv hD hDv
  obtain ⟨p, hp, hp'⟩ : ∃ p ∈ edge hb hS hS'' x,
      p ∈ cell hb hS hS' hS'' C D (keepPort (smoothing hb hS') x) := by
    rcases x with i | K | K
    · exact ⟨(b i, 1), ⟨rfl, by simp⟩, image_subset_cell_lowPort (Sum.inl i) ⟨(b i, 1),
        subset_component (edge_subset hb hS hC (Sum.inl i)) ⟨rfl, by simp⟩,
        Prod.ext rfl (by norm_num [rescale])⟩⟩
    · obtain ⟨w, hw⟩ := nonempty_of_mem_pieces K.2.1
      exact ⟨(w, 1), ⟨hw, rfl⟩, image_subset_cell_lowPort (Sum.inr (Sum.inl K)) ⟨(w, 1),
        subset_component (edge_subset hb hS hC (Sum.inr (Sum.inl K))) ⟨hw, rfl⟩,
        Prod.ext rfl (by norm_num [rescale])⟩⟩
    · obtain ⟨w, hw⟩ := nonempty_of_mem_pieces K.2.1
      exact ⟨(w, 0), ⟨hw, rfl⟩, image_subset_cell_upPort (Sum.inr (Sum.inr K)) ⟨(w, 0),
        subset_component (edge_subset hb hS' hD (Sum.inr (Sum.inr K))) ⟨hw, rfl⟩,
        Prod.ext rfl (by norm_num [rescale])⟩⟩
  exact eq_component (hcells.isConnected _) (hcells.cell_subset _)
    (component_edge_mem_pieces hb hS hCD x) hp' (subset_component (edge_subset hb hS hCD x) hp)

/-- **The closed components of a stack** are the closed components of the two surfaces and the glued
components without ports. -/
theorem closedPieces_stack : closedPieces (EmbeddedCob3.stack C D) =
    image (rescale 1) '' closedPieces C ∪ image (rescale 0) '' closedPieces D ∪
      (fun z => component (EmbeddedCob3.stack C D) (cell hb hS hS' hS'' C D z)) ''
        {z | ∀ x, keepPort _ x ∉ X.glueCls Y z} := by
  have hcells := isCellUnion_stack hC hD hX hY
  have hCD := isCobordism_stack hC hCv hD hDv
  have hedge := component_stack_edge hC hCv hD hDv hX hY
  have := locallyConnectedSpace_of_isCobordism hC
  have := locallyConnectedSpace_of_isCobordism hD
  have h1 : ∀ P ∈ closedPieces C, rescale 1 '' P ⊆ ball 0 1 ×ˢ Ioo (1 / 2) 1 := by
    rintro P hP _ ⟨p, hp, rfl⟩
    have h := (hP.2 hp).2
    exact ⟨(hP.2 hp).1, show 1 / 2 < (p.2 + 1) / 2 by linarith [h.1],
      show (p.2 + 1) / 2 < 1 by linarith [h.2]⟩
  have h0 : ∀ P ∈ closedPieces D, rescale 0 '' P ⊆ ball 0 1 ×ˢ Ioo 0 (1 / 2) := by
    rintro P hP _ ⟨p, hp, rfl⟩
    have h := (hP.2 hp).2
    exact ⟨(hP.2 hp).1, show 0 < (p.2 + 0) / 2 by linarith [h.1],
      show (p.2 + 0) / 2 < 1 / 2 by linarith [h.2]⟩
  have hrest : pieces (rescale 1 '' ⋃₀ closedPieces C ∪ rescale 0 '' ⋃₀ closedPieces D) =
      image (rescale 1) '' closedPieces C ∪ image (rescale 0) '' closedPieces D := by
    rw [pieces_union ((rescale 1).isClosedMap _ (isClosed_sUnion_of_subset_pieces hC.2.2.1
      fun _ h => h.1).1) ((rescale 0).isClosedMap _ (isClosed_sUnion_of_subset_pieces hD.2.2.1
        fun _ h => h.1).1), pieces_image, pieces_image, pieces_sUnion fun _ h => h.1,
      pieces_sUnion fun _ h => h.1]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨P, hP, hp⟩, rfl⟩ ⟨q, ⟨Q, hQ, hq⟩, h⟩
    have h2 := (h1 P hP (mem_image_of_mem _ hp)).2.1
    have h3 := (h0 Q hQ (mem_image_of_mem _ hq)).2.2
    rw [h] at h3
    exact lt_asymm h2 h3
  have hkept : ∀ z, component (EmbeddedCob3.stack C D) (cell hb hS hS' hS'' C D z) ∈
      closedPieces (EmbeddedCob3.stack C D) ↔ ∀ x, keepPort _ x ∉ X.glueCls Y z := fun z => by
    constructor
    · intro h x hx
      refine component_edge_notMem_closedPieces hb hS hCD x ?_
      rw [hedge, ← hcells.component_eq_component ((X.mem_glueCls Y).1 hx)]
      exact h
    · intro h
      refine (exists_eq_component_edge_or hb hS hCD (component_mem_pieces (hcells.isConnected z)
        (hcells.cell_subset z))).resolve_left fun ⟨x, hx⟩ => h x ((X.mem_glueCls Y).2 ?_)
      rw [hedge, hcells.component_eq_iff] at hx
      exact hx
  ext P
  constructor
  · intro hP
    rcases hcells.pieces_eq.subset hP.1 with ⟨z, rfl⟩ | h
    · exact Or.inr ⟨z, (hkept z).1 hP, rfl⟩
    · exact Or.inl (hrest.subset h)
  · rintro (h | ⟨z, hz, rfl⟩)
    · refine ⟨hcells.pieces_eq.symm.subset (Or.inr (hrest.symm.subset h)), ?_⟩
      rcases h with ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩
      · exact (h1 Q hQ).trans (prod_mono_right (Ioo_subset_Ioo_left (by norm_num)))
      · exact (h0 Q hQ).trans (prod_mono_right (Ioo_subset_Ioo_right (by norm_num)))
    · exact (hkept z).2 hz

/-- **The cobordism underlying a stack** is the composite. -/
theorem IsUnderlying.stack :
    IsUnderlying hb hS hS'' (EmbeddedCob3.stack C D) (X.comp Y) := by
  have hcells := isCellUnion_stack hC hD hX hY
  have hedge := component_stack_edge hC hCv hD hDv hX hY
  have hχ := eulerCharacteristic_component_stack hC hCv hD hDv hX hY
  refine ⟨fun x y => ?_, fun x => ?_, fun g => ?_⟩
  · rw [hedge, hedge, hcells.component_eq_iff]
    rfl
  · have h := two_mul_glueGenus X Y (keepPort _ x)
    rw [hedge, hχ, cls_comp]
    change _ = 2 - 2 * (X.glueGenus Y (X.glueCls Y (keepPort _ x)) : ℤ) - _
    rw [h]
    ring
  have := locallyConnectedSpace_of_isCobordism hC
  have := locallyConnectedSpace_of_isCobordism hD
  set G := (Finset.univ.image (X.glueCls Y)).filter fun K => ∀ x, keepPort _ x ∉ K with hG
  let Φ : Finset (Mid (smoothing hb hS) (smoothing hb hS') (smoothing hb hS'')) → Set (ℂ × ℝ) :=
    fun K => ⋃ w ∈ K, cell hb hS hS' hS'' C D w
  have hΦ : ∀ z, Φ (X.glueCls Y z) = component (EmbeddedCob3.stack C D)
      (cell hb hS hS' hS'' C D z) := fun z => by
    rw [hcells.component_cell]
    exact iUnion_congr fun w => iUnion_congr_Prop (X.mem_glueCls Y) fun _ => rfl
  have hgenus : ∀ z, (∀ x, keepPort _ x ∉ X.glueCls Y z) →
      eulerCharacteristic ↥(component (EmbeddedCob3.stack C D) (cell hb hS hS' hS'' C D z)) =
        2 - 2 * (X.glueGenus Y (X.glueCls Y z) : ℤ) := fun z hz => by
    have h := two_mul_glueGenus X Y z
    have h0 : circleCount (smoothing hb hS) (smoothing hb hS'') ∅ = 0 := by simp [circleCount]
    rw [Finset.filter_false_of_mem fun x _ => hz x, h0] at h
    rw [hχ, h]
    push_cast
    ring
  have hres : ∀ (c : ℝ) (P : Set (ℂ × ℝ)),
      eulerCharacteristic ↥(rescale c '' P) = eulerCharacteristic P := fun c P =>
    (eulerCharacteristic_eq_of_homeomorph ((rescale c).isEmbedding.homeomorphImage P)).symm
  have hset : {P ∈ closedPieces (EmbeddedCob3.stack C D) |
        eulerCharacteristic P = 2 - 2 * (g : ℤ)} =
      image (rescale 1) '' {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (g : ℤ)} ∪
        image (rescale 0) '' {P ∈ closedPieces D | eulerCharacteristic P = 2 - 2 * (g : ℤ)} ∪
        Φ '' ↑(G.filter fun K => g = X.glueGenus Y K) := by
    rw [closedPieces_stack hC hCv hD hDv hX hY]
    ext P
    constructor
    · rintro ⟨(⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩) | ⟨z, hz, rfl⟩, h⟩
      · exact Or.inl (Or.inl ⟨Q, ⟨hQ, (hres 1 Q).symm.trans h⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨Q, ⟨hQ, (hres 0 Q).symm.trans h⟩, rfl⟩)
      · have h' := hgenus z hz
        refine Or.inr ⟨X.glueCls Y z, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), hz⟩, ?_⟩), hΦ z⟩
        rw [h] at h'
        omega
    · rintro ((⟨Q, ⟨hQ, h⟩, rfl⟩ | ⟨Q, ⟨hQ, h⟩, rfl⟩) | ⟨K, hK, rfl⟩)
      · exact ⟨Or.inl (Or.inl (mem_image_of_mem _ hQ)), (hres 1 Q).trans h⟩
      · exact ⟨Or.inl (Or.inr (mem_image_of_mem _ hQ)), (hres 0 Q).trans h⟩
      · obtain ⟨hK, h⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hK)
        obtain ⟨hK, hz⟩ := Finset.mem_filter.1 hK
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
        rw [hΦ]
        exact ⟨Or.inr (mem_image_of_mem _ hz), by rw [hgenus z hz, h]⟩
  have hf1 := (finite_pieces hC.2.2.1).subset fun P (h : P ∈ {P ∈ closedPieces C |
    eulerCharacteristic P = 2 - 2 * (g : ℤ)}) => h.1.1
  have hf0 := (finite_pieces hD.2.2.1).subset fun P (h : P ∈ {P ∈ closedPieces D |
    eulerCharacteristic P = 2 - 2 * (g : ℤ)}) => h.1.1
  rw [hset, ncard_union_eq ?_ ((hf1.image _).union (hf0.image _)) (toFinite _),
    ncard_union_eq ?_ (hf1.image _) (hf0.image _),
    ncard_image_of_injective _ (rescale 1).injective.image_injective,
    ncard_image_of_injective _ (rescale 0).injective.image_injective, InjOn.ncard_image ?_,
    ncard_coe_finset, ← hX.count_closed, ← hY.count_closed]
  · change Multiset.count g (X.closed + Y.closed + G.val.map (X.glueGenus Y)) = _
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_map]
    rfl
  · intro K hK K' hK' h
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1
      (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hK)).1).1
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1
      (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hK')).1).1
    rw [hΦ, hΦ, hcells.component_eq_iff] at h
    exact (X.glueCls_eq_iff Y).2 h
  · refine disjoint_left.2 ?_
    rintro _ ⟨P, ⟨hP, -⟩, rfl⟩ ⟨Q, ⟨hQ, -⟩, h⟩
    obtain ⟨p, hp⟩ := nonempty_of_mem_pieces hP.1
    obtain ⟨q, hq, h'⟩ := h.symm.subset (mem_image_of_mem _ hp)
    have h2 : (q.2 + 0) / 2 = (p.2 + 1) / 2 := congrArg Prod.snd h'
    linarith [(hP.2 hp).2.1, (hQ.2 hq).2.2]
  · refine disjoint_left.2 ?_
    rintro _ hP ⟨K, hK, rfl⟩
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1
      (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hK)).1).1
    rw [hΦ] at hP
    obtain ⟨y, hy⟩ := (hcells.isConnected z).nonempty
    have hy' := subset_component (hcells.cell_subset z) hy
    refine disjoint_left.1 (hcells.disjoint_rest z) hy ?_
    rcases hP with ⟨P, ⟨hP, -⟩, h⟩ | ⟨P, ⟨hP, -⟩, h⟩
    · exact Or.inl (image_mono (subset_sUnion_of_mem hP) (h.symm.subset hy'))
    · exact Or.inr (image_mono (subset_sUnion_of_mem hP) (h.symm.subset hy'))

end BarNatan.Underlying

end
