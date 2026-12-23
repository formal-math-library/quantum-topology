import Canon.Lemmas.BordismPresentation.StringNet.Chain.ErasedVertex
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Insert
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Rename
import Canon.Lemmas.BordismPresentation.StringNet.Moves.Refine

/-!
# Drawn decompositions and finer ones

When an edge or a vertex is erased in a combinatorial map, every decomposition with the finer map
extends to one with the coarser map, and every decomposition with the coarser map is extended from
one with the finer map. The closed 2-cells of the coarser decomposition are unions of those of the
finer one.

## Main results

* `BordismPresentation.StringNets.cell_image_of_edgeErasure`,
  `BordismPresentation.StringNets.cell_image_of_vertexErasure`: the closed 2-cells.
* `BordismPresentation.StringNets.exists_coarser_of_edgeErasure`,
  `BordismPresentation.StringNets.exists_coarser_of_vertexErasure`: the coarser decompositions.
* `BordismPresentation.StringNets.exists_finer_of_edgeErasure`,
  `BordismPresentation.StringNets.exists_finer_of_vertexErasure`: the finer decompositions.
-/

namespace BordismPresentation.StringNets

open Set Function BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}

/-- Every 2-cell has a side that is not erased. -/
theorem exists_face_eq_of_edgeErasure (h : M.IsEdgeErasure M' ι d) (f : F) :
    ∃ x, M.face (ι x) = f := by
  obtain ⟨y, rfl⟩ := M.face_surjective f
  by_cases hy : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  rcases h.mem_of_notMem_range hy with rfl | rfl
  · obtain ⟨x, hx⟩ := _root_.StringNet.exists_next_eq h
    exact ⟨x, by rw [hx]; exact face_nextDart M y⟩
  · obtain ⟨x, hx⟩ := _root_.StringNet.exists_next_eq h.symm
    exact ⟨x, by rw [hx]; exact face_nextDart M _⟩

section Cells

variable [T2Space S]

/-- A closed 2-cell is the closure of the open one. -/
theorem cell_image_eq_closure (Δ : CellDecomposition σ M base) (f : F) :
    Δ.cell f '' unitSquare = closure (Δ.cell f '' openUnitSquare) := by
  have hcl : closure openUnitSquare = unitSquare := by
    rw [openUnitSquare, unitSquare, Complex.closure_reProdIm, closure_Ioo zero_ne_one]
  refine subset_antisymm ?_ (closure_minimal (image_mono openUnitSquare_subset)
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_cell Δ f)).isClosed)
  rw [← hcl]
  exact (hcl ▸ continuousOn_cell Δ f).image_closure

omit [T2Space S] in
/-- The rim of a 2-cell lies in the skeleton. -/
theorem cell_mem_skeleton (Δ : CellDecomposition σ M base) {f : F} {z : ℂ} (hz : z ∈ unitSquare)
    (hzo : z ∉ openUnitSquare) : Δ.cell f z ∈ Δ.skeleton := by
  obtain ⟨x, hx, rfl⟩ := exists_rim_eq ⟨hz, hzo⟩
  obtain ⟨j, u, hu, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) hx
  rw [Δ.cell_rim f j u (Ico_subset_Icc_self hu)]
  exact .inr (mem_iUnion.2 ⟨_, u, Ico_subset_Icc_self hu, rfl⟩)

/-- The closed 2-cells of a coarser decomposition are unions of those of a finer one. -/
theorem cell_image_eq_biUnion (hsk : Δ'.skeleton ⊆ Δ.skeleton) (hE : Extends Δ' Δ ι) {ρ : F → F'}
    (hρ : ∀ x, ρ (M.face (ι x)) = M'.face x) (hι : ∀ f, ∃ x, M.face (ι x) = f) (f' : F') :
    Δ'.cell f' '' unitSquare = ⋃ f ∈ ρ ⁻¹' {f'}, Δ.cell f '' unitSquare := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hsub : ∀ f, Δ.cell f '' unitSquare ⊆ Δ'.cell (ρ f) '' unitSquare := fun f => by
    obtain ⟨x, rfl⟩ := hι f
    obtain ⟨φ, h0, hm, hc, hI, hφ⟩ := hE x
    rw [hρ, cell_image_eq_closure, cell_image_eq_closure]
    exact closure_mono (cell_image_subset hsk h0 hm hc hI hφ)
  refine subset_antisymm ?_ (iUnion₂_subset fun f hf => hf ▸ hsub f)
  rw [cell_image_eq_closure]
  refine closure_minimal ?_ ((Set.toFinite _).isClosed_biUnion fun f _ =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_cell Δ f)).isClosed)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨f, w, hw, e⟩ := exists_cell_eq Δ (Δ'.cell f' z)
  refine mem_biUnion (?_ : ρ f = f') ⟨w, hw, e⟩
  obtain ⟨y, hy, ey⟩ := hsub f ⟨w, hw, rfl⟩
  by_contra hne
  by_cases hyo : y ∈ openUnitSquare
  · exact Δ'.cell_disjoint _ _ hne y hyo z hz (ey.trans e)
  · exact Δ'.cell_notMem f' z hz ((ey.trans e) ▸ cell_mem_skeleton Δ' hy hyo)

/-- The closed 2-cells after an edge is erased. -/
theorem cell_image_of_edgeErasure (h : M.IsEdgeErasure M' ι d) (hE : Extends Δ' Δ ι) (f' : F') :
    Δ'.cell f' '' unitSquare = ⋃ f ∈ h.faceMap ⁻¹' {f'}, Δ.cell f '' unitSquare :=
  cell_image_eq_biUnion (skeleton_subset_of_edgeErasure h hE) hE h.faceMap_face
    (exists_face_eq_of_edgeErasure h) f'

/-- The closed 2-cells after a vertex is erased. -/
theorem cell_image_of_vertexErasure (h : M.IsVertexErasure M' ι d) (hE : Extends Δ' Δ ι)
    (f' : F') : Δ'.cell f' '' unitSquare = Δ.cell (h.faceEquiv f') '' unitSquare := by
  rw [cell_image_eq_biUnion (ρ := h.faceEquiv.symm) (skeleton_subset_of_vertexErasure h hE) hE
    (fun x => by rw [Equiv.symm_apply_eq, h.faceEquiv_face]) h.exists_face_eq f']
  have : h.faceEquiv.symm ⁻¹' {f'} = {h.faceEquiv f'} := by
    ext f
    simp [Equiv.symm_apply_eq]
  rw [this, biUnion_singleton]

end Cells

/-- A decomposition extends to one without an edge. -/
theorem exists_coarser_of_edgeErasure [T2Space S] (Δ : CellDecomposition σ M base)
    (h : M.IsEdgeErasure M' ι d) (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ Δ' : CellDecomposition σ M' base', Extends Δ' Δ ι := by
  obtain ⟨Δ', hΔ⟩ := exists_decomposition_of_isEdgeErasure Δ h base'
  exact ⟨Δ', fun x => ⟨id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _, hΔ x⟩⟩

/-- A decomposition extends to one without a vertex of valency two. -/
theorem exists_coarser_of_vertexErasure (Δ : CellDecomposition σ M base)
    (h : M.IsVertexErasure M' ι d) (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ Δ' : CellDecomposition σ M' base', Extends Δ' Δ ι := by
  obtain ⟨Δ', hΔ⟩ := exists_decomposition_of_isVertexErasure Δ h base'
  refine ⟨Δ', fun x => ?_⟩
  by_cases hx : M.vert (M.flip (ι x)) = M.vert d
  · refine ⟨fun t => t / 2, zero_div 2, fun a _ b _ hab => by linarith,
      (continuous_id.div_const 2).continuousOn, fun t ht => ⟨by linarith [ht.1],
        by linarith [ht.2]⟩, fun t ht => ?_⟩
    rw [hΔ x _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, joinedPath, if_pos hx,
      if_pos (by linarith [ht.2]), mul_div_cancel₀ _ two_ne_zero]
  · refine ⟨id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _, fun t ht => ?_⟩
    rw [id, hΔ x t ht, joinedPath, if_neg hx]

/-- An edge that was erased in the map can be put back in a decomposition. -/
theorem exists_finer_of_edgeErasure (Δ' : CellDecomposition σ M' base')
    (h : M.IsEdgeErasure M' ι d) (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ Δ : CellDecomposition σ M base, Extends Δ' Δ ι := by
  obtain ⟨L₀, h₀⟩ := exists_layout_of_decomposition Δ'
  obtain ⟨pos, hP, hdiag⟩ := exists_polygons_three M'
  have hq : 0 < 3 := by norm_num
  have hd := hdiag (startCorner h hq).1 (endCorner h hq).1
    ((face_startCorner h hq).trans (face_endCorner h hq).symm) fun e => by
      have := congrArg ι e
      rw [ι_startCorner h, ι_endCorner h] at this
      exact M.flip_ne d ((M.rot⁻¹ * M.flip).injective this)
  rw [face_startCorner] at hd
  obtain ⟨L', rfl, h'⟩ := L₀.exists_recharge hq pos hP
  obtain ⟨L, -, -, hL⟩ := L'.exists_split h hd
  obtain ⟨Δ, hΔ⟩ := L.exists_decomposition base
  refine ⟨Δ, fun x => ⟨id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _, fun t ht => ?_⟩⟩
  rw [id, hΔ _ t ht, hL, h' x t ht, h₀ x t ht]

/-- A vertex that was erased in the map can be put back in a decomposition. -/
theorem exists_finer_of_vertexErasure (Δ' : CellDecomposition σ M' base')
    (h : M.IsVertexErasure M' ι d) (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ Δ : CellDecomposition σ M base, Extends Δ' Δ ι := by
  obtain ⟨L', h'⟩ := exists_layout_of_decomposition Δ'
  obtain ⟨b, hb⟩ := h.exists_eq_flip_rot
  obtain ⟨V₂, E₂, F₂, M₂, h₂, L₂, hflip, -, hpath, -⟩ := L'.exists_insertVertex b (u := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (Q := 2 * 4) (by norm_num) fit_half
  obtain ⟨hff, hrf, hfl, -⟩ := insertVertex_steps h₂ hflip
  -- the map with the new vertex is the finer map
  let η : D' ⊕ Bool → D := Sum.elim ι fun c => bif c then M.rot d else d
  have hη : Bijective η := by
    refine ⟨Injective.sumElim h.injective (fun c c' e => ?_) fun x c => ?_, fun y => ?_⟩
    · rcases c with _ | _ <;> rcases c' with _ | _
      exacts [rfl, absurd e.symm h.rot_ne, absurd e h.rot_ne, rfl]
    · rcases c with _ | _
      exacts [h.ne_left x, h.ne_right x]
    · by_cases hy : y ∈ range ι
      · obtain ⟨x, rfl⟩ := hy
        exact ⟨.inl x, rfl⟩
      rcases h.mem_of_notMem_range hy with rfl | rfl
      exacts [⟨.inr false, rfl⟩, ⟨.inr true, rfl⟩]
  have hηflip : ∀ z, η (M₂.flip z) = M.flip (η z) := by
    have hb' : ι (M'.flip b) = M.flip d := h.flip_apply_flip_rot b hb
    rintro (x | _ | _)
    · rw [hfl]
      split_ifs with h1 h2
      · subst h1
        exact (M.flip_flip _).symm.trans (congrArg M.flip hb.symm)
      · subst h2
        exact (M.flip_flip _).symm.trans (congrArg M.flip hb'.symm)
      · refine h.flip_apply x (fun e => h2 (h.injective (e.trans hb'.symm))) fun e =>
          h1 (h.injective (e.trans hb.symm))
    · rw [hff]
      exact hb'
    · have e : M₂.flip (.inr true) = .inl b := by rw [← hflip, M₂.flip_flip]
      rw [e]
      exact hb
  have hηrot : ∀ z, η (M₂.rot z) = M.rot (η z) := by
    rintro (x | _ | _)
    · rw [← h₂.rot_apply]
      exact h.rot_apply x
    · rw [hrf]
      rfl
    · have e : M₂.rot (.inr true) = .inr false := by rw [← hrf, h₂.rot_rot]
      rw [e]
      exact h.rot_rot.symm
  let ε := (Equiv.ofBijective η hη).symm
  have hε : ∀ y, η (ε y) = y := (Equiv.ofBijective η hη).apply_symm_apply
  have hren : M₂.IsRenaming M ε := ⟨ε.bijective,
    fun y => hη.1 (by rw [hε, hηflip, hε]), fun y => hη.1 (by rw [hε, hηrot, hε])⟩
  obtain ⟨L, hL⟩ := L₂.exists_rename hren
  obtain ⟨Δ, hΔ⟩ := L.exists_decomposition base
  refine ⟨Δ, fun x => ?_⟩
  obtain ⟨c, hc, hx⟩ := hpath x
  have hcI : ∀ t ∈ Icc (0 : ℝ) 1, c * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hc.1.le ht.1, mul_le_one₀ hc.2 ht.1 ht.2⟩
  refine ⟨fun t => c * t, mul_zero c, fun a _ b _ hab => mul_lt_mul_of_pos_left hab hc.1,
    (continuous_const.mul continuous_id).continuousOn, hcI, fun t ht => ?_⟩
  have hεx : ε (ι x) = .inl x := hη.1 (hε _)
  rw [hΔ _ t ht, hL, hεx, ← hx t ht, h' x _ (hcI t ht)]

end BordismPresentation.StringNets
