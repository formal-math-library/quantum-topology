/-
The collapse of the trace of a surgery onto a complex of dimension two.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Lemmas.HandleCalculus.LineField.PositiveReparam
import Canon.FurtherTheorems.TuraevShadow.Proofs.TracePolyhedron
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.ConeCollapse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# The core of the trace of a surgery

The ball with handles of index two collapses onto a polyhedron of dimension two: the cone over the
attaching circles of the handles, together with the cores of the handles.

## Main definitions

* `FurtherTheorems.ShadowExistence.handleEmbedding`: the single handles.

## Main results

* `FurtherTheorems.ShadowExistence.exists_core`
-/

open Set Metric PLBlob PLTopology Geometry.SimplicialComplex HandleCalculus HandleCalculus.Shadow
  Canon

noncomputable section

namespace FurtherTheorems.ShadowExistence

/-- An injective affine map keeps the bound on the number of vertices of a triangulation. -/
theorem exists_triangulation_image_card_le {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {P : Set E} {d : ℕ} {f : E →ᵃ[ℝ] F}
    (hf : Function.Injective f)
    (h : ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = P ∧
      ∀ c ∈ T.faces, c.card ≤ d) :
    ∃ T : Geometry.SimplicialComplex ℝ F, T.faces.Finite ∧ T.space = f '' P ∧
      ∀ c ∈ T.faces, c.card ≤ d := by
  classical
  obtain ⟨T, hT, rfl, hd⟩ := h
  obtain ⟨img, himg, -⟩ := exists_imageComplex T f hf.injOn fun _ _ => ⟨f, fun _ _ => rfl⟩
  refine ⟨img T, ?_, (himg T subset_rfl).2, ?_⟩
  · rw [(himg T subset_rfl).1]
    exact hT.image _
  · rw [(himg T subset_rfl).1]
    rintro _ ⟨c, hc, rfl⟩
    exact Finset.card_image_le.trans (hd c hc)

variable {N m : ℕ}

/-- The embedding of a handle at height `i`. -/
def handleEmbedding (N i : ℕ) : (Fin 4 → ℝ) →ᴬ[ℝ] ℝ × (Fin N → ℝ) × (Fin 5 → ℝ) where
  toFun x := handleMap N (Fin.cons (i : ℝ) x)
  linear := (handleMap N).toLinearMap ∘ₗ LinearMap.pi (Fin.cons 0 LinearMap.proj)
  map_vadd' x v := by
    rw [LinearMap.comp_apply, vadd_eq_add, vadd_eq_add, ContinuousLinearMap.coe_coe, ← map_add]
    congr 1
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp
  cont := (handleMap N).continuous.comp (continuous_const.finCons continuous_id)

/-- The coordinates of a handle. -/
def handleCoord (N : ℕ) : ℝ × (Fin N → ℝ) × (Fin 5 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  (ContinuousLinearMap.pi fun k : Fin 4 => (ContinuousLinearMap.proj k.succ).comp
    ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 5 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ _))).toContinuousAffineMap

/-- The coordinates of a handle are a left inverse of its embedding. -/
theorem handleCoord_handleEmbedding (N i : ℕ) (x : Fin 4 → ℝ) :
    handleCoord N (handleEmbedding N i x) = x := rfl

/-- The embedding of a handle is injective. -/
theorem injective_handleEmbedding (N i : ℕ) : Function.Injective (handleEmbedding N i) :=
  Function.LeftInverse.injective (handleCoord_handleEmbedding N i)

/-- The handles are the images of the single ones. -/
theorem image_prodSet_heights (P : Set (Fin 4 → ℝ)) :
    handleMap N '' prodSet (heights m) P = ⋃ i : Fin m, handleEmbedding N i '' P := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨z, ⟨⟨i, hi⟩, hz⟩, rfl⟩
    refine ⟨i, _, hz, ?_⟩
    change handleMap N (Fin.cons ((i : ℕ) : ℝ) (Fin.tail z)) = _
    rw [show ((i : ℕ) : ℝ) = z 0 from hi, Fin.cons_self_tail]
  · rintro ⟨i, z, hz, rfl⟩
    exact ⟨Fin.cons ((i : ℕ) : ℝ) z, ⟨⟨i, rfl⟩, hz⟩, rfl⟩

/-- Handles of different heights are disjoint. -/
theorem disjoint_handleEmbedding {i j : Fin m} (hij : i ≠ j) (P P' : Set (Fin 4 → ℝ)) :
    Disjoint (handleEmbedding N i '' P) (handleEmbedding N j '' P') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  have h0 : ((j : ℕ) : ℝ) = (i : ℕ) := congrArg (fun p => p.2.2 0) h
  exact hij (Fin.ext (by exact_mod_cast h0.symm))

variable {Q : Set ((Fin N → ℝ) × (Fin 5 → ℝ))}

/-- **The core of the trace.**  The ball with the handles collapses onto a complex of dimension at
most two. -/
theorem exists_core (hQp : IsCompactPolyhedron Q) (hS : (spherePart m Q).Nonempty)
    (hQ : ∀ z, (0, z) ∈ Q → z ∈ prodSet (heights m) (attachingRegion 4 2 ∩ freeRegion)) :
    ∃ K : Geometry.SimplicialComplex ℝ (ℝ × (Fin N → ℝ) × (Fin 5 → ℝ)), K.faces.Finite ∧
      K.space.Nonempty ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧
        PolyhedronCollapses (ballPart m Q ∪ handlePart N m) K.space := by
  classical
  have hinj := injective_handleEmbedding N
  have hcube : IsCompactPolyhedron (Icc (-1 : Fin 4 → ℝ) 1) := isCompactPolyhedron_Icc _ _
  obtain ⟨T₁, hT₁, hsp₁, hd₁⟩ := exists_sphere_triangulation (n := 4) (le_refl 2)
  obtain ⟨T₂, hT₂, hsp₂, hd₂⟩ := exists_slab_triangulation 4 2
  -- the attaching circles and the cores
  obtain ⟨C, hC, hCs, hCd⟩ := exists_biUnion_triangulation_card_le (Finset.univ : Finset (Fin m))
    (fun i => handleEmbedding N i '' (slab 4 2 ∩ attachingRegion 4 2)) fun i _ =>
      exists_triangulation_image_card_le (hinj i) ⟨T₁, hT₁, hsp₁, hd₁⟩
  obtain ⟨D, hD, hDs, hDd⟩ := exists_biUnion_triangulation_card_le (Finset.univ : Finset (Fin m))
    (fun i => handleEmbedding N i '' slab 4 2) fun i _ =>
      exists_triangulation_image_card_le (hinj i) ⟨T₂, hT₂, hsp₂, hd₂⟩
  simp only [Finset.mem_univ, iUnion_true] at hCs hDs
  have hinter := ballPart_inter_handlePart (m := m) hQ
  have hhandle : handlePart N m = ⋃ i : Fin m, handleEmbedding N i '' Icc (-1) 1 :=
    image_prodSet_heights _
  rw [image_prodSet_heights] at hinter
  have hSp := isCompactPolyhedron_spherePart (m := m) hQp
  have hv := isRadialBase_spherePart (m := m) Q
  have hins : insert (1, 0) (coneOver (1, 0) (spherePart m Q)) = ballPart m Q := by
    refine insert_eq_of_mem ?_
    obtain ⟨x, hx⟩ := hS
    exact ⟨(x, 0), ⟨hx, by simp⟩, by simp⟩
  -- the attaching regions lie in the sphere
  have hsub : ∀ i : Fin m, handleEmbedding N i '' attachingRegion 4 2 ⊆ spherePart m Q := by
    rintro i _ ⟨x, hx, rfl⟩
    exact ⟨(0, Fin.cons ((i : ℕ) : ℝ) x), .inr ⟨Fin.cons ((i : ℕ) : ℝ) x, ⟨⟨i, rfl⟩, hx⟩, rfl⟩, rfl⟩
  have hCS : C.space ⊆ spherePart m Q := by
    rw [hCs]
    exact iUnion_subset fun i => (image_mono inter_subset_right).trans (hsub i)
  have hslab : slab 4 2 ⊆ Icc (-1 : Fin 4 → ℝ) 1 := fun _ h => h.1
  have hDH : D.space ⊆ handlePart N m := by
    rw [hDs, hhandle]
    exact iUnion_mono fun i => image_mono hslab
  -- the handles collapse
  have h1 : PolyhedronCollapses (ballPart m Q ∪ handlePart N m) (ballPart m Q ∪ D.space) := by
    have := polyhedronCollapses_iUnion (A := ballPart m Q)
      (P := fun i : Fin m => handleEmbedding N i '' Icc (-1) 1)
      (Q := fun i : Fin m => handleEmbedding N i '' (slab 4 2 ∪ attachingRegion 4 2))
      (fun i => polyhedronCollapses_image
        (isPLEmbeddingOn_affine hcube (handleEmbedding N i).toAffineMap (hinj i).injOn) subset_rfl
        (polyhedronCollapses_cube (by norm_num))) (isCompactPolyhedron_coneOver hSp _)
      (fun i x hx => by
        have h : x ∈ ballPart m Q ∩ handlePart N m :=
          ⟨hx.2, hhandle ▸ mem_iUnion.2 ⟨i, hx.1⟩⟩
        rw [hinter, mem_iUnion] at h
        obtain ⟨j, hj⟩ := h
        obtain rfl : i = j := by
          by_contra hij
          exact (disjoint_handleEmbedding hij _ _).notMem_of_mem_left hx.1 hj
        exact image_mono subset_union_right hj) fun i j hij x hx =>
        absurd hx.2 ((disjoint_handleEmbedding hij _ _).notMem_of_mem_left hx.1)
    have hrest : (ballPart m Q ∪ ⋃ i : Fin m, handleEmbedding N i '' (slab 4 2 ∪
        attachingRegion 4 2)) = ballPart m Q ∪ D.space := by
      rw [hDs]
      refine subset_antisymm (union_subset subset_union_left (iUnion_subset fun i => ?_))
        (union_subset_union_right _ (iUnion_mono fun i => image_mono subset_union_left))
      rw [image_union, union_comm]
      exact union_subset_union ((hsub i).trans (subset_coneOver _ _)) (subset_iUnion_of_subset i
        subset_rfl)
    rwa [← hhandle, hrest] at this
  -- the ball collapses
  have h2 : PolyhedronCollapses (ballPart m Q ∪ D.space)
      (insert (1, 0) (coneOver (1, 0) C.space) ∪ D.space) := by
    refine polyhedronCollapses_union (hins ▸ polyhedronCollapses_cone hSp ⟨C, hC, rfl⟩ hCS hv) D hD
      fun x hx => .inr (subset_coneOver _ _ ?_)
    have h : x ∈ ballPart m Q ∩ handlePart N m := ⟨hx.1, hDH hx.2⟩
    rw [hinter, mem_iUnion] at h
    obtain ⟨i, hi⟩ := h
    have h' := hx.2
    rw [hDs, mem_iUnion] at h'
    obtain ⟨j, hj⟩ := h'
    obtain rfl : i = j := by
      by_contra hij
      exact (disjoint_handleEmbedding hij _ _).notMem_of_mem_left hi hj
    rw [hCs, mem_iUnion]
    exact ⟨i, image_inter (hinj i) ▸ ⟨hj, hi⟩⟩
  obtain ⟨B, hB, hBs⟩ := exists_coneComplex (T := C) (v := (1, 0))
    ⟨fun h => hv.1 (hCS h), fun b hb b' hb' => hv.2 b (hCS hb) b' (hCS hb')⟩
  obtain ⟨K, hK, hKs, hKd⟩ := exists_union_triangulation_card_le (n := 3) (T₁ := B) (T₂ := D)
    (by
      rw [hB]
      refine hC.union (((hC.insert ∅).image (insert (1, 0))).subset ?_)
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hs.symm, rfl⟩) hD
    (by
      rw [hB]
      rintro s (hs | ⟨s, hs | rfl, rfl⟩)
      · exact (hCd s hs).trans (by norm_num)
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hCd s hs))
      · simp) hDd
  refine ⟨K, hK, ?_, hKd, ?_⟩
  · rw [hKs, hBs]
    exact ⟨_, .inl (mem_insert _ _)⟩
  · rw [hKs, hBs]
    exact polyhedronCollapses_trans h1 h2

end FurtherTheorems.ShadowExistence
