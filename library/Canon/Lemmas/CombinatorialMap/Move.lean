import Canon.CombinatorialMap.Move
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.FirstReturn

/-!
# Erasing an edge or a vertex of a combinatorial map

Lemmas on the two moves between combinatorial maps: what the cells of the new map are, and how
many there are.
-/

universe u

namespace CombinatorialMapB


namespace IsEdgeErasure

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- No dart of the new map is the erased dart. -/
theorem ne_left (h : M.IsEdgeErasure M' ι d) (x : D') : ι x ≠ d := fun hx => by
  have h1 : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [h.range_eq, hx] at h1
  exact h1 (Set.mem_insert _ _)

/-- No dart of the new map is the other end of the erased edge. -/
theorem ne_right (h : M.IsEdgeErasure M' ι d) (x : D') : ι x ≠ M.flip d := fun hx => by
  have h1 : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [h.range_eq, hx] at h1
  exact h1 (Set.mem_insert_of_mem _ rfl)

/-- Every dart off the erased edge is a dart of the new map. -/
theorem exists_eq (h : M.IsEdgeErasure M' ι d) {y : D} (hy : y ≠ d) (hy' : y ≠ M.flip d) :
    ∃ x, ι x = y := by
  have h1 : y ∈ Set.range ι := by
    rw [h.range_eq]
    rintro (h2 | h2)
    · exact hy h2
    · exact hy' h2
  exact h1

/-- A dart of the old map that is not a dart of the new map is an end of the erased edge. -/
theorem mem_of_notMem_range (h : M.IsEdgeErasure M' ι d) {y : D} (hy : y ∉ Set.range ι) :
    y = d ∨ y = M.flip d := by
  rw [h.range_eq] at hy
  by_contra h1
  exact hy fun h2 => h1 h2

/-- Every vertex keeps a dart when an edge is erased: an end of the erased edge with no other
dart would have one face on both sides of that edge. -/
theorem vert_surjective (h : M.IsEdgeErasure M' ι d) (v : V) : ∃ x, M.vert (ι x) = v := by
  obtain ⟨y, rfl⟩ := M.vert_surjective v
  by_cases hy : y = d
  · have h7 : M.rot d ≠ d := fun h7 => by
      have h8 := M.face_flip_eq d
      rw [show M.rot.symm d = d from by rw [Equiv.symm_apply_eq, h7]] at h8
      exact h.face_ne h8.symm
    have h8 : M.rot d ≠ M.flip d := fun h8 => h.vert_ne (by rw [← h8, M.vert_rot_eq])
    obtain ⟨x, hx⟩ := h.exists_eq h7 h8
    exact ⟨x, by rw [hx, hy, M.vert_rot_eq]⟩
  · by_cases hy' : y = M.flip d
    · have h7 : M.rot (M.flip d) ≠ M.flip d := fun h7 => by
        have h8 := M.face_flip_eq (M.flip d)
        rw [show M.rot.symm (M.flip d) = M.flip d from by rw [Equiv.symm_apply_eq, h7],
          M.flip_flip] at h8
        exact h.face_ne h8
      have h8 : M.rot (M.flip d) ≠ d := fun h8 => h.vert_ne (by rw [← h8, M.vert_rot_eq, h8])
      obtain ⟨x, hx⟩ := h.exists_eq h8 h7
      exact ⟨x, by rw [hx, hy', M.vert_rot_eq]⟩
    · obtain ⟨x, hx⟩ := h.exists_eq hy hy'
      exact ⟨x, by rw [hx]⟩

/-- An edge erasure from conditions that can be checked by computation when the darts are
listed. -/
theorem of_checks (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F')
    (ι : D' → D) (d : D) (N : ℕ) (h1 : M.face d ≠ M.face (M.flip d))
    (h2 : Function.Injective ι) (h3 : ∀ y, (∃ x, ι x = y) ↔ y ≠ d ∧ y ≠ M.flip d)
    (h4 : M.vert d ≠ M.vert (M.flip d)) (h5 : ∀ x, ι (M'.flip x) = M.flip (ι x))
    (h6 : ∀ x, ∃ n < N, ι (M'.rot x) = M.rot^[n + 1] (ι x) ∧
      ∀ m < n, M.rot^[m + 1] (ι x) = d ∨ M.rot^[m + 1] (ι x) = M.flip d) :
    M.IsEdgeErasure M' ι d where
  face_ne := h1
  injective := h2
  range_eq := by
    ext y
    rw [Set.mem_range, h3]
    simp
  vert_ne := h4
  flip_apply := h5
  rot_apply x := by
    obtain ⟨n, -, hn, hm⟩ := h6 x
    exact ⟨n, hn, hm⟩

/-- Erasing an edge keeps the vertices: two darts of the new map lie at one vertex exactly
when they do in the old map. -/
theorem vert_eq_iff (h : M.IsEdgeErasure M' ι d) (x y : D') :
    M'.vert x = M'.vert y ↔ M.vert (ι x) = M.vert (ι y) := by
  rw [M'.vert_eq_iff, M.vert_eq_iff]
  refine sameCycle_iff_of_firstReturn M.rot M'.rot ι h.injective (fun x => ?_) x y
  obtain ⟨n, hn, hm⟩ := h.rot_apply x
  refine ⟨n, hn, fun m hmn hr => ?_⟩
  obtain ⟨z, hz⟩ := hr
  rcases hm m hmn with h1 | h1
  · exact h.ne_left z (hz.trans h1)
  · exact h.ne_right z (hz.trans h1)

/-- Erasing an edge keeps the other edges: two darts of the new map are ends of one edge
exactly when they are in the old map. -/
theorem edge_eq_iff (h : M.IsEdgeErasure M' ι d) (x y : D') :
    M'.edge x = M'.edge y ↔ M.edge (ι x) = M.edge (ι y) := by
  rw [M'.edge_eq_iff, M.edge_eq_iff, ← h.flip_apply]
  exact ⟨fun h1 => h1.imp (congrArg ι) (congrArg ι),
    fun h1 => h1.imp (fun e => h.injective e) (fun e => h.injective e)⟩

/-- The walk around a face of the new map is the first-return map of the walk of the old map
followed across the erased edge. -/
theorem faceStep_firstReturn [DecidableEq D] (h : M.IsEdgeErasure M' ι d) (x : D') :
    ∃ n : ℕ, ι ((M'.rot⁻¹ * M'.flip) x) =
        ((M.rot⁻¹ * M.flip) * Equiv.swap d (M.flip d))^[n + 1] (ι x) ∧
      ∀ m < n, ((M.rot⁻¹ * M.flip) * Equiv.swap d (M.flip d))^[m + 1] (ι x) ∉ Set.range ι := by
  obtain ⟨n, hn, hm⟩ := h.rot_apply ((M'.rot⁻¹ * M'.flip) x)
  have hw : M'.rot ((M'.rot⁻¹ * M'.flip) x) = M'.flip x := by simp
  rw [hw, h.flip_apply] at hn
  have hstep : ∀ y, y = d ∨ y = M.flip d →
      ((M.rot⁻¹ * M.flip) * Equiv.swap d (M.flip d)) y = M.rot.symm y := by
    rintro y (rfl | rfl)
    · simp [M.flip_flip]
    · simp
  have key : ∀ j, j ≤ n → ((M.rot⁻¹ * M.flip) * Equiv.swap d (M.flip d))^[j + 1] (ι x) =
      M.rot^[n - j] (ι ((M'.rot⁻¹ * M'.flip) x)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 : Equiv.swap d (M.flip d) (ι x) = ι x :=
        Equiv.swap_apply_of_ne_of_ne (h.ne_left x) (h.ne_right x)
      rw [Function.iterate_one, Equiv.Perm.mul_apply, h1, Equiv.Perm.mul_apply, hn,
        Function.iterate_succ_apply']
      simp
    | succ j ih =>
      intro hj
      have h2 := hm (n - j - 1) (by omega)
      rw [show n - j - 1 + 1 = n - j by omega] at h2
      rw [Function.iterate_succ_apply', ih (by omega), hstep _ h2]
      rw [show n - j = (n - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
      simp
  refine ⟨n, by rw [key n le_rfl]; simp, fun m hmn hr => ?_⟩
  rw [key m hmn.le] at hr
  obtain ⟨z, hz⟩ := hr
  have h2 := hm (n - m - 1) (by omega)
  rw [show n - m - 1 + 1 = n - m by omega] at h2
  rcases h2 with h1 | h1
  · exact h.ne_left z (hz.trans h1)
  · exact h.ne_right z (hz.trans h1)


/-- The two faces at the erased edge become one face, and the other faces stay apart: two
darts of the new map lie on one face exactly when they did before, or each of them lay on one
of the two faces at the erased edge. -/
theorem face_eq_iff (h : M.IsEdgeErasure M' ι d) (x y : D') :
    M'.face x = M'.face y ↔ M.face (ι x) = M.face (ι y) ∨
      ((M.face d = M.face (ι x) ∨ M.face (M.flip d) = M.face (ι x)) ∧
        (M.face d = M.face (ι y) ∨ M.face (M.flip d) = M.face (ι y))) := by
  classical
  have hab : ¬ (M.rot⁻¹ * M.flip).SameCycle d (M.flip d) := fun hs =>
    h.face_ne ((M.face_eq_iff _ _).2 hs)
  rw [M'.face_eq_iff, sameCycle_iff_of_firstReturn
    ((M.rot⁻¹ * M.flip) * Equiv.swap d (M.flip d)) (M'.rot⁻¹ * M'.flip) ι h.injective
    (fun x => h.faceStep_firstReturn x) x y, sameCycle_mul_swap_iff _ hab]
  simp only [M.face_eq_iff]

/-- A dart of the new map lies on one of the two faces at the erased edge. -/
theorem exists_face_eq (h : M.IsEdgeErasure M' ι d) :
    ∃ x, M.face d = M.face (ι x) ∨ M.face (M.flip d) = M.face (ι x) := by
  obtain ⟨x, hx⟩ := h.vert_surjective (M.vert d)
  have hx' : M.rot.SameCycle (ι x) d := (M.vert_eq_iff _ _).1 hx
  by_cases h1 : M.rot.symm d = d
  · have h2 : M.rot d = d := by
      conv_lhs => rw [← h1]
      exact M.rot.apply_symm_apply d
    exact absurd ((Equiv.Perm.SameCycle.symm hx').eq_of_left
      (Function.mem_fixedPoints_iff.2 h2)).symm (h.ne_left x)
  by_cases h2 : M.rot.symm d = M.flip d
  · have h3 : M.rot (M.flip d) = d := by
      rw [← h2]
      exact M.rot.apply_symm_apply d
    by_cases h4 : M.rot.symm (M.flip d) = d
    · have h5 : M.rot d = M.flip d := by
        conv_lhs => rw [← h4]
        exact M.rot.apply_symm_apply _
      exfalso
      obtain ⟨n, hn⟩ := (Equiv.Perm.SameCycle.symm hx').exists_nat_pow_eq
      have h6 : ∀ n : ℕ, (M.rot ^ n) d = d ∨ (M.rot ^ n) d = M.flip d := by
        intro n
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with ih | ih
          · rw [ih, h5]; exact Or.inr rfl
          · rw [ih, h3]; exact Or.inl rfl
      rcases h6 n with h7 | h7
      · exact h.ne_left x (hn.symm.trans h7)
      · exact h.ne_right x (hn.symm.trans h7)
    · have h5 : M.rot.symm (M.flip d) ≠ M.flip d := fun h5 => by
        have h6 : M.rot (M.flip d) = M.flip d := by
          conv_lhs => rw [← h5]
          exact M.rot.apply_symm_apply _
        exact M.flip_ne d (h6.symm.trans h3)
      obtain ⟨z, hz⟩ := h.exists_eq h4 h5
      refine ⟨z, Or.inl ?_⟩
      have h6 := M.face_flip_eq (M.flip d)
      rw [M.flip_flip] at h6
      rw [hz, h6]
  · obtain ⟨z, hz⟩ := h.exists_eq h1 h2
    exact ⟨z, Or.inr (by rw [hz, M.face_flip_eq])⟩

/-- The vertices of the new map are the vertices of the old map: the vertex of a dart of the
new map is sent to its vertex in the old map. -/
noncomputable def vertEquiv (h : M.IsEdgeErasure M' ι d) : V' ≃ V :=
  Equiv.ofBijective (fun v => M.vert (ι (Function.surjInv M'.vert_surjective v))) <| by
    constructor
    · intro v w hvw
      have h1 := (h.vert_eq_iff _ _).2 hvw
      rwa [Function.surjInv_eq M'.vert_surjective, Function.surjInv_eq M'.vert_surjective] at h1
    · intro v
      obtain ⟨x, hx⟩ := h.vert_surjective v
      refine ⟨M'.vert x, ?_⟩
      rw [← hx]
      exact (h.vert_eq_iff _ _).1 (Function.surjInv_eq M'.vert_surjective _)

/-- The bijection of vertices sends the vertex of a dart to the vertex of its image. -/
theorem vertEquiv_vert (h : M.IsEdgeErasure M' ι d) (x : D') :
    h.vertEquiv (M'.vert x) = M.vert (ι x) :=
  (h.vert_eq_iff _ _).1 (Function.surjInv_eq M'.vert_surjective _)

/-- Erasing an edge keeps the number of vertices. -/
theorem card_vert (h : M.IsEdgeErasure M' ι d) : Nat.card V' = Nat.card V :=
  Nat.card_congr h.vertEquiv

/-- The edges of the new map as edges of the old map: the edge of a dart of the new map is
sent to its edge in the old map. -/
noncomputable def edgeMap (_h : M.IsEdgeErasure M' ι d) (e : E') : E :=
  M.edge (ι (Function.surjInv M'.edge_surjective e))

/-- The map of edges sends the edge of a dart to the edge of its image. -/
theorem edgeMap_edge (h : M.IsEdgeErasure M' ι d) (x : D') :
    h.edgeMap (M'.edge x) = M.edge (ι x) :=
  (h.edge_eq_iff _ _).1 (Function.surjInv_eq M'.edge_surjective _)

/-- Distinct edges stay distinct in the map before an edge is erased. -/
theorem edgeMap_injective (h : M.IsEdgeErasure M' ι d) : Function.Injective h.edgeMap := by
  intro v w hvw
  have h1 := (h.edge_eq_iff _ _).2 hvw
  rwa [Function.surjInv_eq M'.edge_surjective, Function.surjInv_eq M'.edge_surjective] at h1

/-- The edges of the new map are the edges of the old map other than the erased one. -/
theorem range_edgeMap (h : M.IsEdgeErasure M' ι d) : Set.range h.edgeMap = {M.edge d}ᶜ := by
  ext e
  constructor
  · rintro ⟨e', rfl⟩ he
    obtain ⟨x, rfl⟩ := M'.edge_surjective e'
    rw [h.edgeMap_edge] at he
    rcases (M.edge_eq_iff _ _).1 he with h1 | h1
    · exact h.ne_left x h1.symm
    · exact h.ne_right x (by rw [h1, M.flip_flip])
  · intro he
    obtain ⟨y, rfl⟩ := M.edge_surjective e
    have h1 : y ≠ d := fun h1 => he (by rw [h1]; rfl)
    have h2 : y ≠ M.flip d := fun h2 => he (by rw [h2, M.edge_flip_eq]; rfl)
    obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
    exact ⟨M'.edge x, h.edgeMap_edge x⟩

/-- Erasing an edge lowers the number of edges by one. -/
theorem card_edge (h : M.IsEdgeErasure M' ι d) : Nat.card E' + 1 = Nat.card E := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  rw [← Nat.card_range_of_injective h.edgeMap_injective, h.range_edgeMap]
  have h1 := Set.ncard_add_ncard_compl ({M.edge d} : Set E)
  rw [Set.ncard_singleton] at h1
  rw [Nat.card_coe_set_eq]
  omega

/-- The faces of the old map as faces of the new map: the face of a dart of the new map, in
the old map, is sent to its face in the new map, and the two faces at the erased edge are sent
to one face. -/
noncomputable def faceMap (h : M.IsEdgeErasure M' ι d) (f : F) : F' :=
  open Classical in
  if hf : ∃ x, M.face (ι x) = f then M'.face hf.choose else M'.face h.exists_face_eq.choose

/-- The map of faces sends the face of a kept dart to its face after the erasure. -/
theorem faceMap_face (h : M.IsEdgeErasure M' ι d) (x : D') :
    h.faceMap (M.face (ι x)) = M'.face x := by
  have hf : ∃ y, M.face (ι y) = M.face (ι x) := ⟨x, rfl⟩
  rw [faceMap, dif_pos hf]
  exact (h.face_eq_iff _ _).2 (Or.inl hf.choose_spec)

/-- Each face of the old map is the face of a dart of the new map, or it is one of the two
faces at the erased edge. -/
theorem exists_faceMap_eq (h : M.IsEdgeErasure M' ι d) (f : F) :
    ∃ x, h.faceMap f = M'.face x ∧ (M.face (ι x) = f ∨
      ((f = M.face d ∨ f = M.face (M.flip d)) ∧
        (M.face d = M.face (ι x) ∨ M.face (M.flip d) = M.face (ι x)))) := by
  by_cases hf : ∃ x, M.face (ι x) = f
  · obtain ⟨x, rfl⟩ := hf
    exact ⟨x, h.faceMap_face x, Or.inl rfl⟩
  · refine ⟨h.exists_face_eq.choose, by rw [faceMap, dif_neg hf],
      Or.inr ⟨?_, h.exists_face_eq.choose_spec⟩⟩
    obtain ⟨y, rfl⟩ := M.face_surjective f
    by_cases h1 : y = d
    · exact Or.inl (by rw [h1])
    · by_cases h2 : y = M.flip d
      · exact Or.inr (by rw [h2])
      · obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
        exact absurd ⟨x, rfl⟩ hf

/-- Two faces of the old map become one face of the new map exactly when they are equal or
they are the two faces at the erased edge. -/
theorem faceMap_eq_iff (h : M.IsEdgeErasure M' ι d) (f g : F) :
    h.faceMap f = h.faceMap g ↔ f = g ∨
      ((f = M.face d ∨ f = M.face (M.flip d)) ∧ (g = M.face d ∨ g = M.face (M.flip d))) := by
  obtain ⟨x, hx, hx'⟩ := h.exists_faceMap_eq f
  obtain ⟨y, hy, hy'⟩ := h.exists_faceMap_eq g
  rw [hx, hy, h.face_eq_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · rcases hx' with rfl | ⟨h3, h4⟩ <;> rcases hy' with rfl | ⟨h5, h6⟩
      · exact Or.inl h1
      · rw [← h1] at h6
        exact Or.inr ⟨h6.imp Eq.symm Eq.symm, h5⟩
      · rw [h1] at h4
        exact Or.inr ⟨h3, h4.imp Eq.symm Eq.symm⟩
      · exact Or.inr ⟨h3, h5⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hx' with rfl | ⟨h3, -⟩
        · exact h1.imp Eq.symm Eq.symm
        · exact h3
      · rcases hy' with rfl | ⟨h5, -⟩
        · exact h2.imp Eq.symm Eq.symm
        · exact h5
  · rintro (rfl | ⟨h1, h2⟩)
    · rcases hx' with rfl | ⟨h3, h4⟩ <;> rcases hy' with h5 | ⟨h5, h6⟩
      · exact Or.inl h5.symm
      · exact Or.inr ⟨h5.imp Eq.symm Eq.symm, h6⟩
      · rw [← h5] at h3
        exact Or.inr ⟨h4, h3.imp Eq.symm Eq.symm⟩
      · exact Or.inr ⟨h4, h6⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hx' with rfl | ⟨-, h4⟩
        · exact h1.imp Eq.symm Eq.symm
        · exact h4
      · rcases hy' with rfl | ⟨-, h6⟩
        · exact h2.imp Eq.symm Eq.symm
        · exact h6

/-- Every face after an edge erasure comes from a face before it. -/
theorem faceMap_surjective (h : M.IsEdgeErasure M' ι d) : Function.Surjective h.faceMap := by
  intro f
  obtain ⟨x, rfl⟩ := M'.face_surjective f
  exact ⟨_, h.faceMap_face x⟩

/-- Erasing an edge lowers the number of faces by one. -/
theorem card_face (h : M.IsEdgeErasure M' ι d) : Nat.card F' + 1 = Nat.card F := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hbij : Function.Bijective
      (fun f : ({M.face (M.flip d)}ᶜ : Set F) => h.faceMap f.1) := by
    constructor
    · rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
      rcases (h.faceMap_eq_iff f g).1 hfg with h1 | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exact Subtype.ext ((h1.resolve_right hf).trans (h2.resolve_right hg).symm)
    · intro f
      obtain ⟨g, rfl⟩ := h.faceMap_surjective f
      by_cases hg : g = M.face (M.flip d)
      · refine ⟨⟨M.face d, h.face_ne⟩, ?_⟩
        exact (h.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr hg⟩)
      · exact ⟨⟨g, hg⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij]
  have h1 := Set.ncard_add_ncard_compl ({M.face (M.flip d)} : Set F)
  rw [Set.ncard_singleton] at h1
  rw [Nat.card_coe_set_eq]
  omega

/-- Erasing an edge keeps the Euler characteristic. -/
theorem card_sub_card_add_card (h : M.IsEdgeErasure M' ι d) :
    (Nat.card V' : ℤ) - Nat.card E' + Nat.card F' = Nat.card V - Nat.card E + Nat.card F := by
  rw [h.card_vert, ← h.card_edge, ← h.card_face]
  push_cast
  ring


/-- The map after erasing an edge is unique: two maps on the same darts that are both the old
map with the edge of `d` erased have the same `flip`. -/
theorem flip_eq {V'' E'' F'' : Type u} {M'' : CombinatorialMapB D' V'' E'' F''}
    (h : M.IsEdgeErasure M' ι d) (h' : M.IsEdgeErasure M'' ι d) : M'.flip = M''.flip :=
  Equiv.ext fun x => h.injective ((h.flip_apply x).trans (h'.flip_apply x).symm)

/-- The map after erasing an edge is unique: two maps on the same darts that are both the old
map with the edge of `d` erased have the same `rot`. -/
theorem rot_eq {V'' E'' F'' : Type u} {M'' : CombinatorialMapB D' V'' E'' F''}
    (h : M.IsEdgeErasure M' ι d) (h' : M.IsEdgeErasure M'' ι d) : M'.rot = M''.rot := by
  refine Equiv.ext fun x => h.injective ?_
  obtain ⟨n, hn, hm⟩ := h.rot_apply x
  obtain ⟨n', hn', hm'⟩ := h'.rot_apply x
  have key : ∀ {a b : ℕ} {y : D'}, ι y = M.rot^[a + 1] (ι x) →
      (∀ m < b, M.rot^[m + 1] (ι x) ∈ ({d, M.flip d} : Set D)) → ¬ a < b := by
    intro a b y hy hb hab
    rcases hb a hab with h1 | h1
    · exact h.ne_left y (hy.trans h1)
    · exact h.ne_right y (hy.trans h1)
  have hnn : n = n' := le_antisymm (not_lt.1 (key hn' hm)) (not_lt.1 (key hn hm'))
  rw [hn, hn', hnn]

end IsEdgeErasure

namespace IsVertexErasure

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- No dart of the new map is the erased dart. -/
theorem ne_left (h : M.IsVertexErasure M' ι d) (x : D') : ι x ≠ d := fun hx => by
  have h1 : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [h.range_eq, hx] at h1
  exact h1 (Set.mem_insert _ _)

/-- No dart of the new map is the other dart at the erased vertex. -/
theorem ne_right (h : M.IsVertexErasure M' ι d) (x : D') : ι x ≠ M.rot d := fun hx => by
  have h1 : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [h.range_eq, hx] at h1
  exact h1 (Set.mem_insert_of_mem _ rfl)

/-- Every dart that does not start at the erased vertex is a dart of the new map. -/
theorem exists_eq (h : M.IsVertexErasure M' ι d) {y : D} (hy : y ≠ d) (hy' : y ≠ M.rot d) :
    ∃ x, ι x = y := by
  have h1 : y ∈ Set.range ι := by
    rw [h.range_eq]
    rintro (h2 | h2)
    · exact hy h2
    · exact hy' h2
  exact h1

/-- A dart of the old map that is not a dart of the new map starts at the erased vertex. -/
theorem mem_of_notMem_range (h : M.IsVertexErasure M' ι d) {y : D} (hy : y ∉ Set.range ι) :
    y = d ∨ y = M.rot d := by
  rw [h.range_eq] at hy
  by_contra h1
  exact hy fun h2 => h1 h2

/-- A vertex erasure from conditions that can be checked by computation when the darts are
listed. -/
theorem of_checks (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F')
    (ι : D' → D) (d : D) (h1 : M.rot (M.rot d) = d) (h2 : M.rot d ≠ d)
    (h3 : M.rot d ≠ M.flip d) (h4 : Function.Injective ι)
    (h5 : ∀ y, (∃ x, ι x = y) ↔ y ≠ d ∧ y ≠ M.rot d) (h6 : ∀ x, ι (M'.rot x) = M.rot (ι x))
    (h7 : ∀ x, ι x ≠ M.flip d → ι x ≠ M.flip (M.rot d) → ι (M'.flip x) = M.flip (ι x))
    (h8 : ∀ x, ι x = M.flip d → ι (M'.flip x) = M.flip (M.rot d)) :
    M.IsVertexErasure M' ι d where
  rot_rot := h1
  rot_ne := h2
  rot_ne_flip := h3
  injective := h4
  range_eq := by
    ext y
    rw [Set.mem_range, h5]
    simp
  rot_apply := h6
  flip_apply := h7
  flip_apply_flip := h8

/-- The erased dart is no loop at the erased vertex. -/
theorem flip_rot_ne (h : M.IsVertexErasure M' ι d) : M.flip (M.rot d) ≠ d := fun h1 =>
  h.rot_ne_flip (by rw [← M.flip_flip (M.rot d), h1])

/-- The far end of the edge of the erased dart is a dart of the new map. -/
theorem exists_eq_flip (h : M.IsVertexErasure M' ι d) : ∃ x, ι x = M.flip d :=
  h.exists_eq (M.flip_ne d) (Ne.symm h.rot_ne_flip)

/-- The far end of the other edge at the erased vertex is a dart of the new map. -/
theorem exists_eq_flip_rot (h : M.IsVertexErasure M' ι d) : ∃ x, ι x = M.flip (M.rot d) :=
  h.exists_eq h.flip_rot_ne (M.flip_ne _)

/-- In the new map the far end of the second edge at the erased vertex is joined to the far
end of the first. -/
theorem flip_apply_flip_rot (h : M.IsVertexErasure M' ι d) (x : D')
    (hx : ι x = M.flip (M.rot d)) : ι (M'.flip x) = M.flip d := by
  obtain ⟨y, hy⟩ := h.exists_eq_flip
  have h1 : M'.flip y = x := h.injective ((h.flip_apply_flip y hy).trans hx.symm)
  rw [← h1, M'.flip_flip, hy]

/-- Erasing a vertex keeps the other vertices: two darts of the new map lie at one vertex
exactly when they do in the old map. -/
theorem vert_eq_iff (h : M.IsVertexErasure M' ι d) (x y : D') :
    M'.vert x = M'.vert y ↔ M.vert (ι x) = M.vert (ι y) := by
  rw [M'.vert_eq_iff, M.vert_eq_iff]
  exact sameCycle_iff_of_firstReturn M.rot M'.rot ι h.injective
    (fun x => ⟨0, h.rot_apply x, fun m hm => absurd hm (Nat.not_lt_zero m)⟩) x y

/-- The edges of the new map: two darts of the new map are ends of one edge exactly when
they are in the old map, or each of them is an end of one of the two edges at the erased
vertex. -/
theorem edge_eq_iff (h : M.IsVertexErasure M' ι d) (x y : D') :
    M'.edge x = M'.edge y ↔ M.edge (ι x) = M.edge (ι y) ∨
      ((M.edge d = M.edge (ι x) ∨ M.edge (M.rot d) = M.edge (ι x)) ∧
        (M.edge d = M.edge (ι y) ∨ M.edge (M.rot d) = M.edge (ι y))) := by
  have hd : ∀ z, M.edge d = M.edge (ι z) ↔ ι z = M.flip d := fun z => by
    rw [M.edge_eq_iff]
    exact ⟨fun h1 => h1.resolve_left (h.ne_left z), Or.inr⟩
  have hr : ∀ z, M.edge (M.rot d) = M.edge (ι z) ↔ ι z = M.flip (M.rot d) := fun z => by
    rw [M.edge_eq_iff]
    exact ⟨fun h1 => h1.resolve_left (h.ne_right z), Or.inr⟩
  simp only [hd, hr]
  rw [M'.edge_eq_iff, M.edge_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · by_cases h1 : ι x = M.flip d
      · exact Or.inr ⟨Or.inl h1, Or.inr (h.flip_apply_flip x h1)⟩
      · by_cases h2 : ι x = M.flip (M.rot d)
        · exact Or.inr ⟨Or.inr h2, Or.inl (h.flip_apply_flip_rot x h2)⟩
        · exact Or.inl (Or.inr (h.flip_apply x h1 h2))
  · rintro ((h1 | h1) | ⟨h1 | h1, h2 | h2⟩)
    · exact Or.inl (h.injective h1)
    · by_cases h3 : ι x = M.flip d
      · rw [h3, M.flip_flip] at h1
        exact absurd h1 (h.ne_left y)
      · by_cases h4 : ι x = M.flip (M.rot d)
        · rw [h4, M.flip_flip] at h1
          exact absurd h1 (h.ne_right y)
        · exact Or.inr (h.injective (h1.trans (h.flip_apply x h3 h4).symm))
    · exact Or.inl (h.injective (h2.trans h1.symm))
    · exact Or.inr (h.injective (h2.trans (h.flip_apply_flip x h1).symm))
    · exact Or.inr (h.injective (h2.trans (h.flip_apply_flip_rot x h1).symm))
    · exact Or.inl (h.injective (h2.trans h1.symm))

/-- The inclusion of darts commutes with the inverse rotation. -/
theorem rot_symm_apply (h : M.IsVertexErasure M' ι d) (x : D') :
    ι (M'.rot.symm x) = M.rot.symm (ι x) := by
  rw [Equiv.eq_symm_apply, ← h.rot_apply, Equiv.apply_symm_apply]

/-- The walk around a face of the new map is the first-return map of the walk of the old
map: it passes over the erased vertex. -/
theorem faceStep_firstReturn (h : M.IsVertexErasure M' ι d) (x : D') :
    ∃ n : ℕ, ι ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip)^[n + 1] (ι x) ∧
      ∀ m < n, (M.rot⁻¹ * M.flip)^[m + 1] (ι x) ∉ Set.range ι := by
  have h0 : ι ((M'.rot⁻¹ * M'.flip) x) = M.rot.symm (ι (M'.flip x)) := h.rot_symm_apply _
  have hs : M.rot.symm d = M.rot d := by
    rw [Equiv.symm_apply_eq, h.rot_rot]
  by_cases h1 : ι x = M.flip d
  · refine ⟨1, ?_, fun m hm hr => ?_⟩
    · rw [h0, h.flip_apply_flip x h1, h1]
      simp [M.flip_flip, hs]
    · obtain rfl : m = 0 := by omega
      obtain ⟨z, hz⟩ := hr
      rw [h1] at hz
      refine h.ne_right z (hz.trans ?_)
      simp [M.flip_flip, hs]
  · by_cases h2 : ι x = M.flip (M.rot d)
    · refine ⟨1, ?_, fun m hm hr => ?_⟩
      · rw [h0, h.flip_apply_flip_rot x h2, h2]
        simp [M.flip_flip]
      · obtain rfl : m = 0 := by omega
        obtain ⟨z, hz⟩ := hr
        rw [h2] at hz
        refine h.ne_left z (hz.trans ?_)
        simp [M.flip_flip]
    · refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
      rw [h0, h.flip_apply x h1 h2]
      simp

/-- Erasing a vertex keeps the faces: two darts of the new map lie on one face exactly when
they do in the old map. -/
theorem face_eq_iff (h : M.IsVertexErasure M' ι d) (x y : D') :
    M'.face x = M'.face y ↔ M.face (ι x) = M.face (ι y) := by
  rw [M'.face_eq_iff, M.face_eq_iff]
  exact sameCycle_iff_of_firstReturn _ _ ι h.injective h.faceStep_firstReturn x y

/-- The vertices of the new map as vertices of the old map: the vertex of a dart of the new
map is sent to its vertex in the old map. -/
noncomputable def vertMap (_h : M.IsVertexErasure M' ι d) (v : V') : V :=
  M.vert (ι (Function.surjInv M'.vert_surjective v))

/-- The map of vertices sends the vertex of a dart to the vertex of its image. -/
theorem vertMap_vert (h : M.IsVertexErasure M' ι d) (x : D') :
    h.vertMap (M'.vert x) = M.vert (ι x) :=
  (h.vert_eq_iff _ _).1 (Function.surjInv_eq M'.vert_surjective _)

/-- Distinct vertices stay distinct in the map before a vertex is erased. -/
theorem vertMap_injective (h : M.IsVertexErasure M' ι d) : Function.Injective h.vertMap := by
  intro v w hvw
  have h1 := (h.vert_eq_iff _ _).2 hvw
  rwa [Function.surjInv_eq M'.vert_surjective, Function.surjInv_eq M'.vert_surjective] at h1

/-- The vertices of the new map are the vertices of the old map other than the erased one. -/
theorem range_vertMap (h : M.IsVertexErasure M' ι d) : Set.range h.vertMap = {M.vert d}ᶜ := by
  ext v
  constructor
  · rintro ⟨v', rfl⟩ hv
    obtain ⟨x, rfl⟩ := M'.vert_surjective v'
    rw [h.vertMap_vert] at hv
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff _ _).1 (Eq.symm hv)).exists_nat_pow_eq
    have h6 : ∀ n : ℕ, (M.rot ^ n) d = d ∨ (M.rot ^ n) d = M.rot d := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with ih | ih
        · rw [ih]; exact Or.inr rfl
        · rw [ih, h.rot_rot]; exact Or.inl rfl
    rcases h6 n with h7 | h7
    · exact h.ne_left x (hn.symm.trans h7)
    · exact h.ne_right x (hn.symm.trans h7)
  · intro hv
    obtain ⟨y, rfl⟩ := M.vert_surjective v
    have h1 : y ≠ d := fun h1 => hv (by rw [h1]; rfl)
    have h2 : y ≠ M.rot d := fun h2 => hv (by rw [h2, M.vert_rot_eq]; rfl)
    obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
    exact ⟨M'.vert x, h.vertMap_vert x⟩

/-- Erasing a vertex lowers the number of vertices by one. -/
theorem card_vert (h : M.IsVertexErasure M' ι d) : Nat.card V' + 1 = Nat.card V := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  rw [← Nat.card_range_of_injective h.vertMap_injective, h.range_vertMap]
  have h1 := Set.ncard_add_ncard_compl ({M.vert d} : Set V)
  rw [Set.ncard_singleton] at h1
  rw [Nat.card_coe_set_eq]
  omega

/-- Every edge of the old map has an end that is a dart of the new map. -/
theorem exists_edge_eq (h : M.IsVertexErasure M' ι d) (e : E) : ∃ x, M.edge (ι x) = e := by
  obtain ⟨y, rfl⟩ := M.edge_surjective e
  by_cases h1 : y = d
  · obtain ⟨x, hx⟩ := h.exists_eq_flip
    exact ⟨x, by rw [hx, h1, M.edge_flip_eq]⟩
  · by_cases h2 : y = M.rot d
    · obtain ⟨x, hx⟩ := h.exists_eq_flip_rot
      exact ⟨x, by rw [hx, h2, M.edge_flip_eq]⟩
    · obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
      exact ⟨x, rfl⟩

/-- The edges of the old map as edges of the new map: the edge of a dart of the new map, in
the old map, is sent to its edge in the new map, and the two edges at the erased vertex are
sent to one edge. -/
noncomputable def edgeMap (h : M.IsVertexErasure M' ι d) (e : E) : E' :=
  M'.edge (h.exists_edge_eq e).choose

/-- The map of edges sends the edge of a kept dart to its edge after the erasure. -/
theorem edgeMap_edge (h : M.IsVertexErasure M' ι d) (x : D') :
    h.edgeMap (M.edge (ι x)) = M'.edge x :=
  (h.edge_eq_iff _ _).2 (Or.inl (h.exists_edge_eq (M.edge (ι x))).choose_spec)

/-- Two edges of the old map become one edge of the new map exactly when they are equal or
they are the two edges at the erased vertex. -/
theorem edgeMap_eq_iff (h : M.IsVertexErasure M' ι d) (e e' : E) :
    h.edgeMap e = h.edgeMap e' ↔ e = e' ∨
      ((M.edge d = e ∨ M.edge (M.rot d) = e) ∧ (M.edge d = e' ∨ M.edge (M.rot d) = e')) := by
  obtain ⟨x, rfl⟩ := h.exists_edge_eq e
  obtain ⟨y, rfl⟩ := h.exists_edge_eq e'
  rw [h.edgeMap_edge, h.edgeMap_edge, h.edge_eq_iff]

/-- Every edge after a vertex erasure comes from an edge before it. -/
theorem edgeMap_surjective (h : M.IsVertexErasure M' ι d) : Function.Surjective h.edgeMap := by
  intro e
  obtain ⟨x, rfl⟩ := M'.edge_surjective e
  exact ⟨_, h.edgeMap_edge x⟩

/-- The two darts at the erased vertex are ends of two different edges. -/
theorem edge_ne (h : M.IsVertexErasure M' ι d) : M.edge d ≠ M.edge (M.rot d) := fun h1 => by
  rcases (M.edge_eq_iff _ _).1 h1 with h2 | h2
  · exact h.rot_ne h2
  · exact h.rot_ne_flip h2

/-- Erasing a vertex lowers the number of edges by one. -/
theorem card_edge (h : M.IsVertexErasure M' ι d) : Nat.card E' + 1 = Nat.card E := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have hbij : Function.Bijective
      (fun e : ({M.edge (M.rot d)}ᶜ : Set E) => h.edgeMap e.1) := by
    constructor
    · rintro ⟨e, he⟩ ⟨e', he'⟩ hee'
      rcases (h.edgeMap_eq_iff e e').1 hee' with h1 | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exact Subtype.ext ((h1.resolve_right fun h3 => he h3.symm).symm.trans
          (h2.resolve_right fun h3 => he' h3.symm))
    · intro e
      obtain ⟨e', rfl⟩ := h.edgeMap_surjective e
      by_cases he : e' = M.edge (M.rot d)
      · refine ⟨⟨M.edge d, h.edge_ne⟩, ?_⟩
        exact (h.edgeMap_eq_iff _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr he.symm⟩)
      · exact ⟨⟨e', he⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij]
  have h1 := Set.ncard_add_ncard_compl ({M.edge (M.rot d)} : Set E)
  rw [Set.ncard_singleton] at h1
  rw [Nat.card_coe_set_eq]
  omega

/-- Every face of the old map has a dart that is a dart of the new map. -/
theorem exists_face_eq (h : M.IsVertexErasure M' ι d) (f : F) : ∃ x, M.face (ι x) = f := by
  have hs : M.rot.symm d = M.rot d := by
    rw [Equiv.symm_apply_eq, h.rot_rot]
  have hstep : ∀ y, M.face (M.rot.symm (M.flip y)) = M.face y := fun y =>
    ((M.face_eq_iff y (M.rot.symm (M.flip y))).2 ⟨1, by simp⟩).symm
  obtain ⟨y, rfl⟩ := M.face_surjective f
  by_cases h1 : y = d
  · have h3 : M.rot.symm (M.flip d) ≠ d := fun h3 => by
      rw [Equiv.symm_apply_eq] at h3
      exact h.rot_ne_flip h3.symm
    have h4 : M.rot.symm (M.flip d) ≠ M.rot d := fun h4 => by
      rw [Equiv.symm_apply_eq, h.rot_rot] at h4
      exact M.flip_ne d h4
    obtain ⟨x, hx⟩ := h.exists_eq h3 h4
    exact ⟨x, by rw [hx, hstep, h1]⟩
  · by_cases h2 : y = M.rot d
    · have h3 : M.rot.symm (M.flip (M.rot d)) ≠ d := fun h3 => by
        rw [Equiv.symm_apply_eq] at h3
        exact M.flip_ne _ h3
      have h4 : M.rot.symm (M.flip (M.rot d)) ≠ M.rot d := fun h4 => by
        rw [Equiv.symm_apply_eq, h.rot_rot] at h4
        exact h.flip_rot_ne h4
      obtain ⟨x, hx⟩ := h.exists_eq h3 h4
      exact ⟨x, by rw [hx, hstep, h2]⟩
    · obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
      exact ⟨x, rfl⟩

/-- The faces of the new map are the faces of the old map: the face of a dart of the new map
is sent to its face in the old map. -/
noncomputable def faceEquiv (h : M.IsVertexErasure M' ι d) : F' ≃ F :=
  Equiv.ofBijective (fun f => M.face (ι (Function.surjInv M'.face_surjective f))) <| by
    constructor
    · intro v w hvw
      have h1 := (h.face_eq_iff _ _).2 hvw
      rwa [Function.surjInv_eq M'.face_surjective, Function.surjInv_eq M'.face_surjective] at h1
    · intro f
      obtain ⟨x, hx⟩ := h.exists_face_eq f
      refine ⟨M'.face x, ?_⟩
      rw [← hx]
      exact (h.face_eq_iff _ _).1 (Function.surjInv_eq M'.face_surjective _)

/-- The bijection of faces sends the face of a dart to the face of its image. -/
theorem faceEquiv_face (h : M.IsVertexErasure M' ι d) (x : D') :
    h.faceEquiv (M'.face x) = M.face (ι x) :=
  (h.face_eq_iff _ _).1 (Function.surjInv_eq M'.face_surjective _)

/-- Erasing a vertex keeps the number of faces. -/
theorem card_face (h : M.IsVertexErasure M' ι d) : Nat.card F' = Nat.card F :=
  Nat.card_congr h.faceEquiv

/-- Erasing a vertex keeps the Euler characteristic. -/
theorem card_sub_card_add_card (h : M.IsVertexErasure M' ι d) :
    (Nat.card V' : ℤ) - Nat.card E' + Nat.card F' = Nat.card V - Nat.card E + Nat.card F := by
  rw [h.card_face, ← h.card_edge, ← h.card_vert]
  push_cast
  ring


/-- The map after erasing a vertex is unique: two maps on the same darts that are both the old
map with the vertex of `d` erased have the same `rot`. -/
theorem rot_eq {V'' E'' F'' : Type u} {M'' : CombinatorialMapB D' V'' E'' F''}
    (h : M.IsVertexErasure M' ι d) (h' : M.IsVertexErasure M'' ι d) : M'.rot = M''.rot :=
  Equiv.ext fun x => h.injective ((h.rot_apply x).trans (h'.rot_apply x).symm)

/-- The map after erasing a vertex is unique: two maps on the same darts that are both the old
map with the vertex of `d` erased have the same `flip`. -/
theorem flip_eq {V'' E'' F'' : Type u} {M'' : CombinatorialMapB D' V'' E'' F''}
    (h : M.IsVertexErasure M' ι d) (h' : M.IsVertexErasure M'' ι d) : M'.flip = M''.flip := by
  refine Equiv.ext fun x => h.injective ?_
  by_cases h1 : ι x = M.flip d
  · rw [h.flip_apply_flip x h1, h'.flip_apply_flip x h1]
  · by_cases h2 : ι x = M.flip (M.rot d)
    · rw [h.flip_apply_flip_rot x h2, h'.flip_apply_flip_rot x h2]
    · rw [h.flip_apply x h1 h2, h'.flip_apply x h1 h2]

end IsVertexErasure

end CombinatorialMapB
