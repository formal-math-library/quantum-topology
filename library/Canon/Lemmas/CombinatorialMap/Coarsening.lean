import Canon.Lemmas.CombinatorialMap.FaceSetInvariance
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.CombinatorialMap.Renaming
import Canon.Lemmas.StringNet.Mirror

/-!
# Several edges erased at once

A combinatorial map is a coarsening of another one when it is obtained by erasing some edges of the
latter. Erased edges are regular and have two faces, and no two of them lie at one face.

## Main definitions

* `CombinatorialMapB.IsCoarsening`: the relation between the two maps.

## Main results

* `CombinatorialMapB.IsCoarsening.mirror`: a coarsening seen from the other side.
* `CombinatorialMapB.IsCoarsening.exists_isEdgeErasure`: one of the edges can be erased first.
* `CombinatorialMapB.IsCoarsening.map_iterate_faceStep`,
  `CombinatorialMapB.IsCoarsening.map_iterate_faceStep_joined`: the boundary walks of the faces.
* `CombinatorialMapB.IsCoarsening.face_eq_iff`: the sides of one face.
* `CombinatorialMapB.IsEdgeErasure.hasGenus_iff`: the erasure of an edge keeps the surface.
-/

universe u

namespace CombinatorialMapB

open Function StringNet

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}

namespace IsEdgeErasure

variable {d : D} (h : M.IsEdgeErasure M' ι d)
include h

/-- The erasure of an edge keeps the genus. -/
theorem hasGenus_iff (g : ℕ) : M'.HasGenus g ↔ M.HasGenus g := by
  obtain ⟨σ, hσ⟩ := h.exists_componentEquiv
  have h1 := connected_iff_of_component M M' ι σ hσ
  simp only [HasGenus, ← and_assoc, h1, h.card_sub_card_add_card]

end IsEdgeErasure

/-- The map `M'` is the map `M` with some edges erased: regular edges with two faces, no two of them
at one face. The darts of `M'` are the other darts of `M`, by `ι`. -/
structure IsCoarsening (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F')
    (ι : D' → D) : Prop where
  injective : Injective ι
  flip_apply : ∀ x, ι (M'.flip x) = M.flip (ι x)
  rot_apply : ∀ x, M.rot (ι x) ∈ Set.range ι → ι (M'.rot x) = M.rot (ι x)
  rot_apply_of_notMem : ∀ x, M.rot (ι x) ∉ Set.range ι → ι (M'.rot x) = M.rot (M.rot (ι x))
  vert_ne : ∀ y ∉ Set.range ι, M.vert y ≠ M.vert (M.flip y)
  face_injOn : Set.InjOn M.face (Set.range ι)ᶜ

/-- The erasure of one edge. -/
theorem IsEdgeErasure.isCoarsening {d : D} (h : M.IsEdgeErasure M' ι d) :
    M.IsCoarsening M' ι where
  injective := h.injective
  flip_apply := h.flip_apply
  rot_apply x hx := by
    obtain ⟨n | n, hn, hm⟩ := h.rot_apply x
    · exact hn
    · obtain ⟨z, hz⟩ := hx
      exact ((hm 0 n.succ_pos).elim (fun e => h.ne_left z (hz.trans e))
        fun e => h.ne_right z (hz.trans e)).elim
  rot_apply_of_notMem x hx := by
    have h₁ : ∀ y, (y = d ∨ y = M.flip d) → ¬(M.rot y = d ∨ M.rot y = M.flip d) := by
      have h₂ : ∀ y, M.rot y = y → M.face y = M.face (M.flip y) := fun y hy => by
        rw [M.face_flip_eq, M.rot.symm_apply_eq.2 hy.symm]
      rintro y (rfl | rfl) (e | e)
      · exact h.face_ne (h₂ _ e)
      · exact h.vert_ne (by rw [← e, M.vert_rot_eq])
      · exact h.vert_ne (by rw [← M.vert_rot_eq (M.flip d), e])
      · exact h.face_ne (by rw [h₂ _ e, M.flip_flip])
    obtain ⟨_ | _ | n, hn, hm⟩ := h.rot_apply x
    · exact absurd ⟨_, hn⟩ hx
    · exact hn
    · exact absurd (hm 1 (by omega)) (h₁ _ (hm 0 (by omega)))
  vert_ne y hy := by
    obtain rfl | rfl := h.mem_of_notMem_range hy
    · exact h.vert_ne
    · rw [M.flip_flip]
      exact h.vert_ne.symm
  face_injOn y hy z hz e := by
    obtain rfl | rfl := h.mem_of_notMem_range hy <;> obtain rfl | rfl := h.mem_of_notMem_range hz
    exacts [rfl, absurd e h.face_ne, absurd e h.face_ne.symm, rfl]

namespace IsCoarsening

variable (h : M.IsCoarsening M' ι)
include h

/-- Both ends of an erased edge are erased. -/
theorem flip_notMem {y : D} (hy : y ∉ Set.range ι) : M.flip y ∉ Set.range ι := by
  rintro ⟨x, hx⟩
  exact hy ⟨M'.flip x, by rw [h.flip_apply, hx, M.flip_flip]⟩

/-- An erased edge has two faces. -/
theorem face_ne {y : D} (hy : y ∉ Set.range ι) : M.face y ≠ M.face (M.flip y) := fun e =>
  M.flip_ne y (h.face_injOn hy (h.flip_notMem hy) e).symm

/-- No two erased edges follow each other at a vertex. -/
theorem rot_mem {y : D} (hy : y ∉ Set.range ι) : M.rot y ∈ Set.range ι := by
  by_contra hr
  have e := h.face_injOn (h.flip_notMem hr) hy (by
    rw [M.face_flip_eq, M.rot.symm_apply_apply])
  refine h.vert_ne y hy ?_
  rw [← e, M.flip_flip, M.vert_rot_eq, e]

/-- A coarsening seen from the other side. -/
theorem mirror : M.mirror.IsCoarsening M'.mirror ι where
  injective := h.injective
  flip_apply := h.flip_apply
  rot_apply x hx := by
    change M.rot.symm (ι x) ∈ Set.range ι at hx
    change ι (M'.rot.symm x) = M.rot.symm (ι x)
    obtain ⟨z, rfl⟩ := M'.rot.surjective x
    by_cases hz : M.rot (ι z) ∈ Set.range ι
    · rw [h.rot_apply z hz, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rw [h.rot_apply_of_notMem z hz, Equiv.symm_apply_apply] at hx
      exact absurd hx hz
  rot_apply_of_notMem x hx := by
    change M.rot.symm (ι x) ∉ Set.range ι at hx
    change ι (M'.rot.symm x) = M.rot.symm (M.rot.symm (ι x))
    obtain ⟨z, rfl⟩ := M'.rot.surjective x
    by_cases hz : M.rot (ι z) ∈ Set.range ι
    · rw [h.rot_apply z hz, Equiv.symm_apply_apply] at hx
      exact absurd ⟨z, rfl⟩ hx
    · rw [h.rot_apply_of_notMem z hz, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
  vert_ne := h.vert_ne
  face_injOn y hy z hz e := M.flip.injective (h.face_injOn (h.flip_notMem hy) (h.flip_notMem hz) e)

/-- When no edge is erased the two maps are isomorphic. -/
theorem isRenaming (hι : Surjective ι) : M.IsRenaming M' ι where
  bijective := ⟨h.injective, hι⟩
  flip_apply := h.flip_apply
  rot_apply x := h.rot_apply x (hι _)

/-- One of the edges can be erased first. -/
theorem exists_isEdgeErasure {d : D} (hd : d ∉ Set.range ι) :
    ∃ (D₁ V₁ E₁ F₁ : Type u) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (κ : D₁ → D)
      (ι₁ : D' → D₁), M.IsEdgeErasure M₁ κ d ∧ M₁.IsCoarsening M' ι₁ ∧ (∀ x, κ (ι₁ x) = ι x) ∧
        Nat.card D₁ < Nat.card D := by
  have hd' := h.flip_notMem hd
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, κ, hκ⟩ := M.exists_isEdgeErasure (h.vert_ne d hd) (h.face_ne hd)
  have hι : ∀ x, ∃ y, κ y = ι x := fun x =>
    hκ.exists_eq (fun e => hd ⟨x, e⟩) fun e => hd' ⟨x, e⟩
  choose ι₁ hι₁ using hι
  have hmem : ∀ y, κ y ∈ Set.range ι ↔ y ∈ Set.range ι₁ := fun y => by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hκ.injective ((hι₁ x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hι₁ x).symm⟩
  have hmem' : ∀ y, y ∈ Set.range ι → y ∈ Set.range κ := fun y ⟨x, hx⟩ => ⟨ι₁ x, (hι₁ x).trans hx⟩
  have hκ' := hκ.isCoarsening
  refine ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, κ, ι₁, hκ, ⟨fun x y e => h.injective ?_, fun x =>
    hκ.injective ?_, fun x hx => hκ.injective ?_, fun x hx => hκ.injective ?_, fun y hy e => ?_,
    fun y hy z hz e => ?_⟩, hι₁, ?_⟩
  · rw [← hι₁, ← hι₁, e]
  · rw [hι₁, h.flip_apply, hκ.flip_apply, hι₁]
  · rw [hι₁]
    by_cases e : M.rot (ι x) ∈ Set.range κ
    · have h' := hκ'.rot_apply (ι₁ x) (by rwa [hι₁])
      rw [← hmem, h', hι₁] at hx
      rw [h', hι₁, h.rot_apply x hx]
    · rw [h.rot_apply_of_notMem x (mt (hmem' _) e), hκ'.rot_apply_of_notMem _ (by rwa [hι₁]), hι₁]
  · rw [hι₁]
    by_cases e : M.rot (ι x) ∈ Set.range κ
    · have h' := hκ'.rot_apply (ι₁ x) (by rwa [hι₁])
      rw [hι₁] at h'
      rw [← hmem, h'] at hx
      rw [h.rot_apply_of_notMem x hx, hκ'.rot_apply (M₁.rot (ι₁ x)) (by
        rw [h']
        exact hmem' _ (h.rot_mem hx)), h']
    · refine absurd ?_ hx
      rw [← hmem, hκ'.rot_apply_of_notMem _ (by rwa [hι₁]), hι₁,
        ← h.rot_apply_of_notMem x (mt (hmem' _) e)]
      exact ⟨_, rfl⟩
  · exact h.vert_ne _ (mt (hmem y).1 hy) (by rw [← hκ.flip_apply, ← hκ.vert_eq_iff, e])
  · have hy' := mt (hmem y).1 hy
    have hz' := mt (hmem z).1 hz
    rcases (hκ.face_eq_iff y z).1 e with e | ⟨e | e, -⟩
    · exact hκ.injective (h.face_injOn hy' hz' e)
    · exact absurd (h.face_injOn hd hy' e).symm (hκ.ne_left y)
    · exact absurd (h.face_injOn hd' hy' e).symm (hκ.ne_right y)
  · rw [← Nat.card_range_of_injective hκ.injective, Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h' => by
      obtain ⟨y, hy⟩ := h' (Set.mem_univ d)
      exact hκ.ne_left y hy⟩

/-- The boundary walk passes from a side to the next one that is not erased. -/
theorem faceStep_apply {x : D'} (hx : (M.rot⁻¹ * M.flip) (ι x) ∈ Set.range ι) :
    ι ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip) (ι x) := by
  change M.rot.symm (M.flip (ι x)) ∈ Set.range ι at hx
  rw [← h.flip_apply] at hx
  exact (h.mirror.rot_apply (M'.flip x) hx).trans (congrArg M.rot.symm (h.flip_apply x))

/-- At an erased side the boundary walk passes to the other face of the edge. -/
theorem faceStep_apply_of_notMem {x : D'} (hx : (M.rot⁻¹ * M.flip) (ι x) ∉ Set.range ι) :
    ι ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip) (M.flip ((M.rot⁻¹ * M.flip) (ι x))) := by
  change M.rot.symm (M.flip (ι x)) ∉ Set.range ι at hx
  change ι (M'.rot.symm (M'.flip x)) = M.rot.symm (M.flip (M.flip (M.rot.symm (M.flip (ι x)))))
  rw [← h.flip_apply] at hx ⊢
  rw [M.flip_flip]
  exact h.mirror.rot_apply_of_notMem (M'.flip x) hx

/-- The boundary walk of a face without erased sides. -/
theorem map_iterate_faceStep {x : D'} (hx : ∀ y ∉ Set.range ι, M.face y ≠ M.face (ι x)) :
    (List.iterate (M'.rot⁻¹ * M'.flip) x (minimalPeriod (M'.rot⁻¹ * M'.flip) x)).map ι =
      List.iterate (M.rot⁻¹ * M.flip) (ι x) (minimalPeriod (M.rot⁻¹ * M.flip) (ι x)) := by
  have hk : ∀ k : ℕ, ι ((M'.rot⁻¹ * M'.flip)^[k] x) = (M.rot⁻¹ * M.flip)^[k] (ι x) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih, h.faceStep_apply]
      by_contra hy
      refine hx _ hy ?_
      rw [ih, M.face_eq_iff]
      exact Equiv.Perm.SameCycle.symm ⟨(k + 1 : ℕ), by
        rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, iterate_succ_apply']⟩
  have hp : minimalPeriod (M'.rot⁻¹ * M'.flip) x = minimalPeriod (M.rot⁻¹ * M.flip) (ι x) :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, ← hk, h.injective.eq_iff]
  rw [hp, ← List.range_map_iterate, ← List.range_map_iterate, List.map_map]
  exact List.map_congr_left fun k _ => hk k

/-- The boundary walk of a face that is made of two faces: the other sides of the one, then those of
the other one. -/
theorem map_iterate_faceStep_joined {y : D} (hy : y ∉ Set.range ι) {x : D'}
    (hx : ι x = (M.rot⁻¹ * M.flip) y) :
    (List.iterate (M'.rot⁻¹ * M'.flip) x (minimalPeriod (M'.rot⁻¹ * M'.flip) x)).map ι =
      (List.iterate (M.rot⁻¹ * M.flip) y (minimalPeriod (M.rot⁻¹ * M.flip) y)).tail ++
        (List.iterate (M.rot⁻¹ * M.flip) (M.flip y)
          (minimalPeriod (M.rot⁻¹ * M.flip) (M.flip y))).tail := by
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, κ, ι₁, hκ, h₁, hι₁, -⟩ := h.exists_isEdgeErasure hy
  rw [← hκ.map_iterate_faceStep (ι₁ x) ((hι₁ x).trans hx), ← h₁.map_iterate_faceStep, List.map_map]
  · exact List.map_congr_left fun z _ => (hι₁ z).symm
  · intro z hz e
    have hz' : κ z ∉ Set.range ι := by
      rintro ⟨t, ht⟩
      exact hz ⟨t, hκ.injective ((hι₁ t).trans ht)⟩
    have hf : M.face (ι x) = M.face y := by
      rw [hx, M.face_eq_iff]
      exact Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩
    rcases (hκ.face_eq_iff z (ι₁ x)).1 e with e | ⟨e | e, -⟩
    · rw [hι₁, hf] at e
      exact hκ.ne_left z (h.face_injOn hz' hy e)
    · exact hκ.ne_left z (h.face_injOn hy hz' e).symm
    · exact hκ.ne_right z (h.face_injOn (h.flip_notMem hy) hz' e).symm

/-- The sides of a face that is made of two faces. -/
theorem face_eq_iff_of_notMem {y : D} (hy : y ∉ Set.range ι) {x : D'}
    (hx : ι x = (M.rot⁻¹ * M.flip) y) (z : D') :
    M'.face z = M'.face x ↔ M.face (ι z) = M.face y ∨ M.face (ι z) = M.face (M.flip y) := by
  have hz {y : D} (hy : y ∉ Set.range ι) : ι z ∈ (walk M y).tail ↔ M.face (ι z) = M.face y := by
    rw [← mem_walk_iff M y, walk, iterate_eq_cons_tail _ _ (walk_period_pos M y), List.tail_cons,
      List.mem_cons, or_iff_right fun e => hy ⟨z, e⟩]
  rw [← mem_walk_iff M' x, ← List.mem_map_of_injective h.injective, ← hz hy,
    ← hz (h.flip_notMem hy), ← List.mem_append]
  exact iff_of_eq (congrArg (ι z ∈ ·) (h.map_iterate_faceStep_joined hy hx))

/-- Two sides have one face when they had one, or two faces at an erased edge. -/
theorem face_eq_iff (x y : D') : M'.face x = M'.face y ↔ M.face (ι x) = M.face (ι y) ∨
    ∃ z ∉ Set.range ι, M.face z = M.face (ι x) ∧ M.face (M.flip z) = M.face (ι y) := by
  by_cases hx : ∃ z ∉ Set.range ι, M.face z = M.face (ι y)
  · obtain ⟨z, hz, hzy⟩ := hx
    obtain ⟨x₀, hx₀⟩ := h.mirror.rot_mem (h.flip_notMem hz)
    have h₀ := h.face_eq_iff_of_notMem hz hx₀
    rw [(h₀ y).2 (.inl hzy.symm), h₀, hzy]
    refine or_congr_right ⟨fun e => ⟨M.flip z, h.flip_notMem hz, e.symm, by
      rw [M.flip_flip, hzy]⟩, fun ⟨w, hw, e, e'⟩ => ?_⟩
    rw [← e, ← h.face_injOn (h.flip_notMem hw) hz (e'.trans hzy.symm), M.flip_flip]
  · push Not at hx
    have hx' : ¬ ∃ z ∉ Set.range ι, M.face z = M.face (ι x) ∧ M.face (M.flip z) = M.face (ι y) :=
      fun ⟨z, hz, _, e⟩ => hx _ (h.flip_notMem hz) e
    rw [or_iff_left hx', ← mem_walk_iff M' y, ← List.mem_map_of_injective h.injective,
      ← mem_walk_iff M]
    exact iff_of_eq (congrArg (ι x ∈ ·) (h.map_iterate_faceStep hx))

end IsCoarsening

end CombinatorialMapB
