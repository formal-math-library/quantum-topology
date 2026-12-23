/-
A set of edges of a combinatorial map is cut by new vertices.
-/
import Canon.Lemmas.CombinatorialMap.Components
import Canon.Lemmas.CombinatorialMap.Subdivision

/-!
# New vertices on a set of edges

Every edge in a set of edges of a combinatorial map can be cut in two by a new vertex of valency
two. The new darts are named by the old darts along the cut edges: the new dart of `d` ends where
`d` starts.

## Main definitions

* `CombinatorialMapB.subdivide`: the map with the new vertices.

## Main results

* `CombinatorialMapB.subdivide_isSubdivision`: it is a subdivision.
* `CombinatorialMapB.HasGenus.subdivide`: it is drawn on the same surface.
* `CombinatorialMapB.IsSubdivision.isRenaming_subdivide`: every subdivision is obtained in this way.
-/

universe u

namespace CombinatorialMapB

open Equiv

variable {D V E F : Type u} [Finite D] (M : CombinatorialMapB D V E F) (T : Set E)

open Classical in
/-- The other end of an edge when the edges in `T` have a new vertex. -/
noncomputable def subdivideFlip : Perm (D ⊕ {d // M.edge d ∈ T}) :=
  Function.Involutive.toPerm
    (Sum.elim (fun d => if h : M.edge d ∈ T then Sum.inr ⟨d, h⟩ else Sum.inl (M.flip d))
      fun d => Sum.inl d.1) <| by
    rintro (d | d)
    · by_cases h : M.edge d ∈ T
      · simp [h]
      · simp [h, M.edge_flip_eq, M.flip_flip]
    · simp [d.2]

/-- The next dart at a vertex when the edges in `T` have a new vertex. -/
def subdivideRot : Perm (D ⊕ {d // M.edge d ∈ T}) :=
  Perm.sumCongr M.rot (M.flip.subtypePerm fun d => by rw [M.edge_flip_eq])

variable {M T}

/-- The new dart on a cut edge. -/
theorem subdivideFlip_inl_of_mem {d : D} (h : M.edge d ∈ T) :
    M.subdivideFlip T (Sum.inl d) = Sum.inr ⟨d, h⟩ :=
  dif_pos h

/-- The other edges stay the same. -/
theorem subdivideFlip_inl_of_notMem {d : D} (h : M.edge d ∉ T) :
    M.subdivideFlip T (Sum.inl d) = Sum.inl (M.flip d) :=
  dif_neg h

/-- A new dart ends where the old dart starts. -/
theorem subdivideFlip_inr (d : {d // M.edge d ∈ T}) :
    M.subdivideFlip T (Sum.inr d) = Sum.inl d.1 :=
  rfl

/-- The other new dart on the edge of a new dart of the old map. -/
def subdivideTurn (d : {d // M.edge d ∈ T}) : {d // M.edge d ∈ T} :=
  ⟨M.flip d.1, by rw [M.edge_flip_eq]; exact d.2⟩

/-- The next side after a side along a cut edge runs from the new vertex. -/
theorem subdivideStep_inl_of_mem {d : D} (h : M.edge d ∈ T) :
    ((M.subdivideRot T)⁻¹ * M.subdivideFlip T) (Sum.inl d) = Sum.inr (subdivideTurn ⟨d, h⟩) := by
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq, subdivideFlip_inl_of_mem h]
  exact congrArg Sum.inr (Subtype.ext (M.flip_flip d).symm)

/-- Along the other edges the steps stay the same. -/
theorem subdivideStep_inl_of_notMem {d : D} (h : M.edge d ∉ T) :
    ((M.subdivideRot T)⁻¹ * M.subdivideFlip T) (Sum.inl d) =
      Sum.inl ((M.rot⁻¹ * M.flip) d) := by
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq, subdivideFlip_inl_of_notMem h]
  exact congrArg Sum.inl (M.rot.apply_symm_apply _).symm

/-- The step from a new side. -/
theorem subdivideStep_inr (d : {d // M.edge d ∈ T}) :
    ((M.subdivideRot T)⁻¹ * M.subdivideFlip T) (Sum.inr d) =
      Sum.inl ((M.rot⁻¹ * M.flip) (M.flip d.1)) := by
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq, subdivideFlip_inr]
  refine congrArg Sum.inl ?_
  rw [Perm.mul_apply, M.flip_flip]
  exact (M.rot.apply_symm_apply _).symm

/-- Old sides lie on one face when they did before. -/
theorem sameCycle_subdivideStep_inl (d d' : D) :
    ((M.subdivideRot T)⁻¹ * M.subdivideFlip T).SameCycle (Sum.inl d) (Sum.inl d') ↔
      M.face d = M.face d' := by
  rw [M.face_eq_iff]
  refine (sameCycle_iff_of_firstReturn _ (M.rot⁻¹ * M.flip) Sum.inl Sum.inl_injective
    (fun d => ?_) d d').symm
  by_cases h : M.edge d ∈ T
  · refine ⟨1, ?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_one, subdivideStep_inl_of_mem h,
        subdivideStep_inr, subdivideTurn, M.flip_flip]
    · obtain rfl : m = 0 := by omega
      rw [Function.iterate_one, subdivideStep_inl_of_mem h]
      simp
  · exact ⟨0, (subdivideStep_inl_of_notMem h).symm, fun m hm => absurd hm m.not_lt_zero⟩

variable (M T)

open Classical in
/-- The map with a new vertex on every edge in `T`. Its vertices are the old ones and the cut
edges. -/
noncomputable def subdivide : CombinatorialMapB (D ⊕ {d // M.edge d ∈ T}) (V ⊕ T)
    ({e // e ∉ T} ⊕ {d // M.edge d ∈ T}) F where
  rot := M.subdivideRot T
  flip := M.subdivideFlip T
  vert := Sum.map M.vert fun d => ⟨M.edge d.1, d.2⟩
  edge := Sum.elim (fun d => if h : M.edge d ∈ T then Sum.inr ⟨d, h⟩ else Sum.inl ⟨M.edge d, h⟩)
    Sum.inr
  face := Sum.elim M.face fun d => M.face (M.flip d.1)
  flip_flip := Function.Involutive.toPerm_involutive _
  flip_ne := by
    rintro (d | d) h
    · by_cases hd : M.edge d ∈ T
      · rw [subdivideFlip_inl_of_mem hd] at h
        exact Sum.inr_ne_inl h
      · rw [subdivideFlip_inl_of_notMem hd] at h
        exact M.flip_ne d (Sum.inl_injective h)
    · exact Sum.inl_ne_inr h
  vert_surjective := by
    rintro (v | ⟨e, he⟩)
    · obtain ⟨d, rfl⟩ := M.vert_surjective v
      exact ⟨Sum.inl d, rfl⟩
    · obtain ⟨d, rfl⟩ := M.edge_surjective e
      exact ⟨Sum.inr ⟨d, he⟩, rfl⟩
  edge_surjective := by
    rintro (⟨e, he⟩ | d)
    · obtain ⟨d, rfl⟩ := M.edge_surjective e
      exact ⟨Sum.inl d, dif_neg he⟩
    · exact ⟨Sum.inr d, rfl⟩
  face_surjective f := by
    obtain ⟨d, rfl⟩ := M.face_surjective f
    exact ⟨Sum.inl d, rfl⟩
  vert_eq_iff := by
    rintro (d | d) (d' | d')
    · simp [subdivideRot, sameCycle_sumCongr, M.vert_eq_iff]
    · simp [subdivideRot, sameCycle_sumCongr]
    · simp [subdivideRot, sameCycle_sumCongr]
    · rw [subdivideRot, sameCycle_sumCongr, Sum.liftRel_inr_inr, sameCycle_iff_eq_or_eq_apply
        fun x => Subtype.ext (M.flip_flip x.1)]
      simp [Subtype.ext_iff, M.edge_eq_iff]
  edge_eq_iff := by
    rintro (d | d) (d' | d')
    · by_cases h : M.edge d ∈ T
      · by_cases h' : M.edge d' ∈ T
        · simp [h, h', subdivideFlip_inl_of_mem, eq_comm]
        · have h₁ : d' ≠ d := fun e => h' (e ▸ h)
          simp [h, h', subdivideFlip_inl_of_mem, h₁]
      · by_cases h' : M.edge d' ∈ T
        · have h₁ : d' ≠ d := fun e => h (e ▸ h')
          have h₂ : d' ≠ M.flip d := fun e => h (by rwa [e, M.edge_flip_eq] at h')
          simp [h, h', subdivideFlip_inl_of_notMem, h₁, h₂]
        · simp [h, h', subdivideFlip_inl_of_notMem, M.edge_eq_iff]
    · by_cases h : M.edge d ∈ T
      · simp [h, subdivideFlip_inl_of_mem, eq_comm]
      · simp [h, subdivideFlip_inl_of_notMem]
    · by_cases h : M.edge d' ∈ T
      · simp [h, subdivideFlip_inr, Subtype.ext_iff, eq_comm]
      · have h₁ : d' ≠ d.1 := fun e => h (e ▸ d.2)
        simp [h, subdivideFlip_inr, h₁]
    · simp [subdivideFlip_inr, eq_comm]
  face_eq_iff := by
    have key (d : {d // M.edge d ∈ T}) (z : D ⊕ {d // M.edge d ∈ T}) :
        ((M.subdivideRot T)⁻¹ * M.subdivideFlip T).SameCycle (Sum.inr d) z ↔
          ((M.subdivideRot T)⁻¹ * M.subdivideFlip T).SameCycle (Sum.inl (M.flip d.1)) z := by
      rw [← Perm.sameCycle_apply_left (x := Sum.inl (M.flip d.1)),
        subdivideStep_inl_of_mem (by rw [M.edge_flip_eq]; exact d.2)]
      simp [subdivideTurn, M.flip_flip]
    rintro (d | d) (d' | d')
    · exact (sameCycle_subdivideStep_inl d d').symm
    · rw [Perm.sameCycle_comm, key, Perm.sameCycle_comm]
      exact (sameCycle_subdivideStep_inl _ _).symm
    · rw [key]
      exact (sameCycle_subdivideStep_inl _ _).symm
    · rw [key, Perm.sameCycle_comm, key, Perm.sameCycle_comm]
      exact (sameCycle_subdivideStep_inl _ _).symm

/-- The map with new vertices is a subdivision. -/
theorem subdivide_isSubdivision : (M.subdivide T).IsSubdivision M Sum.inl where
  injective := Sum.inl_injective
  rot_apply _ := rfl
  rot_rot := by
    rintro (d | d) h
    · exact absurd ⟨d, rfl⟩ h
    · exact congrArg Sum.inr (Subtype.ext (M.flip_flip d.1))
  rot_ne := by
    rintro (d | d) h
    · exact absurd ⟨d, rfl⟩ h
    · exact fun e => M.flip_ne d.1 (congrArg Subtype.val (Sum.inr_injective e))
  flip_mem := by
    rintro (d | d) h
    · exact absurd ⟨d, rfl⟩ h
    · exact ⟨d.1, rfl⟩
  flip_apply d h := by
    by_cases hd : M.edge d ∈ T
    · obtain ⟨x, hx⟩ := h
      exact absurd (hx.trans (subdivideFlip_inl_of_mem hd)) Sum.inl_ne_inr
    · exact (subdivideFlip_inl_of_notMem hd).symm
  flip_apply_of_notMem d h := by
    by_cases hd : M.edge d ∈ T
    · exact (congrArg (fun z => M.subdivideFlip T (M.subdivideRot T z))
        (subdivideFlip_inl_of_mem hd)).symm
    · exact absurd ⟨_, (subdivideFlip_inl_of_notMem hd).symm⟩ h

/-- Every edge in `T` has two darts. -/
theorem card_edge_mem : Nat.card {d // M.edge d ∈ T} = 2 * Nat.card T := by
  let s : E → D := Function.surjInv M.edge_surjective
  have hs (e : E) : M.edge (s e) = e := Function.surjInv_eq M.edge_surjective e
  let f : Bool × T → {d // M.edge d ∈ T} := fun z =>
    ⟨bif z.1 then M.flip (s z.2) else s z.2, by
      obtain ⟨b, e, he⟩ := z
      cases b
      · simpa [hs] using he
      · simpa [hs, M.edge_flip_eq] using he⟩
  have hf (z : Bool × T) : M.edge (f z).1 = z.2.1 := by
    obtain ⟨b, e, he⟩ := z
    cases b
    · exact hs e
    · exact (M.edge_flip_eq _).trans (hs e)
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩), Nat.card_prod]
  · simp
  · rintro ⟨b, e⟩ ⟨b', e'⟩ h
    obtain rfl : e = e' := Subtype.ext ((hf (b, e)).symm.trans ((congrArg _ (congrArg _ h)).trans
      (hf (b', e'))))
    have h' : (f (b, e)).1 = (f (b', e)).1 := congrArg _ h
    cases b <;> cases b'
    · rfl
    · exact absurd h'.symm (M.flip_ne _)
    · exact absurd h' (M.flip_ne _)
    · rfl
  · rintro ⟨d, hd⟩
    rcases (M.edge_eq_iff _ _).1 (hs (M.edge d)) with h | h
    · exact ⟨(false, ⟨M.edge d, hd⟩), Subtype.ext h.symm⟩
    · exact ⟨(true, ⟨M.edge d, hd⟩), Subtype.ext h.symm⟩

/-- New vertices on edges keep the genus. -/
theorem HasGenus.subdivide {g : ℕ} (h : M.HasGenus g) : (M.subdivide T).HasGenus g := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have hf (x : D) : (M.subdivide T).component (Sum.inl (M.flip x)) =
      (M.subdivide T).component (Sum.inl x) := by
    by_cases hx : M.edge x ∈ T
    · have h₁ : (Sum.inl (M.flip x) : D ⊕ {d // M.edge d ∈ T}) =
          (M.subdivide T).flip ((M.subdivide T).rot ((M.subdivide T).flip (Sum.inl x))) :=
        (congrArg (fun z => M.subdivideFlip T (M.subdivideRot T z))
          (subdivideFlip_inl_of_mem hx)).symm
      rw [h₁, component_flip, component_rot, component_flip]
    · have h₁ : Sum.inl (M.flip x) = (M.subdivide T).flip (Sum.inl x) :=
        (subdivideFlip_inl_of_notMem hx).symm
      rw [h₁, component_flip]
  have key : ∃ σ : M.Component ≃ (M.subdivide T).Component,
      ∀ x, σ (M.component x) = (M.subdivide T).component (Sum.inl x) := by
    refine exists_componentEquiv (fun x => component_rot (M.subdivide T) (Sum.inl x)) hf
      (Sum.elim M.component fun d => M.component d.1) (fun z => ?_) (fun z => ?_) (fun _ => rfl)
      fun z => ?_
    · rcases z with d | d
      · exact M.component_rot d
      · exact M.component_flip d.1
    · rcases z with d | d
      · by_cases hd : M.edge d ∈ T
        · exact congrArg (Sum.elim M.component fun d => M.component d.1)
            (subdivideFlip_inl_of_mem hd)
        · exact (congrArg (Sum.elim M.component fun d => M.component d.1)
            (subdivideFlip_inl_of_notMem hd)).trans (M.component_flip d)
      · rfl
    · rcases z with d | d
      · exact ⟨d, rfl⟩
      · exact ⟨d.1, component_flip (M.subdivide T) (Sum.inr d)⟩
  obtain ⟨σ, hσ⟩ := key
  obtain ⟨h₀, h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := (connected_iff_of_component _ _ _ σ hσ).2 ⟨h₀, h₁⟩
  refine ⟨h₃, h₄, ?_⟩
  have h₅ : Nat.card T + Nat.card {e // e ∉ T} = Nat.card E :=
    Set.ncard_add_ncard_compl T
  rw [Nat.card_sum, Nat.card_sum, card_edge_mem, ← h₂, ← h₅]
  push_cast
  ring

section

variable {D' V' E' F' : Type u} [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D → D'}

/-- The erasure of a vertex leaves a map of which the given one is a subdivision. -/
theorem IsVertexErasure.isSubdivision {d : D'} (h : M'.IsVertexErasure M ι d) :
    M'.IsSubdivision M ι where
  injective := h.injective
  rot_apply := h.rot_apply
  rot_rot y hy := by
    rcases h.mem_of_notMem_range hy with rfl | rfl
    · exact h.rot_rot
    · exact congrArg M'.rot h.rot_rot
  rot_ne y hy := by
    rcases h.mem_of_notMem_range hy with rfl | rfl
    · exact h.rot_ne
    · rw [h.rot_rot]
      exact h.rot_ne.symm
  flip_mem y hy := by
    rcases h.mem_of_notMem_range hy with rfl | rfl
    · exact h.exists_eq_flip
    · exact h.exists_eq_flip_rot
  flip_apply x hx := h.flip_apply x
    (fun e => by
      rw [e, M'.flip_flip] at hx
      exact hx.elim h.ne_left)
    fun e => by
      rw [e, M'.flip_flip] at hx
      exact hx.elim h.ne_right
  flip_apply_of_notMem x hx := by
    rcases h.mem_of_notMem_range hx with e | e
    · rw [e]
      exact h.flip_apply_flip x (by rw [← e, M'.flip_flip])
    · rw [e, h.rot_rot]
      exact h.flip_apply_flip_rot x (by rw [← e, M'.flip_flip])

/-- The erased vertex lies on one edge. -/
theorem IsVertexErasure.exists_edge {d : D'} (h : M'.IsVertexErasure M ι d) :
    ∃ e, ∀ x, M.edge x = e ↔ M'.flip (ι x) ∉ Set.range ι := by
  obtain ⟨a, ha⟩ := h.exists_eq_flip
  have ha' := h.flip_apply_flip a ha
  refine ⟨M.edge a, fun x => ?_⟩
  rw [eq_comm, M.edge_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · rw [ha, M'.flip_flip]
      exact fun ⟨y, hy⟩ => h.ne_left y hy
    · rw [ha', M'.flip_flip]
      exact fun ⟨y, hy⟩ => h.ne_right y hy
  · intro hx
    rcases h.mem_of_notMem_range hx with e | e
    · exact Or.inl (h.injective (by rw [ha, ← e, M'.flip_flip]))
    · exact Or.inr (h.injective (by rw [ha', ← e, M'.flip_flip]))

/-- Every subdivision is obtained by new vertices on its cut edges. -/
theorem IsSubdivision.isRenaming_subdivide (h : M'.IsSubdivision M ι) {T : Set E}
    (hT : ∀ x, M.edge x ∈ T ↔ M'.flip (ι x) ∉ Set.range ι) :
    M'.IsRenaming (M.subdivide T) (Sum.elim ι fun x => M'.flip (ι x.1)) where
  bijective := by
    constructor
    · rintro (x | x) (y | y) hxy
      · exact congrArg Sum.inl (h.injective hxy)
      · exact absurd ⟨x, hxy⟩ ((hT y.1).1 y.2)
      · exact absurd ⟨y, hxy.symm⟩ ((hT x.1).1 x.2)
      · exact congrArg Sum.inr (Subtype.ext (h.injective (M'.flip.injective hxy)))
    · intro y
      by_cases hy : y ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hy
        exact ⟨Sum.inl x, rfl⟩
      · obtain ⟨x, hx⟩ := h.flip_mem y hy
        have hy' : M'.flip (ι x) = y := by rw [hx, M'.flip_flip]
        exact ⟨Sum.inr ⟨x, (hT x).2 (hy'.symm ▸ hy)⟩, hy'⟩
  flip_apply := by
    rintro (x | x)
    · by_cases hx : M.edge x ∈ T
      · exact congrArg (Sum.elim ι fun x => M'.flip (ι x.1)) (subdivideFlip_inl_of_mem hx)
      · exact (congrArg (Sum.elim ι fun x => M'.flip (ι x.1))
          (subdivideFlip_inl_of_notMem hx)).trans (h.flip_apply x (not_not.1 (mt (hT x).2 hx)))
    · exact (M'.flip_flip _).symm
  rot_apply := by
    rintro (x | x)
    · exact h.rot_apply x
    · exact (congrArg M'.flip (h.flip_apply_of_notMem x.1 ((hT x.1).1 x.2))).trans (M'.flip_flip _)

end

end CombinatorialMapB
