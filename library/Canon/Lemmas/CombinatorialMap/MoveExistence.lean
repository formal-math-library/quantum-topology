import Canon.Lemmas.CombinatorialMap.Move
import Canon.Lemmas.CombinatorialMap.VertexInsertion

/-!
# Maps with an edge or a vertex erased exist

Every regular edge with two different faces on its sides can be erased, and so can every vertex of
valency two whose two darts belong to two edges.

## Main results

* `CombinatorialMapB.exists_map_of_perms`: a map with a given rotation and flip.
* `CombinatorialMapB.exists_isEdgeErasure`: the map with a regular edge erased.
* `CombinatorialMapB.exists_isVertexErasure`: the map with a vertex of valency two erased.
-/

universe u

namespace CombinatorialMapB

open Equiv

variable {D V E F : Type u}

/-- A permutation and an involution without fixed points are the rotation and the flip of a map,
whose cells are their cycles. -/
theorem exists_map_of_perms [Finite D] (r a : Perm D) (ha : ∀ x, a (a x) = x)
    (ha' : ∀ x, a x ≠ x) :
    ∃ (V E F : Type u) (M : CombinatorialMapB D V E F), M.rot = r ∧ M.flip = a :=
  ⟨_, _, _,
    { rot := r
      flip := a
      vert := Quotient.mk (Perm.SameCycle.setoid r)
      edge := Quotient.mk (Perm.SameCycle.setoid a)
      face := Quotient.mk (Perm.SameCycle.setoid (r⁻¹ * a))
      flip_flip := ha
      flip_ne := ha'
      vert_surjective := Quotient.mk_surjective
      edge_surjective := Quotient.mk_surjective
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := fun _ _ => Quotient.eq
      edge_eq_iff := fun x y => Quotient.eq.trans (sameCycle_iff_eq_or_eq_apply ha x y)
      face_eq_iff := fun _ _ => Quotient.eq }, rfl, rfl⟩

variable [Finite D] (M : CombinatorialMapB D V E F)

/-- A regular edge with two different faces on its sides can be erased. -/
theorem exists_isEdgeErasure {d : D} (hv : M.vert d ≠ M.vert (M.flip d))
    (hf : M.face d ≠ M.face (M.flip d)) :
    ∃ (D' V' E' F' : Type u) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F') (ι : D' → D),
      M.IsEdgeErasure M' ι d := by
  classical
  have h1 : M.rot d ≠ d := fun h => by
    have h8 := M.face_flip_eq d
    rw [show M.rot.symm d = d from by rw [Equiv.symm_apply_eq, h]] at h8
    exact hf h8.symm
  have h2 : M.rot (M.flip d) ≠ M.flip d := fun h => by
    have h8 := M.face_flip_eq (M.flip d)
    rw [show M.rot.symm (M.flip d) = M.flip d from by rw [Equiv.symm_apply_eq, h],
      M.flip_flip] at h8
    exact hf h8
  have h3 : M.rot d ≠ M.flip d := fun h => hv (by rw [← h, M.vert_rot_eq])
  have h4 : M.rot (M.flip d) ≠ d := fun h => hv (by
    conv_lhs => rw [← h]
    rw [M.vert_rot_eq])
  have hne : M.flip d ≠ d := M.flip_ne d
  have h5 : M.rot (M.flip d) ≠ M.rot d := fun h => hne (M.rot.injective h)
  set σ : Perm D := swap d (M.rot d) * swap (M.flip d) (M.rot (M.flip d)) * M.rot with hσ
  have hσd : σ d = d := by
    simp only [hσ, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne h3 h5.symm, swap_apply_right]
  have hσd' : σ (M.flip d) = M.flip d := by
    simp only [hσ, Perm.mul_apply]
    rw [swap_apply_right, swap_apply_of_ne_of_ne hne h3.symm]
  let p : D → Prop := fun y => y ≠ d ∧ y ≠ M.flip d
  have hp : ∀ x, p (σ x) ↔ p x := fun x => by
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun h => ha (by rw [h, hσd]), fun h => hb (by rw [h, hσd'])⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun h => ha (σ.injective (h.trans hσd.symm)),
        fun h => hb (σ.injective (h.trans hσd'.symm))⟩
  have hq : ∀ x, p (M.flip x) ↔ p x := fun x => by
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun h => hb (by rw [h]), fun h => ha (by rw [h, M.flip_flip])⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun h => hb (by rw [← h, M.flip_flip]), fun h => ha (M.flip.injective h)⟩
  obtain ⟨V', E', F', M', hr, hα⟩ := exists_map_of_perms (σ.subtypePerm hp : Perm {y // p y})
    (M.flip.subtypePerm hq) (fun x => Subtype.ext (M.flip_flip x.1))
    (fun x h => M.flip_ne x.1 (congrArg Subtype.val h))
  refine ⟨_, V', E', F', inferInstance, M', Subtype.val, hv, hf, Subtype.val_injective, ?_,
    fun x => by rw [hα]; rfl, fun x => ?_⟩
  · rw [Subtype.range_coe_subtype]
    ext y
    simp [p]
  · have hx : (M'.rot x).1 = σ x.1 := by rw [hr]; rfl
    rw [hx]
    by_cases ha : M.rot x.1 = d
    · refine ⟨1, ?_, fun m hm => ?_⟩
      · simp only [hσ, Perm.mul_apply, Function.iterate_succ_apply', Function.iterate_zero_apply,
          ha]
        rw [swap_apply_of_ne_of_ne hne.symm h4.symm, swap_apply_left]
      · obtain rfl : m = 0 := by omega
        exact Or.inl ha
    by_cases hb : M.rot x.1 = M.flip d
    · refine ⟨1, ?_, fun m hm => ?_⟩
      · simp only [hσ, Perm.mul_apply, Function.iterate_succ_apply', Function.iterate_zero_apply,
          hb]
        rw [swap_apply_left, swap_apply_of_ne_of_ne h4 h5]
      · obtain rfl : m = 0 := by omega
        exact Or.inr hb
    refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    simp only [hσ, Perm.mul_apply, Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [swap_apply_of_ne_of_ne hb fun h => x.2.2 (M.rot.injective h),
      swap_apply_of_ne_of_ne ha fun h => x.2.1 (M.rot.injective h)]

/-- A vertex of valency two whose two darts belong to two edges can be erased. -/
theorem exists_isVertexErasure {d : D} (h : M.rot (M.rot d) = d) (hne : M.rot d ≠ d)
    (hnf : M.rot d ≠ M.flip d) :
    ∃ (D' V' E' F' : Type u) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F') (ι : D' → D),
      M.IsVertexErasure M' ι d := by
  classical
  set r := M.rot d with hr
  have h1 : M.flip d ≠ d := M.flip_ne d
  have h2 : M.flip r ≠ r := M.flip_ne r
  have h3 : M.flip r ≠ d := fun e => hnf (by rw [← e, M.flip_flip])
  have h4 : M.flip r ≠ M.flip d := fun e => hne (M.flip.injective e)
  set α : Perm D := swap d (M.flip r) * swap r (M.flip d) * M.flip with hα
  have happ : ∀ x, α x = swap d (M.flip r) (swap r (M.flip d) (M.flip x)) := fun x => rfl
  have hαd : α d = r := by
    rw [happ, swap_apply_right, swap_apply_of_ne_of_ne hne h2.symm]
  have hαr : α r = d := by
    rw [happ, swap_apply_of_ne_of_ne h2 h4, swap_apply_right]
  have hαx : ∀ x, x ≠ M.flip d → x ≠ M.flip r → x ≠ d → x ≠ r → α x = M.flip x := by
    intro x ha hb hc he
    rw [happ, swap_apply_of_ne_of_ne (fun e => hb (by rw [← e, M.flip_flip]))
      (fun e => hc (M.flip.injective e)), swap_apply_of_ne_of_ne
      (fun e => ha (by rw [← e, M.flip_flip])) (fun e => he (M.flip.injective e))]
  have hαfd : α (M.flip d) = M.flip r := by
    rw [happ, M.flip_flip, swap_apply_of_ne_of_ne hne.symm h1.symm, swap_apply_left]
  have hαfr : α (M.flip r) = M.flip d := by
    rw [happ, M.flip_flip, swap_apply_left, swap_apply_of_ne_of_ne h1 h4.symm]
  let p : D → Prop := fun y => y ≠ d ∧ y ≠ r
  have hp : ∀ x, p (M.rot x) ↔ p x := fun x => by
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun e => hb (by rw [e]), fun e => ha (by rw [e]; exact h)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun e => hb (M.rot.injective (e.trans h.symm)), fun e => ha (M.rot.injective e)⟩
  have hq : ∀ x, p (α x) ↔ p x := fun x => by
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun e => hb (by rw [e, hαd]), fun e => ha (by rw [e, hαr])⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun e => hb (α.injective (e.trans hαr.symm)),
        fun e => ha (α.injective (e.trans hαd.symm))⟩
  have hinv : ∀ x : {y // p y}, α (α x.1) = x.1 := fun x => by
    by_cases ha : x.1 = M.flip d
    · rw [ha, hαfd, hαfr]
    by_cases hb : x.1 = M.flip r
    · rw [hb, hαfr, hαfd]
    rw [hαx x.1 ha hb x.2.1 x.2.2, hαx _ (fun e => x.2.1 (M.flip.injective e))
      (fun e => x.2.2 (M.flip.injective e)) (fun e => ha (by rw [← e, M.flip_flip]))
      (fun e => hb (by rw [← e, M.flip_flip])), M.flip_flip]
  have hfix : ∀ x : {y // p y}, α x.1 ≠ x.1 := fun x => by
    by_cases ha : x.1 = M.flip d
    · rw [ha, hαfd]; exact h4
    by_cases hb : x.1 = M.flip r
    · rw [hb, hαfr]; exact h4.symm
    rw [hαx x.1 ha hb x.2.1 x.2.2]
    exact M.flip_ne _
  obtain ⟨V', E', F', M', hM', hM'α⟩ := exists_map_of_perms (M.rot.subtypePerm hp : Perm {y // p y})
    (α.subtypePerm hq) (fun x => Subtype.ext (hinv x))
    (fun x e => hfix x (congrArg Subtype.val e))
  refine ⟨_, V', E', F', inferInstance, M', Subtype.val, h, hne, hnf, Subtype.val_injective, ?_,
    fun x => by rw [hM']; rfl, fun x ha hb => ?_, fun x ha => ?_⟩
  · rw [Subtype.range_coe_subtype]
    ext y
    simp [p, ← hr]
  · rw [hM'α]
    exact hαx x.1 ha hb x.2.1 x.2.2
  · rw [hM'α]
    exact (congrArg α ha).trans hαfd

end CombinatorialMapB
