import Canon.CombinatorialMap.Move
import Canon.Lemmas.Graph.Planar.Subdivide

/-!
# A new vertex on an edge of a combinatorial map

Every edge of a combinatorial map can be cut by a new vertex of valency two: there is a map with
two more darts from which the given map is obtained by erasing that vertex. So the inverse of
the move M1 applies to every edge.

## Main results

* `CombinatorialMapB.exists_isVertexErasure_inl`: the map with the new vertex.
-/

universe u

namespace CombinatorialMapB

open Equiv

/-- The cycles of an involution without fixed points are the pairs of a point and its image. -/
theorem sameCycle_iff_eq_or_eq_apply {X : Type*} {α : Perm X} (h : ∀ x, α (α x) = x) (x y : X) :
    α.SameCycle x y ↔ y = x ∨ y = α x := by
  constructor
  · rintro ⟨i, rfl⟩
    have h2 : α ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat, pow_two]
      exact Equiv.ext h
    rcases Int.emod_two_eq_zero_or_one i with hi | hi
    · left
      rw [← Int.ediv_mul_add_emod i 2, hi, add_zero, mul_comm, zpow_mul, h2, one_zpow]
      rfl
    · right
      rw [← Int.ediv_mul_add_emod i 2, hi, zpow_add, mul_comm, zpow_mul, h2, one_zpow, one_mul,
        zpow_one]
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one]⟩

/-- Every edge can be cut by a new vertex: for a dart `b` of a combinatorial map `M` there is a
map with the darts of `M` and two new darts, a vertex of valency two, from which `M` is obtained
by erasing that vertex. The edge of `b` is cut. -/
theorem exists_isVertexErasure_inl {D V E F : Type u} [Finite D]
    (M : CombinatorialMapB D V E F) (b : D) :
    ∃ (V₂ E₂ F₂ : Type u) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂),
      M₂.IsVertexErasure M Sum.inl (Sum.inr false) ∧
        M₂.flip (Sum.inl b) = Sum.inr true := by
  classical
  have hne : M.flip b ≠ b := M.flip_ne b
  -- the flip of the new map: the two halves of the edge of `b` end at the new vertex
  set α := cutFlip M.flip b false with hα
  have hb : α (Sum.inl b) = Sum.inr true := cutFlip_inl_self M.flip b false
  have hb' : α (Sum.inr true) = Sum.inl b := cutFlip_inr_not M.flip b false
  have hf : α (Sum.inr false) = Sum.inl (M.flip b) := cutFlip_inr false hne
  have hf' : α (Sum.inl (M.flip b)) = Sum.inr false :=
    cutFlip_inl_of_apply_eq false (M.flip_flip b) hne
  have ho : ∀ d, d ≠ b → d ≠ M.flip b → α (Sum.inl d) = Sum.inl (M.flip d) := fun d h1 h2 =>
    cutFlip_inl_of_ne false h1 fun h3 => h2 (by rw [← h3, M.flip_flip])
  have hinv : ∀ x, α (α x) = x := by
    rintro (d | t)
    · by_cases h1 : d = b
      · subst h1; rw [hb, hb']
      · by_cases h2 : d = M.flip b
        · subst h2; rw [hf', hf]
        · rw [ho d h1 h2, ho _ (fun h3 => h2 (by rw [← h3, M.flip_flip]))
            (fun h3 => h1 (M.flip.injective h3)), M.flip_flip]
    · cases t
      · rw [hf, hf']
      · rw [hb', hb]
  have hfix : ∀ x, α x ≠ x := by
    rintro (d | t) h
    · by_cases h1 : d = b
      · subst h1; rw [hb] at h; exact Sum.inr_ne_inl h
      · by_cases h2 : d = M.flip b
        · subst h2; rw [hf'] at h; exact Sum.inr_ne_inl h
        · rw [ho d h1 h2] at h; exact M.flip_ne d (Sum.inl_injective h)
    · cases t
      · rw [hf] at h; exact Sum.inl_ne_inr h
      · rw [hb'] at h; exact Sum.inl_ne_inr h
  -- the vertices, edges and faces are the cycles of the three permutations
  let M₂ : CombinatorialMapB (D ⊕ Bool) (Quotient (Perm.SameCycle.setoid (cutRot M.rot)))
      (Quotient (Perm.SameCycle.setoid α))
      (Quotient (Perm.SameCycle.setoid ((cutRot M.rot)⁻¹ * α))) :=
    { rot := cutRot M.rot
      flip := α
      vert := Quotient.mk _
      edge := Quotient.mk _
      face := Quotient.mk _
      flip_flip := hinv
      flip_ne := hfix
      vert_surjective := Quotient.mk_surjective
      edge_surjective := Quotient.mk_surjective
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := fun _ _ => Quotient.eq
      edge_eq_iff := fun x y => Quotient.eq.trans (sameCycle_iff_eq_or_eq_apply hinv x y)
      face_eq_iff := fun _ _ => Quotient.eq }
  refine ⟨_, _, _, M₂, ⟨?_, ?_, ?_, Sum.inl_injective, ?_, fun _ => rfl, ?_, ?_⟩, hb⟩
  · rfl
  · exact fun h => Bool.noConfusion (Sum.inr_injective h)
  · change Sum.inr true ≠ α (Sum.inr false)
    rw [hf]
    exact Sum.inr_ne_inl
  · ext (d | t)
    · simp [M₂]
    · cases t <;> simp [M₂]
  · intro d h1 h2
    change Sum.inl d ≠ α (Sum.inr false) at h1
    change Sum.inl d ≠ α (Sum.inr true) at h2
    rw [hf] at h1
    rw [hb'] at h2
    exact (ho d (fun h => h2 (congrArg Sum.inl h)) (fun h => h1 (congrArg Sum.inl h))).symm
  · intro d h1
    change Sum.inl d = α (Sum.inr false) at h1
    rw [hf] at h1
    change Sum.inl (M.flip d) = α (Sum.inr true)
    rw [hb', Sum.inl_injective h1, M.flip_flip]

end CombinatorialMapB
