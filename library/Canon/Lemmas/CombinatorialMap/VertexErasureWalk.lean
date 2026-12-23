import Canon.Lemmas.CombinatorialMap.Erasure
import Canon.Lemmas.CombinatorialMap.Move

/-!
# The boundary walks of a map before a vertex is erased

When a vertex of valency two is erased from a combinatorial map, the boundary walk of a face of
the old map is the walk of the new map with the two erased darts put back: each of them follows
the far end of one of the two edges at the erased vertex. This file proves this, in the general
form for a first-return map of a permutation, and lists the facts on the two ends of the edge
made of the two edges at the erased vertex.

## Main results

* `CombinatorialMapB.iterate_eq_flatMap_of_firstReturn`: the list of an orbit of a permutation
  is the list of the orbit of a first-return map with the skipped points put back.
* `CombinatorialMapB.IsVertexErasure.iterate_faceStep_eq_flatMap`: the boundary walk of a face
  before a vertex is erased, from the walk after.
-/

open Function

universe u

namespace CombinatorialMapB

section FirstReturn

variable {α β : Type*}

/-- Along a first-return map, the list of an orbit of the larger permutation is the list of the
orbit of the first-return map with the skipped points put back: if `ι (σ' y)` is the iterate
`σ^[r y + 1] (ι y)`, the first one in the image of `ι`, then the orbit of `ι x` under `σ`, listed
once around, is the orbit of `x` under `σ'`, listed once around, with each point `y` replaced by
`ι y, σ (ι y), …, σ^[r y] (ι y)`. -/
theorem iterate_eq_flatMap_of_firstReturn [Finite β] (σ : Equiv.Perm α) (σ' : Equiv.Perm β)
    (ι : β → α) (hι : Injective ι) (r : β → ℕ) (hr : ∀ y, ι (σ' y) = σ^[r y + 1] (ι y))
    (hrmin : ∀ y, ∀ m < r y, σ^[m + 1] (ι y) ∉ Set.range ι) (x : β) :
    List.iterate σ (ι x) (minimalPeriod σ (ι x)) =
      (List.iterate σ' x (minimalPeriod σ' x)).flatMap fun y => List.iterate σ (ι y) (r y + 1) := by
  classical
  have hseg : ∀ y, (List.iterate σ (ι y) (r y + 1)).filter (· ∈ Set.range ι) = [ι y] := by
    intro y
    rw [List.iterate, List.filter_cons_of_pos (by simp), List.cons.injEq]
    refine ⟨rfl, List.filter_eq_nil_iff.2 fun a ha => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1 ha
    have := hrmin y m hm
    rw [iterate_succ_apply] at this
    simpa using this
  let t : ℕ → β → ℕ := fun k => Nat.rec (fun _ => 0) (fun _ ih y => (r y + 1) + ih (σ' y)) k
  have hts : ∀ k y, t (k + 1) y = (r y + 1) + t k (σ' y) := fun k y => rfl
  have hpt : ∀ k y, σ^[t k y] (ι y) = ι (σ'^[k] y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [hts, add_comm, iterate_add_apply, ← hr, ih, iterate_succ_apply]
  have hflat : ∀ k y, (List.iterate σ' y k).flatMap (fun y => List.iterate σ (ι y) (r y + 1)) =
      List.iterate σ (ι y) (t k y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [hts, List.iterate_add (f := ⇑σ), ← hr, ← ih]
      rfl
  have hfilter : ∀ l : List β,
      (l.flatMap fun y => List.iterate σ (ι y) (r y + 1)).filter (· ∈ Set.range ι) = l.map ι := by
    intro l
    induction l with
    | nil => rfl
    | cons y l ih => rw [List.flatMap_cons, List.filter_append, hseg, ih]; rfl
  have hx : x ∈ periodicPts σ' := σ'.injective.mem_periodicPts x
  have hm : 0 < minimalPeriod σ' x := minimalPeriod_pos_of_mem_periodicPts hx
  have hper : σ^[t (minimalPeriod σ' x) x] (ι x) = ι x := by
    rw [hpt, iterate_minimalPeriod]
  have htpos : 0 < t (minimalPeriod σ' x) x := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hn, hts]
    omega
  have hdvd : minimalPeriod σ (ι x) ∣ t (minimalPeriod σ' x) x :=
    IsPeriodicPt.minimalPeriod_dvd hper
  have hp : 0 < minimalPeriod σ (ι x) := IsPeriodicPt.minimalPeriod_pos htpos hper
  have hT : t (minimalPeriod σ' x) x = minimalPeriod σ (ι x) := by
    by_contra hne
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt
      (lt_of_le_of_ne (Nat.le_of_dvd htpos hdvd) (Ne.symm hne))
    have hnd := (nodup_iterate_minimalPeriod σ' x).map hι
    rw [← hfilter, hflat, hq, add_assoc, List.iterate_add, iterate_minimalPeriod,
      List.filter_append] at hnd
    have hmem : ∀ n, 0 < n → ι x ∈ (List.iterate σ (ι x) n).filter (· ∈ Set.range ι) := by
      intro n hn
      rw [List.mem_filter]
      exact ⟨List.mem_iterate.2 ⟨0, hn, rfl⟩, by simp⟩
    exact (List.nodup_append.1 hnd).2.2 _ (hmem _ hp) _ (hmem _ (Nat.succ_pos q)) rfl
  rw [← hT, hflat]

end FirstReturn

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

namespace IsVertexErasure

/-- The boundary walk of a face of the new map passes over the erased vertex: after the far
end of one of the two edges at the erased vertex it takes two steps of the old walk. -/
theorem faceStep_of_eq (h : M.IsVertexErasure M' ι d) (x : D')
    (hx : ι x = M.flip d ∨ ι x = M.flip (M.rot d)) :
    ι ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι x)) := by
  have h0 : ι ((M'.rot⁻¹ * M'.flip) x) = M.rot.symm (ι (M'.flip x)) := h.rot_symm_apply _
  have hs : M.rot.symm d = M.rot d := by
    rw [Equiv.symm_apply_eq, h.rot_rot]
  rcases hx with h1 | h2
  · rw [h0, h.flip_apply_flip x h1, h1]
    simp [M.flip_flip, hs]
  · rw [h0, h.flip_apply_flip_rot x h2, h2]
    simp [M.flip_flip]

/-- Away from the erased vertex the boundary walk of a face of the new map is that of the old
map. -/
theorem faceStep_of_ne (h : M.IsVertexErasure M' ι d) (x : D')
    (hx : ¬ (ι x = M.flip d ∨ ι x = M.flip (M.rot d))) :
    ι ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip) (ι x) := by
  have h0 : ι ((M'.rot⁻¹ * M'.flip) x) = M.rot.symm (ι (M'.flip x)) := h.rot_symm_apply _
  rw [h0, h.flip_apply x (fun h1 => hx (Or.inl h1)) (fun h1 => hx (Or.inr h1))]
  simp

/-- The dart that follows the far end of one of the two edges at the erased vertex, along its
face, is erased. -/
theorem faceStep_notMem_range (h : M.IsVertexErasure M' ι d) (x : D')
    (hx : ι x = M.flip d ∨ ι x = M.flip (M.rot d)) :
    (M.rot⁻¹ * M.flip) (ι x) ∉ Set.range ι := by
  rintro ⟨z, hz⟩
  rcases hx with h1 | h2
  · rw [h1, h.faceStep_flip] at hz
    exact h.ne_right z hz
  · rw [h2, faceStep_flip_rot] at hz
    exact h.ne_left z hz

/-- The boundary walk of a face before a vertex is erased, from the walk of the face after:
each dart is followed by the erased dart that comes after it, if there is one. The darts with
an erased dart after them are the far ends of the two edges at the erased vertex, marked by
`ab`. -/
theorem iterate_faceStep_eq_flatMap (h : M.IsVertexErasure M' ι d) (ab : D' → Bool)
    (hab : ∀ y, ab y = true ↔ (ι y = M.flip d ∨ ι y = M.flip (M.rot d))) (x : D') :
    List.iterate (M.rot⁻¹ * M.flip) (ι x) (minimalPeriod (M.rot⁻¹ * M.flip) (ι x)) =
      (List.iterate (M'.rot⁻¹ * M'.flip) x (minimalPeriod (M'.rot⁻¹ * M'.flip) x)).flatMap
        fun y => List.iterate (M.rot⁻¹ * M.flip) (ι y) (cond (ab y) 1 0 + 1) := by
  refine iterate_eq_flatMap_of_firstReturn (M.rot⁻¹ * M.flip) (M'.rot⁻¹ * M'.flip) ι h.injective
    (fun y => cond (ab y) 1 0) (fun y => ?_) (fun y m hm => ?_) x
  · cases hb : ab y with
    | true => exact h.faceStep_of_eq y ((hab y).1 hb)
    | false =>
      exact h.faceStep_of_ne y fun hy => by rw [(hab y).2 hy] at hb; cases hb
  · cases hb : ab y with
    | true =>
      rw [hb] at hm
      obtain rfl : m = 0 := by simpa using hm
      exact h.faceStep_notMem_range y ((hab y).1 hb)
    | false =>
      rw [hb] at hm
      simp at hm

/-- The dart that follows the far end `ι x` of one of the two edges at the erased vertex, along
its face, is the other dart of the edge of the far end of the other of the two edges. -/
theorem faceStep_eq_flip (h : M.IsVertexErasure M' ι d) (x : D')
    (hx : ι x = M.flip d ∨ ι x = M.flip (M.rot d)) :
    (M.rot⁻¹ * M.flip) (ι x) = M.flip (ι (M'.flip x)) := by
  rcases hx with h1 | h2
  · rw [h.flip_apply_flip x h1, h1, h.faceStep_flip, M.flip_flip]
  · rw [h.flip_apply_flip_rot x h2, h2, faceStep_flip_rot, M.flip_flip]

/-- The two far ends of the two edges at the erased vertex are the two ends of one edge of the
new map. -/
theorem flip_eq_or (h : M.IsVertexErasure M' ι d) (x : D')
    (hx : ι x = M.flip d ∨ ι x = M.flip (M.rot d)) :
    ι (M'.flip x) = M.flip d ∨ ι (M'.flip x) = M.flip (M.rot d) := by
  rcases hx with h1 | h2
  · exact Or.inr (h.flip_apply_flip x h1)
  · exact Or.inl (h.flip_apply_flip_rot x h2)

/-- The other end of an edge of the new map is a far end of one of the two edges at the erased
vertex exactly when the first end is. -/
theorem flip_eq_or_iff (h : M.IsVertexErasure M' ι d) (x : D') :
    (ι (M'.flip x) = M.flip d ∨ ι (M'.flip x) = M.flip (M.rot d)) ↔
      (ι x = M.flip d ∨ ι x = M.flip (M.rot d)) := by
  refine ⟨fun hx => ?_, h.flip_eq_or x⟩
  have := h.flip_eq_or (M'.flip x) hx
  rwa [M'.flip_flip] at this

end IsVertexErasure

end CombinatorialMapB
