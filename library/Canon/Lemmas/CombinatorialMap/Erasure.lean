import Canon.Lemmas.CombinatorialMap.Move
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Rotate

/-!
# Boundary walks of the faces after erasing an edge or a vertex

The boundary walk of the face to the left of a dart `x` of a combinatorial map is the list
`x, φ x, φ (φ x), …` of the darts met before the walk returns to `x`, where `φ = rot⁻¹ * flip`;
it is `List.iterate φ x (Function.minimalPeriod φ x)`. This file computes the boundary walks of
a map from which an edge or a vertex of valency two has been erased.

* Erasing an edge: a face away from the edge keeps its walk, and the walk of the new face is the
  walk of the face on one side of the edge, without the erased dart, followed by the walk of the
  face on the other side, without the other erased dart
  (`IsEdgeErasure.map_iterate_faceStep_of_ne`, `IsEdgeErasure.map_iterate_faceStep`).
* Erasing a vertex: every walk is the old walk with the two erased darts left out
  (`IsVertexErasure.map_iterate_faceStep`).

Both follow from one statement on permutations: if `σ'` is the first-return map of `σ` to a set
of points, the list of an orbit of `σ'` is the list of the orbit of `σ` with the other points
left out (`map_iterate_of_firstReturn`).
-/

open Function

universe u

namespace CombinatorialMapB

section Orbit

variable {α : Type*}

/-- The points of a periodic orbit, listed once around, are pairwise different. -/
theorem nodup_iterate_minimalPeriod (f : α → α) (x : α) :
    (List.iterate f x (minimalPeriod f x)).Nodup := by
  rw [← List.range_map_iterate]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  exact iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hj) hij

/-- A list of `n` pairwise different iterates that closes up after `n` steps runs once around
the orbit. -/
theorem minimalPeriod_eq_of_nodup_iterate {f : α → α} {x : α} {n : ℕ} (hn : 0 < n)
    (hx : f^[n] x = x) (hnd : (List.iterate f x n).Nodup) : minimalPeriod f x = n := by
  have hdvd : minimalPeriod f x ∣ n := IsPeriodicPt.minimalPeriod_dvd hx
  have hpos : 0 < minimalPeriod f x := IsPeriodicPt.minimalPeriod_pos hn hx
  by_contra hne
  have hlt : minimalPeriod f x < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne
  have h0 : (List.iterate f x n)[0]'(by simpa using hn) =
      (List.iterate f x n)[minimalPeriod f x]'(by simpa using hlt) := by
    rw [List.getElem_iterate, List.getElem_iterate, iterate_minimalPeriod, iterate_zero, id]
  exact hpos.ne ((List.Nodup.getElem_inj_iff hnd).1 h0)

/-- Starting the list of a periodic orbit `k` steps later rotates it by `k` places. -/
theorem iterate_iterate_minimalPeriod (f : α → α) (x : α) (k : ℕ) :
    List.iterate f (f^[k] x) (minimalPeriod f x) =
      (List.iterate f x (minimalPeriod f x)).rotate k := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_iterate, List.getElem_rotate, List.getElem_iterate, List.length_iterate,
    iterate_mod_minimalPeriod_eq, ← iterate_add_apply]

/-- The list of an orbit is its first point followed by the list of the later points. -/
theorem iterate_eq_cons_tail (f : α → α) (x : α) {n : ℕ} (hn : 0 < n) :
    List.iterate f x n = x :: (List.iterate f x n).tail := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

/-- The later points of the list of an orbit are the iterates from the second one on. -/
theorem tail_iterate (f : α → α) (x : α) (n : ℕ) :
    (List.iterate f x n).tail = List.iterate f (f x) (n - 1) := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- The later points of the list of a periodic orbit differ from its first point. -/
theorem ne_of_mem_tail_iterate {f : α → α} {x a : α} (hx : x ∈ periodicPts f)
    (ha : a ∈ (List.iterate f x (minimalPeriod f x)).tail) : a ≠ x := by
  rintro rfl
  have hnd := nodup_iterate_minimalPeriod f a
  rw [iterate_eq_cons_tail f a (minimalPeriod_pos_of_mem_periodicPts hx)] at hnd
  exact (List.nodup_cons.1 hnd).1 ha

/-- Two maps that agree along the orbit of a point under the first have the same list of that
orbit. -/
theorem iterate_minimalPeriod_congr {f g : α → α} {x : α}
    (h : ∀ k, g (f^[k] x) = f (f^[k] x)) :
    List.iterate g x (minimalPeriod g x) = List.iterate f x (minimalPeriod f x) := by
  have hk : ∀ k, g^[k] x = f^[k] x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, h, ← iterate_succ_apply' f]
  have hp : minimalPeriod g x = minimalPeriod f x :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [IsPeriodicPt, IsFixedPt, hk, IsPeriodicPt, IsFixedPt]
  rw [hp, ← List.range_map_iterate, ← List.range_map_iterate]
  exact List.map_congr_left fun k _ => hk k

variable [DecidableEq α]

/-- After exchanging two points of different cycles, the first point runs along the cycle of
the second. -/
theorem iterate_mul_swap_apply (φ : Equiv.Perm α) {u v : α} (h : ¬ φ.SameCycle u v) (k : ℕ)
    (hk : k < minimalPeriod φ v) : (φ * Equiv.swap u v)^[k + 1] u = φ^[k + 1] v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih (by omega), Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne, ← iterate_succ_apply' φ]
    · intro heq
      refine h (Equiv.Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), ?_⟩)
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
      exact heq
    · intro hkv
      have := IsPeriodicPt.minimalPeriod_le (Nat.succ_pos k) hkv
      omega

/-- After exchanging two points of different cycles, the first point reaches the second after
as many steps as the cycle of the second is long. -/
theorem iterate_mul_swap_minimalPeriod (φ : Equiv.Perm α) {u v : α} (hv : v ∈ periodicPts φ)
    (h : ¬ φ.SameCycle u v) : (φ * Equiv.swap u v)^[minimalPeriod φ v] u = v := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts hv).ne'
  have := iterate_mul_swap_apply φ h m (by omega)
  rw [← Nat.succ_eq_add_one, ← hm] at this
  rw [this, iterate_minimalPeriod]

/-- Composing a permutation with the exchange of two points of different cycles joins the two
cycles: from the first point, the new permutation runs along the cycle of the second point from
its second entry on, reaches the second point, and then runs along the cycle of the first point
from its second entry on. -/
theorem iterate_mul_swap (φ : Equiv.Perm α) {u v : α} (hu : u ∈ periodicPts φ)
    (hv : v ∈ periodicPts φ) (h : ¬ φ.SameCycle u v) :
    List.iterate (φ * Equiv.swap u v) u (minimalPeriod φ v + minimalPeriod φ u) =
      u :: (List.iterate φ v (minimalPeriod φ v)).tail ++
        v :: (List.iterate φ u (minimalPeriod φ u)).tail := by
  have hseg : ∀ (u v : α), v ∈ periodicPts φ → ¬ φ.SameCycle u v →
      List.iterate (φ * Equiv.swap u v) u (minimalPeriod φ v) =
        u :: (List.iterate φ v (minimalPeriod φ v)).tail := by
    intro u v hv h
    have hb := minimalPeriod_pos_of_mem_periodicPts hv
    rw [iterate_eq_cons_tail _ _ hb, tail_iterate, tail_iterate]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_iterate, List.getElem_iterate, ← iterate_succ_apply, ← iterate_succ_apply,
      iterate_mul_swap_apply φ h i (by simp at h1; omega)]
  rw [List.iterate_add, iterate_mul_swap_minimalPeriod φ hv h, hseg u v hv h, Equiv.swap_comm,
    hseg v u hu fun h' => h h'.symm]

/-- Composing a permutation with the exchange of two points of different cycles joins the two
cycles into one, whose length is the sum of the two lengths. -/
theorem minimalPeriod_mul_swap (φ : Equiv.Perm α) {u v : α} (hu : u ∈ periodicPts φ)
    (hv : v ∈ periodicPts φ) (h : ¬ φ.SameCycle u v) :
    minimalPeriod (φ * Equiv.swap u v) u = minimalPeriod φ v + minimalPeriod φ u := by
  have ha := minimalPeriod_pos_of_mem_periodicPts hu
  have hb := minimalPeriod_pos_of_mem_periodicPts hv
  have hdisj : ∀ x ∈ List.iterate φ u (minimalPeriod φ u),
      ∀ y ∈ List.iterate φ v (minimalPeriod φ v), x ≠ y := by
    rintro x hx y hy rfl
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hx
    obtain ⟨j, -, hj⟩ := List.mem_iterate.1 hy
    have h1 : φ.SameCycle u (φ^[i] u) :=
      ⟨(i : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
    have h2 : φ.SameCycle v (φ^[i] u) :=
      ⟨(j : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hj]⟩
    exact h (h1.trans h2.symm)
  have hnd :
      (List.iterate φ u (minimalPeriod φ u) ++ List.iterate φ v (minimalPeriod φ v)).Nodup :=
    List.nodup_append.2 ⟨nodup_iterate_minimalPeriod _ _, nodup_iterate_minimalPeriod _ _, hdisj⟩
  refine minimalPeriod_eq_of_nodup_iterate (by omega) ?_ ?_
  · rw [add_comm, iterate_add_apply, iterate_mul_swap_minimalPeriod φ hv h, Equiv.swap_comm,
      iterate_mul_swap_minimalPeriod φ hu fun h' => h h'.symm]
  · rw [iterate_mul_swap φ hu hv h]
    refine (List.Perm.nodup_iff ?_).2 hnd
    rw [iterate_eq_cons_tail φ u ha, iterate_eq_cons_tail φ v hb]
    simp only [List.tail_cons, List.cons_append]
    refine List.Perm.cons u ?_
    exact (List.perm_middle).trans (List.Perm.cons v List.perm_append_comm) |>.trans
      List.perm_middle.symm

end Orbit

section FirstReturn

variable {α β : Type*}

/-- Along a first-return map, the list of an orbit is the list of the orbit of the larger
permutation with the points outside the image left out: if the image of `σ' x` under `ι` is the
first of `σ (ι x)`, `σ (σ (ι x))`, … that lies in the image of `ι`, then the orbit of `x` under
`σ'`, listed once around and carried along `ι`, is the orbit of `ι x` under `σ`, listed once
around, without the points outside the image of `ι`. -/
theorem map_iterate_of_firstReturn [Finite β] (σ : Equiv.Perm α) (σ' : Equiv.Perm β) (ι : β → α)
    (hι : Injective ι)
    (h : ∀ x, ∃ n : ℕ, ι (σ' x) = σ^[n + 1] (ι x) ∧ ∀ m < n, σ^[m + 1] (ι x) ∉ Set.range ι)
    [DecidablePred (· ∈ Set.range ι)] (x : β) :
    (List.iterate σ' x (minimalPeriod σ' x)).map ι =
      (List.iterate σ (ι x) (minimalPeriod σ (ι x))).filter (· ∈ Set.range ι) := by
  choose r hr hrmin using h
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
  have hlist : ∀ k y, (List.iterate σ (ι y) (t k y)).filter (· ∈ Set.range ι) =
      (List.iterate σ' y k).map ι := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [hts, List.iterate_add, List.filter_append, hseg, ← hr, ih]
      rfl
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
    rw [← hlist, hq, add_assoc, List.iterate_add, iterate_minimalPeriod, List.filter_append]
      at hnd
    have hmem : ∀ n, 0 < n → ι x ∈ (List.iterate σ (ι x) n).filter (· ∈ Set.range ι) := by
      intro n hn
      rw [List.mem_filter]
      exact ⟨List.mem_iterate.2 ⟨0, hn, rfl⟩, by simp⟩
    exact (List.nodup_append.1 hnd).2.2 _ (hmem _ hp) _ (hmem _ (Nat.succ_pos q)) rfl
  rw [← hT, hlist]

end FirstReturn

section EdgeErasure

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- Erasing the edge of a dart is erasing the edge of the other end of the edge. -/
theorem IsEdgeErasure.symm (h : M.IsEdgeErasure M' ι d) : M.IsEdgeErasure M' ι (M.flip d) where
  vert_ne := by
    rw [M.flip_flip]
    exact h.vert_ne.symm
  face_ne := by
    rw [M.flip_flip]
    exact h.face_ne.symm
  injective := h.injective
  range_eq := by rw [M.flip_flip, Set.pair_comm, h.range_eq]
  flip_apply := h.flip_apply
  rot_apply x := by
    rw [M.flip_flip, Set.pair_comm]
    exact h.rot_apply x

/-- Erasing an edge does not change the boundary walk of a face that is not on either side of
the edge. -/
theorem IsEdgeErasure.map_iterate_faceStep_of_ne (h : M.IsEdgeErasure M' ι d) (x : D')
    (h1 : M.face (ι x) ≠ M.face d) (h2 : M.face (ι x) ≠ M.face (M.flip d)) :
    (List.iterate (M'.rot⁻¹ * M'.flip) x (minimalPeriod (M'.rot⁻¹ * M'.flip) x)).map ι =
      List.iterate (M.rot⁻¹ * M.flip) (ι x) (minimalPeriod (M.rot⁻¹ * M.flip) (ι x)) := by
  classical
  have hface : ∀ k, M.face ((M.rot⁻¹ * M.flip)^[k] (ι x)) = M.face (ι x) := fun k =>
    ((M.face_eq_iff _ _).2 ⟨(k : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩).symm
  have hne : ∀ k, (M.rot⁻¹ * M.flip)^[k] (ι x) ≠ d ∧
      (M.rot⁻¹ * M.flip)^[k] (ι x) ≠ M.flip d := by
    intro k
    refine ⟨fun hc => h1 ?_, fun hc => h2 ?_⟩
    · rw [← hface k, hc]
    · rw [← hface k, hc]
  rw [map_iterate_of_firstReturn _ _ ι h.injective h.faceStep_firstReturn,
    iterate_minimalPeriod_congr (f := ⇑(M.rot⁻¹ * M.flip)), List.filter_eq_self]
  · intro a ha
    obtain ⟨k, -, rfl⟩ := List.mem_iterate.1 ha
    exact decide_eq_true (h.exists_eq (hne k).1 (hne k).2)
  · intro k
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne k).1 (hne k).2]

/-- Erasing an edge joins the boundary walks of the two faces on its sides: the walk of the new
face, begun at the dart that follows the erased dart `d`, is the walk of the face of `d` without
`d`, followed by the walk of the face of `flip d` without `flip d`. -/
theorem IsEdgeErasure.map_iterate_faceStep (h : M.IsEdgeErasure M' ι d) (x : D')
    (hx : ι x = (M.rot⁻¹ * M.flip) d) :
    (List.iterate (M'.rot⁻¹ * M'.flip) x (minimalPeriod (M'.rot⁻¹ * M'.flip) x)).map ι =
      (List.iterate (M.rot⁻¹ * M.flip) d (minimalPeriod (M.rot⁻¹ * M.flip) d)).tail ++
        (List.iterate (M.rot⁻¹ * M.flip) (M.flip d)
          (minimalPeriod (M.rot⁻¹ * M.flip) (M.flip d))).tail := by
  classical
  have hsc : ¬ (M.rot⁻¹ * M.flip).SameCycle d (M.flip d) := fun hc =>
    h.face_ne ((M.face_eq_iff _ _).2 hc)
  have hd : d ∈ periodicPts (M.rot⁻¹ * M.flip) := (M.rot⁻¹ * M.flip).injective.mem_periodicPts d
  have hfd : M.flip d ∈ periodicPts (M.rot⁻¹ * M.flip) :=
    (M.rot⁻¹ * M.flip).injective.mem_periodicPts _
  have hb := minimalPeriod_pos_of_mem_periodicPts hfd
  have hx' : ι x = (M.rot⁻¹ * M.flip * Equiv.swap d (M.flip d))^[
      minimalPeriod (M.rot⁻¹ * M.flip) (M.flip d) + 1] d := by
    rw [iterate_succ_apply', iterate_mul_swap_minimalPeriod _ hfd hsc, hx,
      Equiv.Perm.mul_apply (M.rot⁻¹ * M.flip), Equiv.swap_apply_right]
  have hmem : ∀ (u v : D), u ∈ periodicPts (M.rot⁻¹ * M.flip) →
      ¬ (M.rot⁻¹ * M.flip).SameCycle u v →
      ∀ a ∈ (List.iterate (M.rot⁻¹ * M.flip) u (minimalPeriod (M.rot⁻¹ * M.flip) u)).tail,
        a ≠ u ∧ a ≠ v := by
    intro u v hu huv a ha
    refine ⟨ne_of_mem_tail_iterate hu ha, ?_⟩
    rintro rfl
    obtain ⟨i, -, hi⟩ := List.mem_iterate.1 (List.mem_of_mem_tail ha)
    exact huv ⟨(i : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hi]⟩
  have hkeep : ∀ (l : List D), (∀ a ∈ l, a ≠ d ∧ a ≠ M.flip d) →
      l.filter (· ∈ Set.range ι) = l := by
    intro l hl
    exact List.filter_eq_self.2 fun a ha =>
      decide_eq_true (h.exists_eq (hl a ha).1 (hl a ha).2)
  have hdrop : ∀ a, (a = d ∨ a = M.flip d) → ¬ (decide (a ∈ Set.range ι) = true) := by
    rintro a ha
    rw [decide_eq_true_eq]
    rintro ⟨y, rfl⟩
    rcases ha with ha | ha
    · exact h.ne_left y ha
    · exact h.ne_right y ha
  have hlen : (d :: (List.iterate (M.rot⁻¹ * M.flip) (M.flip d)
      (minimalPeriod (M.rot⁻¹ * M.flip) (M.flip d))).tail ++ [M.flip d]).length =
      minimalPeriod (M.rot⁻¹ * M.flip) (M.flip d) + 1 := by
    simp only [List.length_append, List.length_cons, List.length_tail, List.length_iterate,
      List.length_nil]
    omega
  have hsplit : ∀ (l₁ l₂ : List D), d :: l₁ ++ M.flip d :: l₂ = (d :: l₁ ++ [M.flip d]) ++ l₂ :=
    fun l₁ l₂ => by simp
  rw [map_iterate_of_firstReturn _ _ ι h.injective h.faceStep_firstReturn, hx',
    minimalPeriod_apply_iterate
      ((M.rot⁻¹ * M.flip * Equiv.swap d (M.flip d)).injective.mem_periodicPts d),
    iterate_iterate_minimalPeriod, minimalPeriod_mul_swap _ hd hfd hsc,
    iterate_mul_swap _ hd hfd hsc, hsplit,
    ← hlen, List.rotate_append_length_eq, List.filter_append, List.filter_append,
    hkeep _ (hmem d (M.flip d) hd hsc),
    List.filter_cons_of_neg (p := fun y => decide (y ∈ Set.range ι)) (hdrop d (Or.inl rfl)),
    hkeep _ fun a ha => (hmem (M.flip d) d hfd (fun hc => hsc hc.symm) a ha).symm,
    List.filter_cons_of_neg (p := fun y => decide (y ∈ Set.range ι)) (hdrop _ (Or.inr rfl)),
    List.filter_nil, List.append_nil]

/-- The new face made by erasing an edge has a dart from which its boundary walk is the walk of
the face on one side of the edge, without the erased dart, followed by the walk of the face on the
other side, without the other erased dart. -/
theorem IsEdgeErasure.exists_map_iterate_faceStep (h : M.IsEdgeErasure M' ι d) :
    ∃ x : D',
      (List.iterate (M'.rot⁻¹ * M'.flip) x (minimalPeriod (M'.rot⁻¹ * M'.flip) x)).map ι =
        (List.iterate (M.rot⁻¹ * M.flip) d (minimalPeriod (M.rot⁻¹ * M.flip) d)).tail ++
          (List.iterate (M.rot⁻¹ * M.flip) (M.flip d)
            (minimalPeriod (M.rot⁻¹ * M.flip) (M.flip d))).tail := by
  have hsc : ¬ (M.rot⁻¹ * M.flip).SameCycle d (M.flip d) := fun hc =>
    h.face_ne ((M.face_eq_iff _ _).2 hc)
  by_cases hφ : (M.rot⁻¹ * M.flip) d = d
  · have hW : minimalPeriod (M.rot⁻¹ * M.flip) d = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 hφ
    have hne : (M.rot⁻¹ * M.flip) (M.flip d) ≠ M.flip d := by
      intro hc
      have h1 : M.rot d = M.flip d := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hφ
        exact hφ.symm
      have h2 : M.rot (M.flip d) = d := by
        rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_eq_iff_eq] at hc
        exact hc.symm
      have h3 : ∀ i : ℕ, (M.rot ^ i) d = d ∨ (M.rot ^ i) d = M.flip d := by
        intro i
        induction i with
        | zero => exact Or.inl rfl
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with ih | ih
          · exact Or.inr (by rw [ih, h1])
          · exact Or.inl (by rw [ih, h2])
      obtain ⟨x, hx⟩ := h.vert_surjective (M.vert d)
      obtain ⟨i, hi⟩ := ((M.vert_eq_iff d (ι x)).1 hx.symm).exists_nat_pow_eq
      rcases h3 i with h4 | h4
      · exact h.ne_left x (hi.symm.trans h4)
      · exact h.ne_right x (hi.symm.trans h4)
    have hne' : (M.rot⁻¹ * M.flip) (M.flip d) ≠ d := fun hc =>
      hsc (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hc⟩)
    obtain ⟨x, hx⟩ := h.exists_eq hne' hne
    refine ⟨x, ?_⟩
    have hx' := h.symm.map_iterate_faceStep x hx
    rw [M.flip_flip] at hx'
    rw [hx', hW]
    simp [List.iterate]
  · have hne : (M.rot⁻¹ * M.flip) d ≠ M.flip d := fun hc => hsc ⟨1, by rw [zpow_one]; exact hc⟩
    obtain ⟨x, hx⟩ := h.exists_eq hφ hne
    exact ⟨x, h.map_iterate_faceStep x hx⟩

end EdgeErasure

section VertexErasure

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- In a map with a vertex of valency two at the dart `d`, the boundary walk of a face passes
from the other end of the edge of `d` to the second dart `rot d` at the vertex. -/
theorem IsVertexErasure.faceStep_flip (h : M.IsVertexErasure M' ι d) :
    (M.rot⁻¹ * M.flip) (M.flip d) = M.rot d := by
  rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_eq_iff_eq, h.rot_rot]

/-- The boundary walk of a face passes from the other end of the edge of the dart that follows
`d` at its vertex to `d`. -/
theorem faceStep_flip_rot (M : CombinatorialMapB D V E F) (d : D) :
    (M.rot⁻¹ * M.flip) (M.flip (M.rot d)) = d := by
  rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_eq_iff_eq]

/-- Erasing a vertex of valency two leaves the two erased darts out of the boundary walk of
each face. -/
theorem IsVertexErasure.map_iterate_faceStep (h : M.IsVertexErasure M' ι d)
    [DecidablePred (· ∈ Set.range ι)] (x : D') :
    (List.iterate (M'.rot⁻¹ * M'.flip) x (minimalPeriod (M'.rot⁻¹ * M'.flip) x)).map ι =
      (List.iterate (M.rot⁻¹ * M.flip) (ι x)
        (minimalPeriod (M.rot⁻¹ * M.flip) (ι x))).filter (· ∈ Set.range ι) :=
  map_iterate_of_firstReturn _ _ ι h.injective h.faceStep_firstReturn x

end VertexErasure

end CombinatorialMapB
