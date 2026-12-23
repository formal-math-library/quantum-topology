/-
The cycles of a permutation as a list of words.
-/
import Canon.Lemmas.ChainFactorization.Cellular.FormPerm
import Mathlib.Data.List.Rotate
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The cycles of a permutation as words

The cycles of a permutation of a finite set are written as words, with a letter for each point.
They are unique up to the order of the words and the first letter of each.

## Main definition and results

* `ChainFactorization.IsCycleWords`: words that list cycles of a map.
* `ChainFactorization.exists_isCycleWords`: every permutation of a finite set has them.
* `ChainFactorization.exists_perm_isCycleWords`: all words without repeated letters are such.
* `ChainFactorization.IsCycleWords.exists_forall₂_isRotated`: they are unique.
-/

namespace ChainFactorization

variable {X : Type*}

/-- The words `W` list the cycles of `f`: they are not empty, no letter occurs twice and the image
of a letter is the next letter of its word, in cyclic order. -/
structure IsCycleWords (f : X → X) (W : List (List X)) : Prop where
  nodup : W.flatten.Nodup
  ne_nil : ∀ u ∈ W, u ≠ []
  apply_getElem : ∀ u ∈ W, ∀ (i : ℕ) (h : i < u.length),
    f u[i] = u[(i + 1) % u.length]'(Nat.mod_lt _ (i.zero_le.trans_lt h))

namespace IsCycleWords

variable {f : X → X} {W W' : List (List X)}

theorem nodup_word (h : IsCycleWords f W) {u : List X} (hu : u ∈ W) : u.Nodup :=
  (List.nodup_flatten.1 h.nodup).1 u hu

/-- The letters of a word are the iterated images of the first one. -/
theorem getElem_eq_iterate (h : IsCycleWords f W) {u : List X} (hu : u ∈ W) (i : ℕ)
    (hi : i < u.length) : u[i] = f^[i] (u[0]'(i.zero_le.trans_lt hi)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih (by omega), h.apply_getElem u hu i (by omega)]
    simp only [Nat.mod_eq_of_lt hi]

/-- After as many steps as it has letters a word returns to its first letter. -/
theorem iterate_length (h : IsCycleWords f W) {u : List X} (hu : u ∈ W) (h0 : 0 < u.length) :
    f^[u.length] u[0] = u[0] := by
  obtain ⟨n, hn⟩ : ∃ n, u.length = n + 1 := ⟨u.length - 1, by omega⟩
  have := h.apply_getElem u hu n (by omega)
  rw [h.getElem_eq_iterate hu n (by omega), ← Function.iterate_succ_apply' f] at this
  simpa [hn] using this

/-- Words of the same map with the same first letter are equal. -/
theorem eq_of_getElem_zero (h : IsCycleWords f W) (h' : IsCycleWords f W') {u u' : List X}
    (hu : u ∈ W) (hu' : u' ∈ W') (h0 : 0 < u.length) (h0' : 0 < u'.length) (e : u[0] = u'[0]) :
    u = u' := by
  have key : ∀ {W W' : List (List X)} (_ : IsCycleWords f W) (_ : IsCycleWords f W')
      {u u' : List X} (_ : u ∈ W) (_ : u' ∈ W') (h0 : 0 < u.length) (h0' : 0 < u'.length),
      u[0] = u'[0] → u'.length ≤ u.length := by
    intro W W' h h' u u' hu hu' h0 h0' e
    by_contra! hlt
    have h₁ := h'.getElem_eq_iterate hu' u.length hlt
    rw [← e, h.iterate_length hu h0, e] at h₁
    exact h0.ne' ((h'.nodup_word hu').getElem_inj_iff.1 h₁)
  refine List.ext_getElem (le_antisymm (key h' h hu' hu h0' h0 e.symm) (key h h' hu hu' h0 h0' e))
    fun i hi hi' => ?_
  rw [h.getElem_eq_iterate hu i hi, h'.getElem_eq_iterate hu' i hi', e]

/-- The words may be listed in another order. -/
theorem of_perm (h : IsCycleWords f W) (p : W.Perm W') : IsCycleWords f W' where
  nodup := p.flatten.nodup_iff.1 h.nodup
  ne_nil u hu := h.ne_nil u (p.mem_iff.2 hu)
  apply_getElem u hu := h.apply_getElem u (p.mem_iff.2 hu)

theorem of_cons {u : List X} (h : IsCycleWords f (u :: W)) : IsCycleWords f W where
  nodup := (List.nodup_append.1 h.nodup).2.1
  ne_nil v hv := h.ne_nil v (List.mem_cons_of_mem _ hv)
  apply_getElem v hv := h.apply_getElem v (List.mem_cons_of_mem _ hv)

/-- A word may begin with any of its letters. -/
theorem rotate {u : List X} (h : IsCycleWords f (u :: W)) (n : ℕ) :
    IsCycleWords f (u.rotate n :: W) where
  nodup := ((u.rotate_perm n).append_right W.flatten).nodup_iff.2 h.nodup
  ne_nil v hv := by
    rcases List.mem_cons.1 hv with rfl | hv
    · simpa using h.ne_nil u List.mem_cons_self
    · exact h.ne_nil v (List.mem_cons_of_mem _ hv)
  apply_getElem v hv i hi := by
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [List.getElem_rotate, List.getElem_rotate, h.apply_getElem u List.mem_cons_self]
      congr 1
      simp only [List.length_rotate, Nat.mod_add_mod]
      congr 1
      omega
    · exact h.apply_getElem v (List.mem_cons_of_mem _ hv) i hi

/-- **The cycles of a map are unique** up to their order and the first letters. -/
theorem exists_forall₂_isRotated : ∀ {W W' : List (List X)}, IsCycleWords f W →
    IsCycleWords f W' → W.flatten.Perm W'.flatten →
      ∃ W'' : List (List X), W''.Perm W' ∧ List.Forall₂ (· ~r ·) W W''
  | [], W', _, h', p => by
    refine ⟨[], ?_, .nil⟩
    rcases W' with _ | ⟨u, W'⟩
    · exact .refl _
    · have hu := h'.ne_nil u List.mem_cons_self
      simp only [List.flatten_nil, List.nil_perm, List.flatten_cons, List.append_eq_nil_iff] at p
      exact absurd p.1 hu
  | u :: W, W', h, h', p => by
    have h0 : 0 < u.length := List.length_pos_iff.2 (h.ne_nil u List.mem_cons_self)
    have hx : u[0] ∈ W'.flatten := p.mem_iff.1 (List.mem_append_left _ (List.getElem_mem h0))
    obtain ⟨v, hv, hxv⟩ := List.mem_flatten.1 hx
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hv
    have pm : (A ++ v :: B).Perm (v :: (A ++ B)) := List.perm_middle
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hxv
    have h₁ := (h'.of_perm pm).rotate i
    have huv : u = v.rotate i :=
      h.eq_of_getElem_zero h₁ List.mem_cons_self List.mem_cons_self h0 (by simpa using by omega)
        (by rw [List.getElem_rotate]; simp [Nat.mod_eq_of_lt hi, e])
    have pu : u.Perm v := huv ▸ v.rotate_perm i
    have p₁ : W.flatten.Perm (A ++ B).flatten :=
      (List.perm_append_left_iff u).1 ((p.trans pm.flatten).trans
        (pu.symm.append_right (A ++ B).flatten))
    obtain ⟨W'', q, r⟩ := exists_forall₂_isRotated h.of_cons h₁.of_cons p₁
    exact ⟨v :: W'', (q.cons v).trans pm.symm, .cons (List.IsRotated.symm ⟨i, huv.symm⟩) r⟩

/-- The letters are kept by the map. -/
theorem apply_mem (h : IsCycleWords f W) {x : X} (hx : x ∈ W.flatten) : f x ∈ W.flatten := by
  obtain ⟨u, hu, hxu⟩ := List.mem_flatten.1 hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxu
  rw [h.apply_getElem u hu i hi]
  exact List.mem_flatten.2 ⟨u, hu, List.getElem_mem _⟩

theorem iterate_mem (h : IsCycleWords f W) {x : X} (hx : x ∈ W.flatten) (n : ℕ) :
    f^[n] x ∈ W.flatten := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.apply_mem ih

/-- The cycle of a periodic point is added to those that do not contain it. -/
theorem cons_cycle (h : IsCycleWords f W) {x : X} (hx : x ∈ Function.periodicPts f)
    (hxW : x ∉ W.flatten) :
    IsCycleWords f ((List.range (Function.minimalPeriod f x)).map (fun i => f^[i] x) :: W) where
  nodup := by
    refine List.nodup_append.2 ⟨?_, h.nodup, ?_⟩
    · refine List.nodup_range.map_on fun i hi j hj e => ?_
      exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hj) e
    · rintro _ hy z hz rfl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      refine hxW ?_
      have := h.iterate_mem hz (Function.minimalPeriod f x - i)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (List.mem_range.1 hi).le,
        Function.iterate_minimalPeriod] at this
  ne_nil v hv := by
    rcases List.mem_cons.1 hv with rfl | hv
    · simpa using (Function.minimalPeriod_pos_of_mem_periodicPts hx).ne'
    · exact h.ne_nil v hv
  apply_getElem v hv i hi := by
    rcases List.mem_cons.1 hv with rfl | hv
    · simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      rw [← Function.iterate_succ_apply' f, Function.iterate_mod_minimalPeriod_eq]
    · exact h.apply_getElem v hv i hi

end IsCycleWords

/-- Words without repeated letters are cycles of a permutation. -/
theorem exists_perm_isCycleWords {W : List (List X)} (hW : W.flatten.Nodup)
    (h : ∀ u ∈ W, u ≠ []) : ∃ π : Equiv.Perm X, IsCycleWords π W := by
  classical
  refine ⟨(W.map List.formPerm).prod, hW, h, fun u hu i hi => ?_⟩
  rw [prod_formPerm_apply_of_mem hW hu (List.getElem_mem hi),
    List.formPerm_apply_getElem _ ((List.nodup_flatten.1 hW).1 u hu) i hi]

/-- A permutation of a finite set has cycles. -/
theorem exists_isCycleWords [Finite X] (π : Equiv.Perm X) :
    ∃ W : List (List X), IsCycleWords π W ∧ ∀ x, x ∈ W.flatten := by
  have key : ∀ l : List X, ∃ W : List (List X), IsCycleWords π W ∧ ∀ x ∈ l, x ∈ W.flatten := by
    intro l
    induction l with
    | nil => exact ⟨[], ⟨List.nodup_nil, by simp, by simp⟩, by simp⟩
    | cons x l ih =>
      obtain ⟨W, hW, hl⟩ := ih
      by_cases hx : x ∈ W.flatten
      · exact ⟨W, hW, List.forall_mem_cons.2 ⟨hx, hl⟩⟩
      · have hp : x ∈ Function.periodicPts π := π.injective.mem_periodicPts x
        refine ⟨_, hW.cons_cycle hp hx, List.forall_mem_cons.2 ⟨?_, fun y hy => ?_⟩⟩
        · exact List.mem_append_left _ (List.mem_map.2
            ⟨0, List.mem_range.2 (Function.minimalPeriod_pos_of_mem_periodicPts hp), rfl⟩)
        · exact List.mem_append_right _ (hl y hy)
  have := Fintype.ofFinite X
  obtain ⟨W, hW, hx⟩ := key (Finset.univ : Finset X).toList
  exact ⟨W, hW, fun x => hx x (Finset.mem_toList.2 (Finset.mem_univ x))⟩

end ChainFactorization
