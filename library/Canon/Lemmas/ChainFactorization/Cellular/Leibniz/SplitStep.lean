/-
The boundary steps after a component has been split.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleStates
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Opening

/-!
# The boundary steps after a split

When a component with word `U ++ V` in cyclic order becomes `U ++ [a]` and `V ++ [b]`, joined by a
node from `a` to `b`, the boundary step changes by putting `b` after the last slot of `U` and `a`
after the last slot of `b :: V`; so a circle gets `b` and `a` put in at those places.

* `ChainFactorization.boundaryStep_split`: the new step.
* `ChainFactorization.IsCircleList.refineAfter`: a circle with a new place.
-/

universe u

namespace ChainFactorization

open List CellItem

/-- A letter put behind another in a cyclic word. -/
theorem formPerm_insert {X Y : List ℕ} {u n : ℕ} (h : (X ++ u :: n :: Y).Nodup) :
    (X ++ u :: n :: Y).formPerm = (X ++ u :: Y).formPerm * Equiv.swap u n := by
  have h' : (X ++ u :: Y).Nodup :=
    h.sublist ((List.Sublist.refl X).append ((List.sublist_cons_self n Y).cons_cons u))
  rw [formPerm_eq_of_isRotated h (isRotated_append (l := X) (l' := u :: n :: Y)),
    formPerm_eq_of_isRotated h' (isRotated_append (l := X) (l' := u :: Y))]
  have hZ : (u :: n :: (Y ++ X)).Nodup := by
    simpa using (List.perm_append_comm (l₁ := X) (l₂ := u :: n :: Y)).nodup_iff.1 h
  simp only [List.cons_append, nodup_cons, List.mem_cons, not_or] at hZ ⊢
  have hmap : (u :: (Y ++ X)).map (Equiv.swap u n) = n :: (Y ++ X) := by
    rw [List.map_cons, Equiv.swap_apply_left]
    exact congrArg _ ((map_congr_left fun v hv => Equiv.swap_apply_of_ne_of_ne
      (fun e : v = u => hZ.1.2 (e ▸ hv))
      (fun e : v = n => hZ.2.1 (e ▸ hv))).trans (map_id _))
  refine Equiv.ext fun x => ?_
  rw [formPerm_cons_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hmap]
  conv_lhs => rw [show x = Equiv.swap u n (Equiv.swap u n x) by simp]
  rw [formPerm_map_apply (Equiv.injective _), Equiv.swap_apply_self]

/-- Two cyclic words joined at the places of `a` and `b`. -/
theorem formPerm_join : ∀ (U V : List ℕ) {a b : ℕ}, (a :: (U ++ b :: V)).Nodup →
    (a :: (U ++ b :: V)).formPerm = Equiv.swap a b * (a :: U).formPerm * (b :: V).formPerm
  | [], V, a, b, _ => by simp [formPerm_cons_cons]
  | u :: U, V, a, b, h => by
    rw [List.cons_append, formPerm_cons_cons, formPerm_join U V (List.nodup_cons.1 h).2,
      formPerm_cons_cons]
    simp only [← mul_assoc]
    congr 2
    simp only [List.cons_append, nodup_cons, List.mem_cons, List.mem_append, not_or] at h
    refine Equiv.ext fun x => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> grind

/-- **The step of a split component**: the node composed with the two new cyclic words. -/
theorem swap_mul_formPerm_split {U V : List ℕ} {a b : ℕ} (hU : U ≠ [])
    (h : (U ++ b :: V ++ [a]).Nodup) :
    Equiv.swap a b * (U ++ [a]).formPerm * (V ++ [b]).formPerm =
      (U ++ V).formPerm * Equiv.swap (U.getLast hU) b *
        Equiv.swap ((b :: V).getLast (cons_ne_nil _ _)) a := by
  obtain ⟨X, u, rfl⟩ : ∃ X u, U = X ++ [u] :=
    ⟨U.dropLast, U.getLast hU, (dropLast_append_getLast hU).symm⟩
  obtain ⟨Y, v, hY⟩ : ∃ Y v, b :: V = Y ++ [v] :=
    ⟨_, _, (dropLast_append_getLast (cons_ne_nil b V)).symm⟩
  have hv : (b :: V).getLast (cons_ne_nil _ _) = v := by simp [hY]
  have e₁ : (X ++ u :: b :: V).Nodup := h.sublist (by simp)
  rw [List.getLast_append_singleton, hv]
  have ha : (X ++ [u] ++ [a]).Nodup :=
    h.sublist ((List.sublist_append_left _ _).append (List.Sublist.refl [a]))
  have hb : (V ++ [b]).Nodup :=
    (List.perm_append_singleton b V).nodup_iff.2
      (h.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ [a])))
  rw [formPerm_eq_of_isRotated ha (isRotated_append (l := X ++ [u]) (l' := [a])),
    formPerm_eq_of_isRotated hb (isRotated_append (l := V) (l' := [b]))]
  have hn : (a :: (X ++ [u] ++ b :: V)).Nodup :=
    (List.perm_append_singleton a _).nodup_iff.1 h
  simp only [List.cons_append, List.nil_append] at hn ⊢
  rw [← formPerm_join (X ++ [u]) V hn]
  have hx : (X ++ [u]) ++ V = X ++ u :: V := by simp
  rw [hx, ← formPerm_insert e₁]
  have hva : ((X ++ [u] ++ Y) ++ v :: a :: []).Nodup := by
    simpa [hY] using h
  have hw : X ++ u :: b :: V = (X ++ [u] ++ Y) ++ [v] := by simp [← hY]
  rw [hw, ← formPerm_insert hva]
  refine formPerm_eq_of_isRotated hn ?_
  have := isRotated_append (l := [a]) (l' := X ++ [u] ++ (b :: V))
  simpa [hY] using this

variable {L : Type u} {W CI OI OO : Type}

/-- **The boundary step after a split.** -/
theorem boundaryStep_split {a b : ℕ} {g z rest : List (CellItem L W CI OI OO)}
    {y stay D : CellItem L W CI OI OO} {U V : List ℕ} (hg : g.Perm (y :: rest))
    (hz : z.Perm (stay :: D :: .edge a b :: rest)) (hy : y.ends = []) (hstay : stay.ends = [])
    (hD : D.ends = []) (hU : U ≠ []) (hyw : y.word.map Prod.fst ~r U ++ V)
    (hsw : stay.word.map Prod.fst ~r U ++ [a]) (hDw : D.word.map Prod.fst ~r V ++ [b])
    (hn : (itemSlots z).Nodup) (he : (z.flatMap CellItem.ends).Nodup) :
    boundaryStep z = boundaryStep g * Equiv.swap (U.getLast hU) b *
      Equiv.swap ((b :: V).getLast (cons_ne_nil _ _)) a := by
  set R := rest.map fun x => x.word.map Prod.fst with hR
  have hfl : (itemSlots z).Perm (stay.word.map Prod.fst ++ (D.word.map Prod.fst ++
      itemSlots rest)) := by
    refine ((hz.flatMap_right CellItem.word).map Prod.fst).trans (Perm.of_eq ?_)
    simp [itemSlots, CellItem.word]
  have hn' : (stay.word.map Prod.fst ++ (D.word.map Prod.fst ++ itemSlots rest)).Nodup :=
    hfl.nodup_iff.1 hn
  obtain ⟨hs₁, hs₂, hs₃⟩ := nodup_append.1 hn'
  obtain ⟨hd₁, hd₂, hd₃⟩ := nodup_append.1 hs₂
  have hflip : ∀ {x : CellItem L W CI OI OO}, x.ends = [] → x.flip = 1 := fun {x} h => by
    cases x <;> simp [CellItem.ends] at h <;> rfl
  have hnewa : a ∈ stay.word.map Prod.fst := hsw.mem_iff.2 (by simp)
  have hnewb : b ∈ D.word.map Prod.fst := hDw.mem_iff.2 (by simp)
  have hyn : (y.word.map Prod.fst).Nodup := by
    rw [hyw.perm.nodup_iff]
    have h₁ : (U ++ [a] ++ (V ++ [b])).Nodup :=
      ((hsw.perm.append hDw.perm).nodup_iff).1 (hn'.sublist
        ((List.Sublist.refl _).append (sublist_append_left _ _)))
    exact h₁.sublist ((sublist_append_left U [a]).append (sublist_append_left V [b]))
  have hUVn : (U ++ b :: V ++ [a]).Nodup := by
    have h₁ : (U ++ [a] ++ (V ++ [b])).Nodup :=
      ((hsw.perm.append hDw.perm).nodup_iff).1 (hn'.sublist
        ((List.Sublist.refl _).append (sublist_append_left _ _)))
    refine (Perm.nodup_iff ?_).2 h₁
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have hyrest : (itemSlots (y :: rest)).Nodup := by
    rw [itemSlots_cons, nodup_append]
    refine ⟨hyn, hd₂, fun x hx v hv => ?_⟩
    rcases mem_append.1 (hyw.mem_iff.1 hx) with hm | hm
    · exact hs₃ x (hsw.mem_iff.2 (mem_append_left _ hm)) v (mem_append_right _ hv)
    · exact hd₃ x (hDw.mem_iff.2 (mem_append_left _ hm)) v hv
  -- the next slots
  have hnz : nextSlot z = (R.map formPerm).prod * ((U ++ [a]).formPerm * (V ++ [b]).formPerm) := by
    have e := prod_formPerm_perm
      (ws := z.map fun x => x.word.map Prod.fst)
      (ws' := R ++ [stay.word.map Prod.fst, D.word.map Prod.fst, []]) (by
        refine (hz.map _).trans ?_
        simp only [map_cons, CellItem.word, map_nil]
        exact (List.perm_append_comm (l₁ := R)
          (l₂ := [stay.word.map Prod.fst, D.word.map Prod.fst, []])).symm)
      (by rwa [← itemSlots_eq_flatten])
    rw [nextSlot, show (z.map fun x => (x.word.map Prod.fst).formPerm) =
      (z.map fun x => x.word.map Prod.fst).map formPerm by rw [map_map]; rfl, e]
    simp [formPerm_eq_of_isRotated hs₁ hsw, formPerm_eq_of_isRotated hd₁ hDw]
  have hng : nextSlot g = (R.map formPerm).prod * (U ++ V).formPerm := by
    have hgn : (itemSlots g).Nodup := ((hg.flatMap_right CellItem.word).map Prod.fst).nodup_iff.2
      hyrest
    have e := prod_formPerm_perm (ws := g.map fun x => x.word.map Prod.fst)
      (ws' := R ++ [y.word.map Prod.fst]) (by
        refine (hg.map _).trans ?_
        simp only [map_cons]
        exact (List.perm_append_singleton _ R).symm)
      (by rwa [← itemSlots_eq_flatten])
    rw [nextSlot, show (g.map fun x => (x.word.map Prod.fst).formPerm) =
      (g.map fun x => x.word.map Prod.fst).map formPerm by rw [map_map]; rfl, e]
    simp [formPerm_eq_of_isRotated hyn hyw]
  -- the opposite slots
  have hoz : oppositeEnd z = oppositeEnd rest * Equiv.swap a b := by
    have e := prod_formPerm_perm (ws := z.map CellItem.ends)
      (ws' := rest.map CellItem.ends ++ [stay.ends, D.ends, [a, b]]) (by
        refine (hz.map _).trans ?_
        simp only [map_cons, CellItem.ends]
        exact (List.perm_append_comm (l₁ := rest.map CellItem.ends)
          (l₂ := [stay.ends, D.ends, [a, b]])).symm)
      (by rwa [← List.flatMap_def])
    rw [oppositeEnd, oppositeEnd, show z.map CellItem.flip = (z.map CellItem.ends).map formPerm by
      rw [map_map]; exact map_congr_left fun x _ => flip_eq_formPerm x, e]
    simp [hstay, hD, show rest.map CellItem.flip = (rest.map CellItem.ends).map formPerm by
      rw [map_map]; exact map_congr_left fun x _ => flip_eq_formPerm x]
  have hog : oppositeEnd g = oppositeEnd rest := by
    have hze := (hz.flatMap_right CellItem.ends).nodup_iff.1 he
    simp only [flatMap_cons, hstay, hD, nil_append] at hze
    have hge : (g.flatMap CellItem.ends).Nodup := by
      refine (hg.flatMap_right CellItem.ends).nodup_iff.2 ?_
      rw [flatMap_cons, hy, nil_append]
      exact hze.sublist (sublist_append_right _ _)
    have e := prod_formPerm_perm (ws := g.map CellItem.ends) (ws' := [] :: rest.map CellItem.ends)
      ((hg.map _).trans (by rw [map_cons, hy])) (by rwa [← List.flatMap_def])
    rw [oppositeEnd, oppositeEnd, show g.map CellItem.flip = (g.map CellItem.ends).map formPerm by
      rw [map_map]; exact map_congr_left fun x _ => flip_eq_formPerm x, e]
    simp [show rest.map CellItem.flip = (rest.map CellItem.ends).map formPerm by
      rw [map_map]; exact map_congr_left fun x _ => flip_eq_formPerm x]
  have hcomm : Equiv.swap a b * (R.map formPerm).prod = (R.map formPerm).prod * Equiv.swap a b := by
    have hfix : ∀ x, x = a ∨ x = b → (R.map formPerm).prod x = x := fun x hx => by
      refine prod_formPerm_apply_of_notMem fun hm => ?_
      rw [hR, ← itemSlots_eq_flatten] at hm
      rcases hx with rfl | rfl
      · exact hs₃ x hnewa x (mem_append_right _ hm) rfl
      · exact hd₃ x hnewb x hm rfl
    rw [Equiv.mul_swap_eq_swap_mul, hfix a (.inl rfl), hfix b (.inr rfl)]
  rw [boundaryStep, boundaryStep, hnz, hng, hoz, hog]
  calc oppositeEnd rest * Equiv.swap a b *
        ((R.map formPerm).prod * ((U ++ [a]).formPerm * (V ++ [b]).formPerm))
      = oppositeEnd rest * (R.map formPerm).prod *
        (Equiv.swap a b * (U ++ [a]).formPerm * (V ++ [b]).formPerm) := by
        simp only [← mul_assoc]
        rw [mul_assoc (oppositeEnd rest) (Equiv.swap a b), hcomm, ← mul_assoc]
    _ = _ := by rw [swap_mul_formPerm_split hU hUVn]; simp only [mul_assoc]

/-- **A circle with a new place.** -/
theorem IsCircleList.refineAfter {f : Equiv.Perm ℕ} {s : ℕ} {C : List ℕ}
    (h : IsCircleList f s C) {k n : ℕ} (hn : n ∉ C) (hfn : f n = n) :
    IsCircleList (f * Equiv.swap k n) s (refineAfter k n C) := by
  by_cases hk : k ∈ C
  · obtain ⟨X, Y, hC⟩ := append_of_mem hk
    subst hC
    have hnd : (X ++ k :: n :: Y).Nodup := by
      have hp : (X ++ k :: n :: Y).Perm (n :: (X ++ k :: Y)) := by
        have := List.perm_middle (l₁ := X ++ [k]) (l₂ := Y) (a := n)
        simpa using this
      exact hp.nodup_iff.2 (List.nodup_cons.2 ⟨hn, h.nodup⟩)
    rw [refineAfter_split h.nodup]
    refine ⟨?_, hnd, fun x hx => ?_⟩
    · obtain ⟨C', hC'⟩ := h.head
      cases X with
      | nil => exact ⟨n :: Y, by simp at hC' ⊢; exact hC'.1⟩
      | cons x X => exact ⟨X ++ k :: n :: Y, by simp at hC' ⊢; exact hC'.1⟩
    · rw [formPerm_insert hnd, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      by_cases hxk : x = k
      · subst hxk
        rw [Equiv.swap_apply_left, hfn, formPerm_apply_of_notMem hn]
      · by_cases hxn : x = n
        · subst hxn
          rw [Equiv.swap_apply_right]
          exact h.step _ hk
        · rw [Equiv.swap_apply_of_ne_of_ne hxk hxn]
          refine h.step _ ?_
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          tauto
  · rw [refineAfter_of_notMem hk]
    exact h.congr fun x hx => by
      rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (fun e : x = k => hk (e ▸ hx)) fun e : x = n => hn (e ▸ hx)]

end ChainFactorization
