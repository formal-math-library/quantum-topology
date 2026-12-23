/-
Units of an open theory.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Differential

/-!
# The units of an open theory

A unit feeding a disc with three slots is a strip, a unit feeding a larger disc is zero; so the
units of an open theory are neutral for the binary operations and kill the higher ones.

* `unit_join`: a unit feeding a disc beside intervals.
* `mult_unit_right`, `mult_unit_left`, `mult_unit_higher`: the laws of the extended category.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory CellList

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The identity beside intervals. -/
theorem appendInv_tensorHom_id (α β : List (L × L)) :
    appendInv α β ≫ tensorHom (𝟙 (openObject α : Open K d L)) (𝟙 (openObject β)) ≫
      appendHom α β = 𝟙 (openObject (α ++ β) : Open K d L) := by
  rw [tensorHom_id, Category.id_comp, appendInv_appendHom]

/-- A morphism that is the identity, beside intervals. -/
theorem beside_id (α : List (L × L)) {γ : List (L × L)}
    {f : (openObject γ : Open K d L) ⟶ openObject γ} (hf : f = 𝟙 _)
    {p : α ++ γ = α ++ γ} :
    permHom (IntervalPerm.ofEq p) ≫ appendInv α γ ≫
        tensorHom (𝟙 (openObject α : Open K d L)) f ≫ appendHom α γ =
      𝟙 (openObject (α ++ γ) : Open K d L) := by
  subst hf
  rw [appendInv_tensorHom_id, Category.comp_id,
    show IntervalPerm.ofEq p = IntervalPerm.refl _ from IntervalPerm.ext_pos fun _ => rfl,
    permHom_refl]

/-- A morphism that is zero, beside intervals. -/
theorem beside_zero (α : List (L × L)) {β γ δ : List (L × L)}
    (σ : IntervalPerm β (α ++ γ)) {f : (openObject γ : Open K d L) ⟶ openObject δ}
    (hf : f = 0) :
    permHom σ ≫ appendInv α γ ≫ tensorHom (𝟙 (openObject α : Open K d L)) f
        ≫ appendHom α δ =
      (0 : (openObject β : Open K d L) ⟶ openObject (α ++ δ)) := by
  subst hf
  simp

/-- The strip of one interval. -/
theorem strip_hom (a b : L) :
    (𝟙 (openObject [(a, b)] : Open K d L) : (openObject [(a, b)] : Open K d L) ⟶ _).hom =
      chainClass K d ([.disc [(0, some b), (2, some a)], .openOut ⟨0, Nat.one_pos⟩ 2,
        .openIn ⟨0, Nat.one_pos⟩ 0]
          : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)])) :=
  rfl

/-- A unit at the second of the incoming intervals of a disc with three slots. -/
theorem joinHom_unit_right (a b : L) (hh) :
    (joinHom (.unit b) (.mult [a, b, b] (by simp)) [(a, b)] [] hh :
      (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b)]) = 𝟙 _ := by
  refine InducedCategory.hom_ext ?_
  obtain ⟨hj, hs⟩ := joinHom_hom (K := K) (d := d) (Disc.unit b) (.mult [a, b, b] (by simp))
    [(a, b)] [] hh
  refine hj.trans (Eq.trans ?_ (strip_hom a b).symm)
  let G : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.disc [(2, some b)], .edge 3 2]
  let I : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.openIn ⟨0, Nat.one_pos⟩ 1]
  let O : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.openOut ⟨0, Nat.one_pos⟩ 5]
  let H : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.disc [(1, some b), (3, some b), (5, some a)]]
  have hj₀ : joinCell (Disc.unit b) (.mult [a, b, b] (by simp)) [(a, b)] [] =
      (H ++ O) ++ (G ++ I) :=
    rfl
  have hG : CellList.degree G d = 0 := by
    simp [G, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  have hsur : IsNodal (G ++ ([.disc [(3, some b), (5, some a), (1, some b)]] ++ (O ++ I))) := by
    have h₁ : IsNodal (G ++
        ([.disc ([(1, some b)] ++ [(3, some b), (5, some a)])] ++ (O ++ I))) := by
      refine hs.of_perm ?_
      show ((H ++ O) ++ (G ++ I)).Perm (G ++ (H ++ (O ++ I)))
      rw [← List.append_assoc, ← List.append_assoc H, ← List.append_assoc G]
      exact List.Perm.append_right I List.perm_append_comm
    exact h₁.rotate_append (pre := G) (post := O ++ I) (u := [(1, some b)])
      (v := [(3, some b), (5, some a)])
  refine Eq.trans (congrArg (chainClass K d) hj₀) ?_
  refine Eq.trans (congrArg _ (List.append_assoc H O _)) ?_
  have e₁ := (chainClass_move_block (K := K) (d := d) [] G (H ++ O) I hG).symm
  refine Eq.trans (Eq.trans (congrArg _ (List.append_assoc H O (G ++ I)).symm) e₁) ?_
  refine Eq.trans (chainClass_rotate_small (K := K) (d := d) G (O ++ I)
    (u := [(1, some b)]) (v := [(3, some b), (5, some a)]) (by simp)) ?_
  have e₂ := chainClass_eq_of_relation K d hsur
    (CellRelation.absorbUnit (d := d) [] (O ++ I) 3 2 (some b) (some b) (5, some a) (1, some b) rfl
      rfl)
  refine e₂.trans ?_
  rw [Int.cast_one, chains_one_smul]
  refine Eq.trans (chainClass_rotate_small (K := K) (d := d) [] (O ++ I)
    (u := [(5, some a)]) (v := [(1, some b)]) (by simp)) ?_
  refine Eq.trans ?_ (chainClass_map_mapSlots (Equiv.swap 0 1 * Equiv.swap 2 5) _)
  simp [O, I, CellItem.mapSlots, Equiv.swap_apply_def]

/-- A unit at the first of the incoming intervals of a disc with three slots. -/
theorem joinHom_unit_left (a b : L) (hh) :
    (joinHom (.unit a) (.mult [a, a, b] (by simp)) [] [(a, b)] hh :
      (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b)]) = 𝟙 _ := by
  refine InducedCategory.hom_ext ?_
  obtain ⟨hj, hs⟩ := joinHom_hom (K := K) (d := d) (Disc.unit a) (.mult [a, a, b] (by simp))
    [] [(a, b)] hh
  refine hj.trans (Eq.trans ?_ (strip_hom a b).symm)
  let G : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.disc [(2, some a)], .edge 1 2]
  let I : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.openIn ⟨0, Nat.one_pos⟩ 3]
  let O : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.openOut ⟨0, Nat.one_pos⟩ 5]
  let H : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.disc [(1, some a), (3, some b), (5, some a)]]
  have hj₀ : joinCell (Disc.unit a) (.mult [a, a, b] (by simp)) [] [(a, b)] =
      (H ++ O) ++ (G ++ I) :=
    rfl
  have hG : CellList.degree G d = 0 := by
    simp [G, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  have hsur : IsNodal (G ++ (H ++ (O ++ I))) := by
    refine hs.of_perm ?_
    show ((H ++ O) ++ (G ++ I)).Perm _
    rw [← List.append_assoc, ← List.append_assoc H, ← List.append_assoc G]
    exact List.Perm.append_right I List.perm_append_comm
  refine Eq.trans (congrArg (chainClass K d) hj₀) ?_
  refine Eq.trans (chainClass_move_block (K := K) (d := d) [] G (H ++ O) I hG).symm ?_
  have e₂ := chainClass_eq_of_relation K d hsur
    (CellRelation.absorbUnit (d := d) [] (O ++ I) 1 2 (some a) (some a) (3, some b) (5, some a) rfl
      rfl)
  refine e₂.trans ?_
  rw [Int.cast_one, chains_one_smul]
  refine Eq.trans ?_ (chainClass_map_mapSlots (Equiv.swap 0 3 * Equiv.swap 2 5) _)
  simp [O, I, CellItem.mapSlots, Equiv.swap_apply_def]

/-- A unit feeding a disc with at least four slots is zero. -/
theorem joinHom_unit_higher (a : L) (M : List L) (hM : 4 ≤ M.length) (P R : List (L × L))
    (hh : (P ++ [(a, a)]) ++ R = arcs M) :
    (joinHom (.unit a) (.mult M (by omega)) P R hh :
      (openObject ((P ++ []) ++ R) : Open K d L) ⟶ openObject _) = 0 := by
  refine InducedCategory.hom_ext ?_
  refine (joinHom_hom (K := K) (d := d) (Disc.unit a) (.mult M (by omega)) P R hh).1.trans ?_
  set h := Disc.mult M (by omega : 3 ≤ M.length)
  set g : Disc L := Disc.unit a
  set H : CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.target) :=
    [.disc (h.branes.zipIdx.map fun p => (2 * p.2 + 1, some p.1))]
  set G : CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.target) :=
    [.disc [(2, some a)], .edge (2 * P.length + 1) 2] with hG'
  set O : CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.target) :=
    (List.finRange (openBoundary h.target).numOpen).map fun j =>
      .openOut j (2 * (h.source.length + j.val) + 1)
  set I : CellList (openBoundary ((P ++ g.source) ++ R)) (openBoundary h.target) :=
    (List.finRange (openBoundary ((P ++ g.source) ++ R)).numOpen).map fun k =>
      .openIn k (joinSlot g P k.val)
  have hj₀ : joinCell g h P R = (H ++ O) ++ (G ++ I) :=
    (show joinCell g h P R = ((H ++ O) ++ G) ++ I from rfl).trans (List.append_assoc _ _ _)
  have hG : CellList.degree G d = 0 := by
    simp [hG', CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  refine Eq.trans (congrArg (chainClass K d) hj₀) ?_
  refine Eq.trans (chainClass_move_block (K := K) (d := d) [] G (H ++ O) I hG).symm ?_
  have hP : P.length < M.length := by
    have := congrArg List.length hh
    simp [length_arcs] at this
    omega
  set w : List (ℕ × Option L) := h.branes.zipIdx.map fun p => (2 * p.2 + 1, some p.1) with hw
  have hlen : h.branes.length = M.length := List.length_rotate M 1
  have hP' : P.length < h.branes.length := hlen.symm ▸ hP
  have hmem : (2 * P.length + 1, some (h.branes[P.length]'hP')) ∈ w :=
    List.mem_map.2 ⟨(h.branes[P.length]'(hlen.symm ▸ hP), P.length),
      List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hP'), rfl⟩
  have e := chainClass_unit_disc_of_mem (K := K) (d := d)
    (α := openBoundary ((P ++ g.source) ++ R)) (β := openBoundary h.target) [] [] (O ++ I)
    (b := 2) (lb := some a) hmem (by rw [hw, List.length_map, List.length_zipIdx, hlen]; exact hM)
  refine Eq.trans (congrArg (chainClass K d) ?_) e
  simp [hG', H, hw]

variable (M : LeftModule.{u, u, u, u} K (Open K d L))

/-- A unit feeding a disc, beside intervals. -/
theorem unit_join (hM : IsHSplit M) (a : L) (h : Disc L) (α P R : List (L × L))
    (hh : (P ++ [(a, a)]) ++ R = h.source) {β : List (L × L)}
    (eβ : β = α ++ ((P ++ []) ++ R))
    (σ : IntervalPerm (β ++ (Disc.unit a).target) (α ++ h.source))
    (hσ : ∀ i : Fin (β ++ (Disc.unit a).target).length, σ.pos i =
      if i.val < α.length + P.length then i.val
      else if i.val < β.length then i.val + 1 else i.val - R.length)
    (x : M.obj (openObject β)) :
    discMap M h α (permMap M σ ((intervalFunctor M hM).unitAfter (discMap M) a β x)) =
      (h.weight : K) • M.act (permHom (IntervalPerm.ofEq eβ) ≫
        appendInv α ((P ++ []) ++ R) ≫
        tensorHom (𝟙 (openObject α : Open K d L)) (joinHom (.unit a) h P R hh) ≫
          appendHom α h.target) x := by
  show (h.weight : K) • M.act (discHom h α) (M.act (permHom σ)
      (((Disc.unit a).weight : K) • M.act (discHom (Disc.unit a) β)
        (M.act (permHom (IntervalPerm.ofEq
          (show β = β ++ (Disc.unit a).source from (List.append_nil β).symm))) x))) = _
  rw [show (Disc.unit a).weight = 1 from rfl, Int.cast_one]
  simp only [one_smul, ← M.act_comp, Category.assoc]
  refine congrArg (fun φ => (h.weight : K) • M.act φ x) ?_
  have hβ : (α ++ P) ++ R = β := by rw [eβ]; simp
  rw [show (permHom (IntervalPerm.ofEq eβ) : (openObject β : Open K d L) ⟶ _) =
      permHom (IntervalPerm.ofEq (show β = ((α ++ P) ++ (Disc.unit a).source) ++ R by
        rw [eβ]; simp [Disc.source])) ≫
        permHom (IntervalPerm.ofEq (show ((α ++ P) ++ (Disc.unit a).source) ++ R =
          α ++ ((P ++ []) ++ R) by simp [Disc.source])) by
      rw [permHom_comp]
      exact congrArg _ (IntervalPerm.ext_pos fun _ => rfl),
    Category.assoc]
  refine Eq.trans ?_ (congrArg (permHom _ ≫ ·) (joinBeside_eq (Disc.unit a) h α P R hh))
  simp only [joinBeside, betweenHom, discHom_ofEq (Disc.unit a) hβ, Category.assoc,
    permHom_comp_assoc]
  refine congrArg₂ (fun p q => permHom p ≫ discHom (Disc.unit a) ((α ++ P) ++ R) ≫
    permHom q ≫
    discHom h α) ?_ ?_
  · refine IntervalPerm.ext_pos fun i => ?_
    have := i.2
    have e := congrArg List.length hβ
    simp only [List.length_append] at this e
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_swapLast,
      List.length_append, List.length_nil, Disc.source]
    show i.val = if i.val < α.length + P.length then i.val
      else if i.val < α.length + P.length + 0 then i.val + R.length else i.val - 0
    grind
  · refine IntervalPerm.ext_pos fun i => ?_
    have := i.2
    have e := congrArg List.length hβ
    simp only [List.length_append, Disc.target, List.length_cons, List.length_nil] at this e
    have hi : i.val < (β ++ (Disc.unit a).target).length := by
      simp only [List.length_append, Disc.target, List.length_cons, List.length_nil]
      omega
    refine ((hσ ⟨i.val, hi⟩).trans ?_).trans
        (IntervalPerm.pos_swapLast (α ++ P) R [(a, a)] i).symm
    simp only [List.length_append]
    grind

/-- The unit is a right unit for the product. -/
theorem mult_unit_right (hM : IsHSplit M) (a b : L) (α : List (L × L))
    (x : M.obj (openObject (α ++ [(a, b)]))) :
    discMap M (.mult [a, b, b] (by simp)) α
        (permMap M (IntervalPerm.ofEq (List.append_assoc α [(a, b)] [(b, b)]))
          ((intervalFunctor M hM).unitAfter (discMap M) b (α ++ [(a, b)]) x)) = x := by
  refine (unit_join M hM b (.mult [a, b, b] (by simp)) α [(a, b)] [] rfl
    (β := α ++ [(a, b)]) rfl _ (fun i => ?_) x).trans ?_
  · have := i.2
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    refine (show ((IntervalPerm.ofEq (List.append_assoc α [(a, b)] [(b, b)])).pos i) = i.val
      from rfl).trans ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · refine (congrArg (fun φ => ((Disc.mult [a, b, b] (by simp)).weight : K) • M.act φ x)
      (beside_id α (joinHom_unit_right a b rfl))).trans ?_
    show (((2 : ℤ).negOnePow : ℤ) : K) • M.act (𝟙 (openObject (α ++ [(a, b)]))) x = x
    rw [M.act_id, show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, Int.cast_one, one_smul]

/-- The unit is a left unit for the product. -/
theorem mult_unit_left (hM : IsHSplit M) (a b : L) (α : List (L × L))
    (x : M.obj (openObject (α ++ [(a, b)]))) :
    discMap M (.mult [a, a, b] (by simp)) α
        (permMap M (IntervalPerm.ofEq (List.append_assoc α [(a, a)] [(a, b)]))
          (permMap M (IntervalPerm.swapLast α [(a, b)] [(a, a)])
            ((intervalFunctor M hM).unitAfter (discMap M) a (α ++ [(a, b)]) x))) = x := by
  rw [← M.act_comp, permHom_comp]
  refine (unit_join M hM a (.mult [a, a, b] (by simp)) α [] [(a, b)] rfl
    (β := α ++ [(a, b)]) rfl _ (fun i => ?_) x).trans ?_
  · have := i.2
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    refine (IntervalPerm.pos_swapLast α [(a, b)] [(a, a)] i).trans ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · refine (congrArg (fun φ => ((Disc.mult [a, a, b] (by simp)).weight : K) • M.act φ x)
      (beside_id α (joinHom_unit_left a b rfl))).trans ?_
    show (((2 : ℤ).negOnePow : ℤ) : K) • M.act (𝟙 (openObject (α ++ [(a, b)]))) x = x
    rw [M.act_id, show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, Int.cast_one, one_smul]

/-- An operation with three or more inputs vanishes on a unit. -/
theorem mult_unit_higher (hM : IsHSplit M) (P : List L) (hP : 4 ≤ P.length) (i : ℕ)
    (hi : i + 1 < P.length) (e : P[i] = P[i + 1]) (α : List (L × L))
    (x : M.obj (openObject ((α ++ arcs (P.take (i + 1))) ++ arcs (P.drop (i + 1))))) :
    discMap M (.mult P (by omega)) α
      (permMap M (IntervalPerm.ofEq (show ((α ++ arcs (P.take (i + 1))) ++ [(P[i], P[i])]) ++
          arcs (P.drop (i + 1)) = α ++ arcs P by
        rw [← nil_append_arcs_unit P i hi e]; simp only [List.append_assoc]))
        (permMap M (IntervalPerm.swapLast (α ++ arcs (P.take (i + 1))) (arcs (P.drop (i + 1)))
            [(P[i], P[i])])
          ((intervalFunctor M hM).unitAfter (discMap M) P[i]
            ((α ++ arcs (P.take (i + 1))) ++ arcs (P.drop (i + 1))) x))) = 0 := by
  rw [← M.act_comp, permHom_comp]
  refine (unit_join M hM P[i] (.mult P (by omega)) α (arcs (P.take (i + 1)))
    (arcs (P.drop (i + 1)))
    (nil_append_arcs_unit P i hi e)
    (β := (α ++ arcs (P.take (i + 1))) ++ arcs (P.drop (i + 1))) (by simp) _ (fun j => ?_)
    x).trans ?_
  · have := j.2
    simp only [List.length_append] at this
    refine (IntervalPerm.pos_swapLast (α ++ arcs (P.take (i + 1))) (arcs (P.drop (i + 1)))
      [(P[i], P[i])] j).trans ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
  · refine (congrArg (fun φ => ((Disc.mult P (by omega)).weight : K) • M.act φ x)
      (beside_zero α _
        (joinHom_unit_higher P[i] P hP _ _ (nil_append_arcs_unit P i hi e)))).trans ?_
    rw [map_zero, LinearMap.zero_apply, smul_zero]

end ChainFactorization.TheoryCalabiYau
