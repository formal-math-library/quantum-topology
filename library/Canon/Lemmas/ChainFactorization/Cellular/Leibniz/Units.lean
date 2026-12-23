/-
Nodes that leave a unit at the small disc.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Frozen
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.LowerValue
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Pairs

/-!
# Units among the degenerations of a glued list

A node that takes along a slot joined to a disc with one slot leaves that unit at the new disc.
With two or more inserted slots there the later gluings give zero, and the two ways to have one
give the same surface after the unit is forgotten, with opposite signs.  The same holds at a mark
that stands alone on its disc.

* `ChainFactorization.CellList.glueValue_unit_large`, `glueValue_unit_three`: units and gluing.
* `ChainFactorization.CellList.IsUnitPair`: a slot on the circle joined to a unit.
* `ChainFactorization.CellList.fillSum_pairTerm_unit`: a slot joined to a unit.
* `ChainFactorization.CellList.cutSum_wrap_unit`: a mark alone on its disc.
-/

universe u v w

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M] {d : ℤ} {F : List (CellItem L W CI OI OO) → M}

/-- Two families of items of equal degrees are reordered with the same sign. -/
theorem exists_sign_append_of_perm {X : Type*} (hF : IsLocalInvariant (K := K) d F)
    {f₁ f₂ : X → CellItem L W CI OI OO} {l l' : List X} (h : l.Perm l')
    (hdeg : ∀ x ∈ l, (f₁ x).degree d = (f₂ x).degree d)
    (A₁ A₂ : List (CellItem L W CI OI OO)) :
    ∃ k : ℤ, F (A₁ ++ l.map f₁) = sign K k • F (A₁ ++ l'.map f₁) ∧
      F (A₂ ++ l.map f₂) = sign K k • F (A₂ ++ l'.map f₂) := by
  induction h generalizing A₁ A₂ with
  | nil => exact ⟨0, by simp [sign], by simp [sign]⟩
  | cons x _ ih =>
    obtain ⟨k, e₁, e₂⟩ := ih (fun y hy => hdeg y (List.mem_cons_of_mem _ hy))
      (A₁ ++ [f₁ x]) (A₂ ++ [f₂ x])
    exact ⟨k, by simpa using e₁, by simpa using e₂⟩
  | swap x y l =>
    refine ⟨(f₁ y).degree d * (f₁ x).degree d, ?_, ?_⟩
    · simpa using hF.exchange A₁ (f₁ y) (f₁ x) (l.map f₁)
    · rw [hdeg y (by simp), hdeg x (by simp)]
      simpa using hF.exchange A₂ (f₂ y) (f₂ x) (l.map f₂)
  | trans p _ ih ih' =>
    obtain ⟨k, e₁, e₂⟩ := ih hdeg A₁ A₂
    obtain ⟨k', e₁', e₂'⟩ := ih' (fun y hy => hdeg y (p.mem_iff.2 hy)) A₁ A₂
    exact ⟨k + k', by rw [e₁, e₁', smul_smul, ← sign_add],
      by rw [e₂, e₂', smul_smul, ← sign_add]⟩

/-- The same without items in front. -/
theorem exists_sign_of_perm {X : Type*} (hF : IsLocalInvariant (K := K) d F)
    {f₁ f₂ : X → CellItem L W CI OI OO} {l l' : List X} (h : l.Perm l')
    (hdeg : ∀ x ∈ l, (f₁ x).degree d = (f₂ x).degree d) :
    ∃ k : ℤ, F (l.map f₁) = sign K k • F (l'.map f₁) ∧
      F (l.map f₂) = sign K k • F (l'.map f₂) := by
  simpa using exists_sign_append_of_perm hF h hdeg [] []

/-- Equal values with markers of opposite parities cancel. -/
theorem normalValue_add_eq_zero {g₁ g₂ : List (CellItem L W CI OI OO)}
    (hp : markerParity (itemLetters d g₁) = markerParity (itemLetters d g₂) + 1)
    (he : F g₁ = F g₂) : normalValue K d F g₁ + normalValue K d F g₂ = 0 := by
  rw [normalValue, normalValue, hp, he, paritySign_add]
  have : paritySign K (1 : ZMod 2) = -1 := by
    rw [paritySign, show (ZMod.val (1 : ZMod 2) : ℤ) = 1 by decide]
    simp [sign]
  rw [this, mul_neg_one, neg_smul, neg_add_cancel]

/-- Items with the same slots in the same order have the same letters. -/
theorem itemLetters_map_congr {f f' : List (ℕ × Option L) → List (ℕ × Option L)}
    {g : List (CellItem L W CI OI OO)}
    (h : ∀ x ∈ g, (f x.word).map Prod.fst = (f' x.word).map Prod.fst) :
    itemLetters d (g.map (CellItem.modifyWord f)) =
      itemLetters d (g.map (CellItem.modifyWord f')) := by
  simp only [itemLetters, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  have hlen : (f x.word).length = (f' x.word).length := by
    simpa using congrArg List.length (h x hx)
  have hw : (f x.word).map (fun z => (Sum.inl z.1 : ℕ ⊕ ℤ)) =
      (f' x.word).map fun z => Sum.inl z.1 := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Sum.inl) (h x hx)
  cases x <;> simp [CellItem.letters, CellItem.modifyWord, CellItem.word, CellItem.degree,
    cellDim, detCount] at hlen hw ⊢ <;> simp [hlen, hw]

/-- Changing two markers that follow each other changes the parity. -/
theorem markerParity_swap_pair (A B : List (ℕ ⊕ ℤ)) {m n : ℕ} (h : m ≠ n) :
    markerParity (A ++ Sum.inl m :: Sum.inl n :: B) =
      markerParity (A ++ Sum.inl n :: Sum.inl m :: B) + 1 := by
  have := markerParity_swap_blocks A [Sum.inl m] [Sum.inl n] B (by simp [markersOf, h])
  simpa [markersOf, linesDegree] using this

/-- A slot away from a changed stretch of the blocks is expanded alike. -/
theorem expandSlot_congr_middle {s : ℕ} {first : ℕ × Option L}
    {P Q m m' : List (ℕ × List (ℕ × Option L))} (hk : m.map Prod.fst = m'.map Prod.fst)
    (he : m.flatMap Prod.snd = m'.flatMap Prod.snd)
    (hd : ((P ++ (m ++ Q)).map Prod.fst).Nodup) {z : ℕ × Option L}
    (hz : z.1 ∉ m.map Prod.fst) :
    expandSlot s first (P ++ (m ++ Q)) z = expandSlot s first (P ++ (m' ++ Q)) z := by
  have hd' : ((P ++ (m' ++ Q)).map Prod.fst).Nodup := by simpa [hk] using hd
  by_cases hP : z.1 ∈ P.map Prod.fst
  · obtain ⟨P₁, B, P₂, rfl⟩ := IsCircleInsertion.exists_split_corner hP
    rw [expandSlot_split (A := P₁) (C := P₂ ++ (m ++ Q)) (B := B) hd (by simp),
      expandSlot_split (A := P₁) (C := P₂ ++ (m' ++ Q)) (B := B) hd' (by simp)]
  by_cases hQ : z.1 ∈ Q.map Prod.fst
  · obtain ⟨Q₁, B, Q₂, rfl⟩ := IsCircleInsertion.exists_split_corner hQ
    rw [expandSlot_split (A := P ++ (m ++ Q₁)) (C := Q₂) (B := B) hd (by simp),
      expandSlot_split (A := P ++ (m' ++ Q₁)) (C := Q₂) (B := B) hd' (by simp)]
    simp [List.flatMap_append, he]
  rw [IsCircleInsertion.expandSlot_of_notMem, IsCircleInsertion.expandSlot_of_notMem] <;>
    simp only [List.map_append, List.mem_append, ← hk] <;> tauto

namespace CellList

variable {α β γ : OpenClosedBoundary L} {cs : List (Fin β.numClosed)}

/-- The slots of the kept items. -/
theorem slots_lower_sublist (Q : List (PairItem α β γ)) :
    (slots (Q.filterMap lowerItem : CellList α γ)).Sublist (itemSlots Q) := by
  induction Q with
  | nil => exact List.Sublist.refl _
  | cons x Q ih =>
    rcases x with _ | _ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;>
      simp [lowerItem, slots, itemSlots, CellItem.word] at ih ⊢ <;>
      first
      | exact ih
      | exact List.Sublist.append (List.Sublist.refl _) ih
      | exact ih.trans (List.sublist_append_right _ _)

/-- The guarded chain behind some kept items. -/
theorem lowerValue_append {D Q : List (PairItem α β γ)}
    (hD : ∀ y ∈ D, (lowerItem y).isSome) :
    lowerValue K d (D ++ Q) = if Q.all (fun x => (lowerItem x).isSome) then
      chainClass K d (D.filterMap lowerItem ++ Q.filterMap lowerItem : CellList α γ) else 0 := by
  have : (D.all fun x => (lowerItem x).isSome) = true := List.all_eq_true.2 hD
  rw [lowerValue, List.all_append, this, Bool.true_and, List.filterMap_append]

/-- **A unit at a disc with at least four slots**, off the circles still to be glued. -/
theorem glueValue_unit_large {Q : List (PairItem α β γ)} {a b : ℕ}
    {la lb : Option L} {w : List (ℕ × Option L)} (hw : 3 ≤ w.length)
    (h : IsFrozen cs (.disc [(b, lb)] :: .edge a b :: .disc ((a, la) :: w) :: Q)
      (b :: a :: w.map Prod.fst)) :
    glueValue K d (lowerValue K d) cs
      (.disc [(b, lb)] :: .edge a b :: .disc ((a, la) :: w) :: Q) = 0 := by
  set D : List (PairItem α β γ) := [.disc [(b, lb)], .edge a b, .disc ((a, la) :: w)]
  have hD : itemSlots D = b :: a :: w.map Prod.fst := by simp [D, itemSlots, CellItem.word]
  have hn : (itemSlots D).Nodup :=
    h.nodup_slots.sublist (((List.sublist_append_left D Q).flatMap _).map _)
  have he : ∀ x ∈ D.flatMap CellItem.ends, x ∈ itemSlots D := fun x hx => by
    simp [D, CellItem.ends] at hx
    rcases hx with rfl | rfl <;> simp [hD]
  have := glueValue_append_left (K := K) (d := d) (D := D) (D' := D) (a := 0)
    (F₀ := lowerValue K d) rfl (fun y hy => by simp [D] at hy; rcases hy with
      rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
    (fun _ hx => hx) hn he he List.perm_append_comm (fun Q' _ => ?_) cs Q
    (by rw [hD]; exact h)
  · exact this.trans (zero_smul K (A := SurfaceChains K d α γ) _)
  · refine Eq.trans ?_ (zero_smul K (A := SurfaceChains K d α γ) _).symm
    rw [lowerValue_append (by simp [D, lowerItem])]
    split_ifs
    · have e := chainClass_unit_disc_of_mem (K := K) (d := d) ([] : CellList α γ) []
        (Q'.filterMap lowerItem) (a := a) (b := b) (la := la) (lb := lb) (w := (a, la) :: w)
        List.mem_cons_self (by simp; omega)
      simpa [D, lowerItem] using e
    · rfl

/-- **A unit at a disc with three slots**, off the circles still to be glued, is forgotten. -/
theorem glueValue_unit_three {Q : List (PairItem α β γ)} {a b : ℕ} {q r : ℕ × Option L}
    (h : IsFrozen cs (.disc [(b, r.2)] :: .edge a b :: .disc [(a, r.2), q, r] :: Q)
      [b, a, q.1, r.1]) :
    glueValue K d (lowerValue K d) cs
        (.disc [(b, r.2)] :: .edge a b :: .disc [(a, r.2), q, r] :: Q) =
      glueValue K d (lowerValue K d) cs (.disc [q, r] :: Q) := by
  set D : List (PairItem α β γ) := [.disc [(b, r.2)], .edge a b, .disc [(a, r.2), q, r]]
  set D' : List (PairItem α β γ) := [.disc [q, r]]
  have hD : itemSlots D = [b, a, q.1, r.1] := by simp [D, itemSlots, CellItem.word]
  have hn : [b, a, q.1, r.1].Nodup :=
    hD ▸ h.nodup_slots.sublist (((List.sublist_append_left D Q).flatMap _).map _)
  have := glueValue_append_left (K := K) (d := d) (D := D) (D' := D') (a := 1)
    (F₀ := lowerValue K d)
    (by simp [D, D', itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
    (fun y hy => by
      simp [D, D'] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
    (by simp [D, D', itemSlots, CellItem.word])
    (by simpa [D', itemSlots, CellItem.word] using (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2)
    (by simp [D, itemSlots, CellItem.word, CellItem.ends])
    (by simp [D', CellItem.ends])
    (by
      rw [List.perm_iff_count]
      intro x
      simp [D, D', itemSlots, CellItem.word, CellItem.ends, List.count_cons]
      omega)
    (fun Q' hn' => ?_) cs Q (by rw [hD]; exact h)
  · exact this.trans (one_smul K (α := SurfaceChains K d α γ) _)
  · refine Eq.trans ?_ (one_smul K (α := SurfaceChains K d α γ) _).symm
    rw [lowerValue_append (by simp [D, lowerItem]), lowerValue_append (by simp [D', lowerItem])]
    split_ifs
    · have hfresh : ∀ x ∈ [b, a],
          x ∉ slots (.disc [q, r] :: Q'.filterMap lowerItem : CellList α γ) := by
        intro x hx hm
        rw [itemSlots_append_eq, List.nodup_append] at hn'
        have hxD : x ∈ itemSlots D := by
          rw [hD]
          simp at hx ⊢
          tauto
        simp only [slots, List.flatMap_cons, CellItem.word, List.map_append, List.mem_append]
          at hm
        rcases hm with hm | hm
        · simp at hx hm hn
          rcases hx with rfl | rfl <;> rcases hm with rfl | rfl <;> simp at hn
        · exact hn'.2.2 x hxD x ((slots_lower_sublist Q').mem hm) rfl
      have e := chainClass_unit_three (K := K) (d := d) (rest := Q'.filterMap lowerItem)
        (fun e : a = b => by simp [e] at hn) (hfresh a (by simp)) (hfresh b (by simp))
      simpa [D, D', lowerItem] using e
    · rfl

/-- The circles still to be glued are still frozen in a list that steps as before away from the
circle being glued and its annulus. -/
theorem IsFrozen.transport {c : Fin β.numClosed} {g g' : List (PairItem α β γ)} {X C : List ℕ}
    {s : ℕ} {first : ℕ × Option L} {rest : List (ℕ × Option L)}
    (h : IsFrozen (c :: cs) g []) (hc : c ∉ cs) (hC : IsCircleList (boundaryStep g) s C)
    (hs : CellItem.closedIn (.inr c) s ∈ g)
    (hA : CellItem.annulus (.inr c) (first :: rest) ∈ g) (hn : (itemSlots g').Nodup)
    (hclosed : ∀ c' ∈ cs, ∀ a, CellItem.closedIn (.inr c') a ∈ g' →
      CellItem.closedIn (.inr c') a ∈ g)
    (hkeep : ∀ y ∈ itemSlots g, y ∉ C → y ∉ (first :: rest).map Prod.fst →
      boundaryStep g y ∉ C → y ∈ itemSlots g' ∧ y ∉ X ∧ boundaryStep g' y = boundaryStep g y ∧
        ∀ c' ∈ cs, ∀ w, CellItem.annulus (.inr c') w ∈ g' → y ∈ w.map Prod.fst →
          ∃ w₀, CellItem.annulus (.inr c') w₀ ∈ g ∧ y ∈ w₀.map Prod.fst) :
    IsFrozen cs g' X := by
  refine ⟨hn, fun c' hc' s' hs' => ?_⟩
  obtain ⟨C', hC', hoff⟩ := h.circles c' (List.mem_cons_of_mem _ hc') s' (hclosed c' hc' s' hs')
  have hsC' : s ∉ C' := fun hm =>
    hc (((hoff s hm).2.2 c List.mem_cons_self).2 hs ▸ hc')
  have hyC : ∀ y ∈ C', y ∉ C := fun y hy hyC => hsC'
    ((hC.forall_mem (P := fun z => z ∈ C' ↔ s ∈ C') Iff.rfl (fun z hz =>
      ⟨fun hm => hz.1 (hC'.mem_of_apply_mem hm), fun hm => hC'.apply_mem (hz.2 hm)⟩) y hyC).1 hy)
  have key := fun y hy => hkeep y (hoff y hy).1 (hyC y hy)
    (((hoff y hy).2.2 c List.mem_cons_self).1 _ hA) (hyC _ (hC'.apply_mem hy))
  refine ⟨C', hC'.congr fun y hy => (key y hy).2.2.1, fun y hy => ⟨(key y hy).1, (key y hy).2.1,
    fun c'' hc'' => ⟨fun w hw hyw => ?_, fun hm => ?_⟩⟩⟩
  · obtain ⟨w₀, hw₀, hyw₀⟩ := (key y hy).2.2.2 c'' hc'' w hw hyw
    exact ((hoff y hy).2.2 c'' (List.mem_cons_of_mem _ hc'')).1 w₀ hw₀ hyw₀
  · exact ((hoff y hy).2.2 c'' (List.mem_cons_of_mem _ hc'')).2 (hclosed c'' hc'' y hm)

variable {c : Fin β.numClosed} {first : ℕ × Option L} {rest : List (ℕ × Option L)} {s : ℕ}
  {R : List (PairItem α β γ)} {C : List ℕ}

/-- The slot `x` on the circle is joined to the one slot of a disc, `Rr` being the other items. -/
structure IsUnitPair (R : List (PairItem α β γ)) (C : List ℕ) (s x : ℕ) (lb : Option L) (a b : ℕ)
    (Rr : List (PairItem α β γ)) : Prop where
  mem : x ∈ C
  opposite_mem : oppositeEnd R x ∈ C
  ne_mark : x ≠ s
  opposite_ne_mark : oppositeEnd R x ≠ s
  ne : oppositeEnd R x ≠ x
  perm : R.Perm (.disc [(oppositeEnd R x, lb)] :: .edge a b :: Rr)
  edge : a = x ∧ b = oppositeEnd R x ∨ a = oppositeEnd R x ∧ b = x

/-- The items of a node at `x` other than the unit, its edge and the new disc. -/
def unitRest (x : ℕ) (Rr : List (PairItem α β γ)) : List (PairItem α β γ) :=
  Rr.map (CellItem.modifyWord (List.map fun z => if z.1 = x then ((0 : ℕ), z.2) else z)) ++
    [.edge 0 1]

section

variable {x a b : ℕ} {lb : Option L} {Rr : List (PairItem α β γ)}

/-- The unit, its edge and the new disc come first. -/
theorem IsUnitPair.perm_pairItems (hp : IsUnitPair R C s x lb a b Rr) :
    (pairItems R x).Perm
      (.disc [(oppositeEnd R x, lb)] :: .edge a b :: .disc (pairDisc R x) :: unitRest x Rr) := by
  rw [pairItems]
  refine ((hp.perm.map _).append_right _).trans ?_
  simp only [List.map_cons, List.cons_append, CellItem.modifyWord, List.map_nil, hp.ne,
    if_false, unitRest]
  exact (List.perm_middle.cons _).cons _

/-- The slots of the items at a node. -/
theorem IsUnitPair.itemSlots_perm (hp : IsUnitPair R C s x lb a b Rr)
    (h : IsSplitGlue (Sum.inr c) first rest (Sum.inr c) s R C) :
    (itemSlots (.disc [(oppositeEnd R x, lb)] :: .edge x (oppositeEnd R x) ::
      .disc (pairDisc R x) :: unitRest x Rr : List (PairItem α β γ))).Perm
        (0 :: 1 :: itemSlots R) := by
  refine (List.Perm.trans ?_ ((hp.perm_pairItems.flatMap_right CellItem.word).map
    Prod.fst).symm).trans (h.itemSlots_pairItems (h.mem_others hp.mem))
  exact List.Perm.of_eq (by simp [itemSlots, CellItem.word])

/-- The items at a node have their ends once. -/
theorem IsUnitPair.nodup_ends (hp : IsUnitPair R C s x lb a b Rr)
    (h : IsSplitGlue (Sum.inr c) first rest (Sum.inr c) s R C) :
    ((.disc [(oppositeEnd R x, lb)] :: .edge x (oppositeEnd R x) :: .disc (pairDisc R x) ::
      unitRest x Rr : List (PairItem α β γ)).flatMap CellItem.ends).Nodup := by
  have hRe : (R.flatMap CellItem.ends).Nodup :=
    (h.wellFormed.ends_perm.nodup_iff.2 h.wellFormed.nodup_slots).sublist
      (List.Sublist.flatMap (((List.Sublist.refl R).cons _).cons _) _)
  have h2e : ∀ v ∈ R.flatMap CellItem.ends, 2 ≤ v := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.1 hv
    exact h.two_le v
      (h.wellFormed.end_mem_slots (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)) hvi)
  have hR' : (R.flatMap CellItem.ends).Perm
      (x :: oppositeEnd R x :: Rr.flatMap CellItem.ends) := by
    refine (hp.perm.flatMap_right CellItem.ends).trans ?_
    rcases hp.edge with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp [CellItem.ends, e₁, e₂, List.Perm.swap]
  have hY : ((.disc [(oppositeEnd R x, lb)] :: .edge x (oppositeEnd R x) ::
      .disc (pairDisc R x) :: unitRest x Rr : List (PairItem α β γ)).flatMap CellItem.ends).Perm
        (0 :: 1 :: R.flatMap CellItem.ends) := by
    refine List.Perm.trans ?_ ((hR'.symm.cons 1).cons 0)
    have hT : (unitRest x Rr).flatMap CellItem.ends = Rr.flatMap CellItem.ends ++ [0, 1] := by
      rw [unitRest, List.flatMap_append, List.flatMap_map]
      exact congrArg₂ (· ++ ·) (List.flatMap_congr fun i _ => ends_modifyWord _ i) rfl
    simp only [List.flatMap_cons, hT, CellItem.ends, List.nil_append, List.cons_append]
    exact (List.perm_append_comm (l₁ := x :: oppositeEnd R x :: Rr.flatMap CellItem.ends))
  refine hY.nodup_iff.2 (List.nodup_cons.2 ⟨?_, List.nodup_cons.2
    ⟨fun hm => absurd (h2e 1 hm) (by omega), hRe⟩⟩)
  intro hm
  rcases List.mem_cons.1 hm with e | hm
  exacts [absurd e (by omega), absurd (h2e 0 hm) (by omega)]

/-- Away from the circle a node at a slot joined to a unit steps as before. -/
theorem IsUnitPair.step_of_notMem (hp : IsUnitPair R C s x lb a b Rr)
    (h : IsSplitGlue (Sum.inr c) first rest (Sum.inr c) s R C) {y : ℕ} (hyR : y ∈ itemSlots R)
    (hyC : y ∉ C)
    (hyS : boundaryStep (withCircle (Sum.inr c) first rest (Sum.inr c) s R) y ∉ C) :
    let Y : List (PairItem α β γ) := .disc [(oppositeEnd R x, lb)] ::
      .edge x (oppositeEnd R x) :: .disc (pairDisc R x) :: unitRest x Rr
    y ∈ itemSlots Y ∧ nextSlot Y y ≠ s ∧
      boundaryStep Y y = boundaryStep (withCircle (Sum.inr c) first rest (Sum.inr c) s R) y := by
  intro Y
  obtain ⟨hwn, hRn, -⟩ := h.nodup
  set G := withCircle (Sum.inr c) first rest (Sum.inr c) s R with hGdef
  have h2R : ∀ {v}, v ∈ itemSlots R → 2 ≤ v :=
    fun {v} hv => h.two_le_of_mem (List.mem_append_right _ hv)
  have hy2 := h2R hyR
  have hyx : y ≠ x := fun e => hyC (e ▸ hp.mem)
  obtain ⟨i, hi, hyi⟩ := mem_itemSlots.1 hyR
  have hiRr : i ∈ Rr := by
    rcases List.mem_cons.1 (hp.perm.mem_iff.1 hi) with e | hi'
    · subst e
      simp [CellItem.word] at hyi
      exact absurd (hyi ▸ hp.opposite_mem) hyC
    rcases List.mem_cons.1 hi' with e | hi'
    · subst e
      simp [CellItem.word] at hyi
    · exact hi'
  set M : PairItem α β γ → PairItem α β γ :=
    CellItem.modifyWord (List.map fun z => if z.1 = x then ((0 : ℕ), z.2) else z) with hM
  have hMi : M i ∈ Y := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map_of_mem hiRr))))
  have hMw : (M i).word.map Prod.fst = (i.word.map Prod.fst).map (Equiv.swap x 0) := by
    have : ∀ z ∈ i.word, (if z.1 = x then ((0 : ℕ), z.2) else z).1 = Equiv.swap x 0 z.1 :=
      fun z hz => by
        have h0 : z.1 ≠ 0 := fun e => absurd
          (h2R (mem_itemSlots.2 ⟨i, hi, List.mem_map_of_mem hz⟩)) (by omega)
        by_cases e : z.1 = x
        · simp [e]
        · simp [e, Equiv.swap_apply_of_ne_of_ne e h0]
    have hw : (M i).word = i.word.map fun z => if z.1 = x then ((0 : ℕ), z.2) else z := by
      cases i <;> simp [hM, CellItem.modifyWord, CellItem.word]
    rw [hw, List.map_map, List.map_map]
    exact List.map_congr_left this
  have hnG : nextSlot R y = nextSlot G y := (h.nextSlot_eq hyR).symm
  have hnext2 : 2 ≤ nextSlot R y ∧ nextSlot R y ≠ x := by
    refine ⟨h2R ?_, fun e => hyS ?_⟩
    · by_contra hc'
      exact hc' (by rwa [(nextSlot R).injective (nextSlot_of_notMem hc')])
    · rw [boundaryStep_apply, ← hnG, e, IsSplitGlue.oppositeEnd_eq]
      exact hp.opposite_mem
  have hfix : Equiv.swap x 0 y = y := Equiv.swap_apply_of_ne_of_ne hyx (by omega)
  have hyY : y ∈ (M i).word.map Prod.fst := hMw ▸ List.mem_map.2 ⟨y, hyi, hfix⟩
  have hYn : (itemSlots Y).Nodup := (hp.itemSlots_perm h).nodup_iff.2 (List.nodup_cons.2
    ⟨fun hm => by
      rcases List.mem_cons.1 hm with e | hm
      exacts [absurd e (by omega), absurd (h2R hm) (by omega)],
    List.nodup_cons.2 ⟨fun hm => absurd (h2R hm) (by omega), hRn⟩⟩)
  have hnextY : nextSlot Y y = nextSlot G y := by
    have e := formPerm_map_apply (f := Equiv.swap x 0) (Equiv.injective _)
      (i.word.map Prod.fst) y
    rw [nextSlot_of_mem hYn hMi hyY, hMw]
    conv_lhs => rw [← hfix]
    rw [e, ← nextSlot_of_mem hRn hi hyi,
      Equiv.swap_apply_of_ne_of_ne hnext2.2 (by omega), hnG]
  have hns : nextSlot Y y ≠ s := fun e => hyS (by
    rw [boundaryStep_apply, ← hnextY, e, h.wellFormed.oppositeEnd_eq_self
      (x := .closedIn (Sum.inr c) s) (List.mem_cons_of_mem _ List.mem_cons_self) rfl]
    exact h.circle.self_mem)
  refine ⟨mem_itemSlots.2 ⟨M i, hMi, hyY⟩, hns, ?_⟩
  refine boundaryStep_eq_of_mem (h.wellFormed.ends_perm.nodup_iff.2 h.wellFormed.nodup_slots)
    (hp.nodup_ends h) hnextY
    (by rw [IsCircleInsertion.itemSlots_before]; exact List.mem_append_right _ hyR)
    (fun e he hze => ?_) h.wellFormed.ends_perm
  rcases List.mem_cons.1 he with rfl | he
  · simp [CellItem.ends] at hze
  rcases List.mem_cons.1 he with rfl | he
  · exact absurd (List.mem_singleton.1 hze) (hnextY ▸ hns)
  rcases List.mem_cons.1 (hp.perm.mem_iff.1 he) with rfl | he'
  · simp [CellItem.ends] at hze
  rcases List.mem_cons.1 he' with rfl | he'
  · have hG : CellItem.edge a b ∈ G := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (hp.perm.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨ho, ho'⟩ := h.wellFormed.oppositeEnd_edge hG
    refine absurd ?_ hyS
    rw [boundaryStep_apply]
    rcases List.mem_pair.1 hze with e | e <;> rw [e] <;>
      rcases hp.edge with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      first
      | (rw [ho, e₂]; first | exact hp.mem | exact hp.opposite_mem)
      | (rw [ho', e₁]; first | exact hp.mem | exact hp.opposite_mem)
  · exact ⟨M e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem he')))), ends_modifyWord _ e⟩

/-- The circles still to be glued are frozen at a filling of a node with a unit. -/
theorem IsUnitPair.isFrozen (hp : IsUnitPair R C s x lb a b Rr)
    (h : IsSplitGlue (Sum.inr c) first rest (Sum.inr c) s R C)
    (hfr : IsFrozen (c :: cs) (withCircle (Sum.inr c) first rest (Sum.inr c) s R) [])
    (hc : c ∉ cs) {bl : List (ℕ × List (ℕ × Option L))} (hd : (bl.map Prod.fst).Nodup)
    (hsub : ∀ v ∈ bl.map Prod.fst, v < 2 ∨ v ∈ C) (hs : s ∈ bl.map Prod.fst)
    (hflat : bl.flatMap Prod.snd = rest) {X : List ℕ}
    (hX : ∀ v ∈ X, v < 2 ∨ v ∈ C ∨ v ∈ (first :: rest).map Prod.fst) :
    IsFrozen cs (insertCircle s first bl (.disc [(oppositeEnd R x, lb)] ::
      .edge x (oppositeEnd R x) :: .disc (pairDisc R x) :: unitRest x Rr)) X := by
  set Y : List (PairItem α β γ) := .disc [(oppositeEnd R x, lb)] ::
    .edge x (oppositeEnd R x) :: .disc (pairDisc R x) :: unitRest x Rr with hY
  have hnY : (itemSlots (insertCircle s first bl Y)).Nodup :=
    h.nodup_insertCircle (hp.itemSlots_perm h) hd hsub hs hflat
  have hRr : ∀ {i}, i ∈ Rr → i ∈ withCircle (Sum.inr c) first rest (Sum.inr c) s R := fun hi =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (hp.perm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))))
  refine hfr.transport hc h.circle (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self hnY (fun c' _ v hv => ?_) fun y hy hyC hyw hyS => ?_
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 hv
    rcases i with _ | _ | _ | _ | ⟨c'', v'⟩ | _ | _ <;> simp [CellItem.modifyWord] at e
    obtain ⟨e₁, e₂⟩ := e
    subst e₁ e₂
    simp [hY, unitRest] at hi
    obtain ⟨i, hi, e⟩ := hi
    rcases i with _ | _ | _ | _ | ⟨c'', v'⟩ | _ | _ <;> simp [CellItem.modifyWord] at e
    obtain ⟨e₁, e₂⟩ := e
    subst e₁ e₂
    exact hRr hi
  have hyR : y ∈ itemSlots R := by
    rw [IsCircleInsertion.itemSlots_before] at hy
    exact (List.mem_append.1 hy).resolve_left hyw
  have hy2 : 2 ≤ y := h.two_le_of_mem (List.mem_append_right _ hyR)
  have hys : y ≠ s := fun e => hyC (e ▸ h.circle.self_mem)
  obtain ⟨hyin, hns, hstep⟩ := hp.step_of_notMem h hyR hyC hyS
  have hkey : y ∉ bl.map Prod.fst := fun hm => by
    rcases hsub y hm with h' | h'
    · omega
    · exact hyC h'
  have hYn : (itemSlots Y).Nodup := (hp.itemSlots_perm h).nodup_iff.2 (List.nodup_cons.2
    ⟨fun hm => by
      rcases List.mem_cons.1 hm with e | hm
      exacts [absurd e (by omega),
        absurd (h.two_le_of_mem (List.mem_append_right _ hm)) (by omega)],
    List.nodup_cons.2 ⟨fun hm =>
      absurd (h.two_le_of_mem (List.mem_append_right _ hm)) (by omega), h.nodup.2.1⟩⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, hyi⟩ := mem_itemSlots.1 hyin
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hyi
    refine mem_itemSlots.2 ⟨_, List.mem_map_of_mem hi, ?_⟩
    rw [word_modifyWord_flatMap, List.map_flatMap]
    exact List.mem_flatMap.2 ⟨z, hz, by simp [expandSlot, cornerRelabel_fst_of_ne hys]⟩
  · intro hm
    rcases hX y hm with h' | h' | h'
    exacts [absurd h' (by omega), hyC h', hyw h']
  · rw [boundaryStep_apply, nextSlot_insertCircle hnY hYn hyin hys hkey hns,
      IsCircleInsertion.oppositeEnd_insertCircle (e := Sum.inr c) (rest := rest)
        (ci := Sum.inr c), IsSplitGlue.oppositeEnd_eq, ← boundaryStep_apply, hstep]
  · intro c' _ w hw hyw'
    obtain ⟨i', hi', e⟩ := List.mem_map.1 hw
    rcases i' with _ | _ | ⟨c'', w'⟩ | _ | _ | _ | _ <;> simp [CellItem.modifyWord] at e
    obtain ⟨e₁, e₂⟩ := e
    subst e₁ e₂
    simp [hY, unitRest] at hi'
    obtain ⟨i₀, hi₀, e⟩ := hi'
    rcases i₀ with _ | _ | ⟨c'', w₀⟩ | _ | _ | _ | _ <;> simp [CellItem.modifyWord] at e
    obtain ⟨e₁, e₂⟩ := e
    subst e₁ e₂
    refine ⟨_, hRr hi₀, ?_⟩
    rw [List.map_flatMap] at hyw'
    obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.1 hyw'
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
    rw [expandSlot, List.map_cons, List.mem_cons] at hyz
    rcases hyz with e | hyz
    · by_cases hzs : (if z₀.1 = x then ((0 : ℕ), z₀.2) else z₀).1 = s
      · unfold cornerRelabel at e
        split at e
        · refine absurd ?_ hyw
          rw [e]
          simp [hzs]
        · exact absurd (e.trans hzs) hys
      · rw [cornerRelabel_fst_of_ne hzs] at e
        by_cases hz0 : z₀.1 = x
        · rw [if_pos hz0] at e
          simp at e
          omega
        · rw [if_neg hz0] at e
          exact e ▸ List.mem_map_of_mem hz₀
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hyz
      exact absurd (List.mem_cons_of_mem _ (List.mem_map_of_mem
        (hflat ▸ mem_flatMap_of_mem_blockAt hv))) hyw

variable {P Q : List (ℕ × List (ℕ × Option L))} {u v : List (ℕ × Option L)}

/-- The unit and the new disc at a filling. -/
theorem IsUnitPair.expand (hp : IsUnitPair R C s x lb a b Rr) (hs2 : 2 ≤ s)
    {bl : List (ℕ × List (ℕ × Option L))}
    (hbl : bl = P ++ ([(1, u), (oppositeEnd R x, []), (x, v)] ++ Q))
    (hd : (bl.map Prod.fst).Nodup) :
    let l₁ := lastBrane (first :: P.flatMap Prod.snd)
    let l₂ := lastBrane (first :: (P.flatMap Prod.snd ++ u))
    (∀ l, expandSlot s first bl (oppositeEnd R x, l) = [(oppositeEnd R x, l₂)]) ∧
    (pairDisc R x).flatMap (expandSlot s first bl) = (x, l₂) :: (v ++ (1, l₁) :: u) ∧
    ∀ a' b' (T : List (PairItem α β γ)), insertCircle s first bl
      (.disc [(oppositeEnd R x, lb)] :: .edge a' b' :: .disc (pairDisc R x) :: T) =
      .disc [(oppositeEnd R x, l₂)] :: .edge a' b' :: .disc ((x, l₂) :: (v ++ (1, l₁) :: u)) ::
        insertCircle s first bl T := by
  intro l₁ l₂
  have e₁ : ∀ l, expandSlot s first bl (x, l) = (x, l₂) :: v := fun l => by
    rw [expandSlot_split (A := P ++ [(1, u), (oppositeEnd R x, [])]) (C := Q) (B := v) hd
      (by simp [hbl]), renameMark, if_neg hp.ne_mark]
    simp [l₂]
  have e₂ : ∀ l, expandSlot s first bl (1, l) = (1, l₁) :: u := fun l => by
    rw [expandSlot_split (A := P) (C := [(oppositeEnd R x, []), (x, v)] ++ Q) (B := u) hd
      (by simp [hbl]), renameMark, if_neg (by omega)]
  have e₃ : ∀ l, expandSlot s first bl (oppositeEnd R x, l) = [(oppositeEnd R x, l₂)] :=
    fun l => by
    rw [expandSlot_split (A := P ++ [(1, u)]) (C := (x, v) :: Q) (B := []) hd (by simp [hbl]),
      renameMark, if_neg hp.opposite_ne_mark]
    simp [l₂]
  refine ⟨e₃, by simp [pairDisc, e₁, e₂], fun a' b' T => ?_⟩
  simp [insertCircle, CellItem.modifyWord, pairDisc, e₁, e₂, e₃]

/-- The edge of the unit may start at the slot with room. -/
theorem IsUnitPair.exists_sign_edge (hp : IsUnitPair R C s x lb a b Rr)
    {F : List (PairItem α β γ) → SurfaceChains K d α γ} (hF : IsLocalInvariant (K := K) d F) :
    ∃ k : ℤ, ∀ (U : PairItem α β γ) (S : List (PairItem α β γ)),
      F (U :: .edge a b :: S) = sign K k • F (U :: .edge x (oppositeEnd R x) :: S) := by
  rcases hp.edge with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact ⟨0, fun U S => by
      rw [e₁, e₂, show sign K 0 = 1 by simp [sign]]
      exact (one_smul K (α := SurfaceChains K d α γ) _).symm⟩
  · exact ⟨d, fun U S => by rw [e₁, e₂]; exact hF.reverse [U] _ x S⟩

/-- Two or more slots at the new disc give zero. -/
theorem IsUnitPair.classValue_eq_zero (hp : IsUnitPair R C s x lb a b Rr)
    (h : IsSplitGlue (Sum.inr c) first rest (Sum.inr c) s R C)
    (hfr : IsFrozen (c :: cs) (withCircle (Sum.inr c) first rest (Sum.inr c) s R) [])
    (hc : c ∉ cs)
    (hF : IsLocalInvariant (K := K) d
      (glueValue K d (lowerValue K d) cs : List (PairItem α β γ) → SurfaceChains K d α γ))
    {bl : List (ℕ × List (ℕ × Option L))}
    (hbl : bl = P ++ ([(1, u), (oppositeEnd R x, []), (x, v)] ++ Q))
    (hd : (bl.map Prod.fst).Nodup) (hsub : ∀ v ∈ bl.map Prod.fst, v < 2 ∨ v ∈ C)
    (hs : s ∈ bl.map Prod.fst) (hflat : bl.flatMap Prod.snd = rest)
    (h2 : 2 ≤ u.length + v.length) :
    classValue K d (glueValue K d (lowerValue K d) cs) s first (pairDisc R x) (pairItems R x)
      bl = 0 := by
  set F := (glueValue K d (lowerValue K d) cs : List (PairItem α β γ) → SurfaceChains K d α γ)
    with hFdef
  obtain ⟨-, he, hY⟩ :=
    hp.expand (first := first) (h.two_le_corner h.circle.self_mem) hbl hd
  rw [classValue, he, if_pos (by simp; omega)]
  obtain ⟨k, k₁, -⟩ := exists_sign_of_perm (K := K) (d := d) hF hp.perm_pairItems
    (f₁ := CellItem.modifyWord fun w => w.flatMap (expandSlot s first bl))
    (f₂ := CellItem.modifyWord fun w => w.flatMap (expandSlot s first bl))
    (fun _ _ => rfl)
  have hX := hp.isFrozen h hfr hc hd hsub hs hflat (X := oppositeEnd R x :: x ::
    (v ++ (1, lastBrane (first :: P.flatMap Prod.snd)) :: u).map Prod.fst) fun y hy => by
    simp only [List.map_append, List.map_cons, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | rfl | hy | rfl | hy
    exacts [.inr (.inl hp.opposite_mem), .inr (.inl hp.mem),
      .inr (.inr (List.mem_cons_of_mem _ (List.map_subset _ (fun z hz => by
        rw [← hflat, hbl]; simp [hz]) hy))), .inl (by omega),
      .inr (.inr (List.mem_cons_of_mem _ (List.map_subset _ (fun z hz => by
        rw [← hflat, hbl]; simp [hz]) hy)))]
  rw [hY] at hX
  obtain ⟨k', hk'⟩ := hp.exists_sign_edge (K := K) (d := d) hF
  rw [normalValue]
  refine (congrArg (_ • ·) k₁).trans ?_
  change _ • _ • F (insertCircle s first bl _) = 0
  rw [hY, hk', hFdef, glueValue_unit_large (by simp; omega) hX]
  have h0 : ∀ r : K, r • (0 : SurfaceChains K d α γ) = 0 :=
      fun r => smul_zero (A := SurfaceChains K d α γ) r
  exact (congrArg (_ • ·) ((congrArg (_ • ·) (h0 _)).trans (h0 _))).trans (h0 _)

/-- The two ways to have one slot at the new disc cancel. -/
theorem IsUnitPair.classValue_add_eq_zero (hp : IsUnitPair R C s x lb a b Rr)
    (h : IsSplitGlue (Sum.inr c) first rest (Sum.inr c) s R C)
    (hfr : IsFrozen (c :: cs) (withCircle (Sum.inr c) first rest (Sum.inr c) s R) [])
    (hc : c ∉ cs)
    (hF : IsLocalInvariant (K := K) d
      (glueValue K d (lowerValue K d) cs : List (PairItem α β γ) → SurfaceChains K d α γ))
    {q : ℕ × Option L} {bl₁ bl₂ : List (ℕ × List (ℕ × Option L))}
    (hbl₁ : bl₁ = P ++ ([(1, []), (oppositeEnd R x, []), (x, [q])] ++ Q))
    (hbl₂ : bl₂ = P ++ ([(1, [q]), (oppositeEnd R x, []), (x, [])] ++ Q))
    (hd : (bl₁.map Prod.fst).Nodup) (hsub : ∀ v ∈ bl₁.map Prod.fst, v < 2 ∨ v ∈ C)
    (hs : s ∈ bl₁.map Prod.fst) (hflat : bl₁.flatMap Prod.snd = rest) :
    classValue K d (glueValue K d (lowerValue K d) cs) s first (pairDisc R x) (pairItems R x)
        bl₂ +
      classValue K d (glueValue K d (lowerValue K d) cs) s first (pairDisc R x) (pairItems R x)
        bl₁ = 0 := by
  set F := (glueValue K d (lowerValue K d) cs : List (PairItem α β γ) → SurfaceChains K d α γ)
    with hFdef
  have hk : bl₂.map Prod.fst = bl₁.map Prod.fst := by simp [hbl₁, hbl₂]
  have hflat₂ : bl₂.flatMap Prod.snd = rest := by rw [← hflat]; simp [hbl₁, hbl₂]
  have hs2 := h.two_le_corner h.circle.self_mem
  obtain ⟨a₃, ha, hY₁⟩ := hp.expand (first := first) hs2 hbl₁ hd
  obtain ⟨c₃, hc', hY₂⟩ := hp.expand (first := first) hs2 hbl₂ (hk ▸ hd)
  rw [classValue, classValue, ha, hc', if_pos (by simp), if_pos (by simp)]
  have hsame : ∀ z : ℕ × Option L, z.1 ≠ 1 → z.1 ≠ x → z.1 ≠ oppositeEnd R x →
      expandSlot s first bl₂ z = expandSlot s first bl₁ z := fun z h₁ h₂ h₃ => by
    rw [hbl₁, hbl₂]
    exact (expandSlot_congr_middle (by simp) (by simp) (hbl₁ ▸ hd) (by simp [h₁, h₂, h₃])).symm
  set M : PairItem α β γ → PairItem α β γ :=
    CellItem.modifyWord (List.map fun z => if z.1 = x then ((0 : ℕ), z.2) else z) with hM
  have hMz : ∀ i ∈ R, ∀ z ∈ (M i).word, z.1 ≠ 1 ∧ z.1 ≠ x ∧
      (z.1 = oppositeEnd R x → i ∉ Rr) := by
    intro i hi z hz
    have hw : (M i).word = i.word.map fun z => if z.1 = x then ((0 : ℕ), z.2) else z := by
      cases i <;> simp [hM, CellItem.modifyWord, CellItem.word]
    rw [hw] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
    have h2 : ∀ {v}, v ∈ itemSlots R → 2 ≤ v :=
      fun hv => h.two_le_of_mem (List.mem_append_right _ hv)
    have := h2 (mem_itemSlots.2 ⟨i, hi, List.mem_map_of_mem hz₀⟩)
    have hx2 := h2 (h.mem_others hp.mem)
    have hx2' := h2 (h.mem_others hp.opposite_mem)
    split_ifs with e
    · refine ⟨by simp, by simp; omega, fun e' => ?_⟩
      simp at e'
      omega
    · refine ⟨by omega, e, fun e' hm => ?_⟩
      have hn := ((hp.perm.flatMap_right CellItem.word).map Prod.fst).nodup_iff.1 h.nodup.2.1
      simp only [List.flatMap_cons, CellItem.word, List.nil_append, List.map_cons,
        List.cons_append, List.nodup_cons] at hn
      exact hn.1 (mem_itemSlots.2 ⟨i, hm, e' ▸ List.mem_map_of_mem hz₀⟩)
  have hTeq : insertCircle s first bl₂ (unitRest x Rr) =
      insertCircle s first bl₁ (unitRest x Rr) := by
    refine List.map_congr_left fun y hy => ?_
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have : (M i).word.flatMap (expandSlot s first bl₂) =
          (M i).word.flatMap (expandSlot s first bl₁) :=
        List.flatMap_congr fun z hz => by
          obtain ⟨h₁, h₂, h₃⟩ := hMz i
            (hp.perm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))) z hz
          exact hsame z h₁ h₂ fun e => h₃ e hi
      cases i <;> simp_all [CellItem.modifyWord, CellItem.word]
    · obtain rfl := List.mem_singleton.1 hy
      rfl
  have hfst : ∀ i ∈ R.map M, (i.word.flatMap (expandSlot s first bl₂)).map Prod.fst =
      (i.word.flatMap (expandSlot s first bl₁)).map Prod.fst := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun z hz => ?_
    obtain ⟨h₁, h₂, -⟩ := hMz j hj z hz
    by_cases e : z.1 = oppositeEnd R x
    · rw [show z = (oppositeEnd R x, z.2) from Prod.ext e rfl, a₃, c₃]
      rfl
    · rw [hsame z h₁ h₂ e]
  set f := fun bl : List (ℕ × List (ℕ × Option L)) =>
    CellItem.modifyWord (L := L) (W := Fin γ.numClosed ⊕ Fin β.numClosed)
      (CI := Fin α.numClosed ⊕ Fin β.numClosed) (OI := Fin α.numOpen ⊕ Fin β.numOpen)
      (OO := Fin γ.numOpen ⊕ Fin β.numOpen) fun w => w.flatMap (expandSlot s first bl) with hf
  refine normalValue_add_eq_zero ?_ ?_
  · have hL : ∀ bl, itemLetters d (insertCircle s first bl (pairItems R x)) =
        itemLetters d ((R.map M).map (f bl)) ++ itemLetters d
          ([.disc (pairDisc R x), .edge 0 1].map (f bl)) := fun bl => by
      rw [← itemLetters_append, ← List.map_append]
      rfl
    rw [hL, hL, hf, itemLetters_map_congr (f := fun w => w.flatMap (expandSlot s first bl₂))
      (f' := fun w => w.flatMap (expandSlot s first bl₁)) hfst]
    simp only [itemLetters, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      CellItem.modifyWord, ha, hc', List.append_nil, CellItem.letters, CellItem.word,
      List.cons_append, List.nil_append]
    have hq : (1 : ℕ) ≠ q.1 := by
      have hqm : q ∈ rest := by rw [← hflat]; simp [hbl₁]
      have := h.two_le_of_mem (List.mem_append_left (itemSlots R)
        (List.mem_cons_of_mem first.1 (List.mem_map_of_mem (f := Prod.fst) hqm)))
      omega
    rw [← List.singleton_append (x := Sum.inl x), ← List.append_assoc,
      markerParity_swap_pair _ _ hq]
    simp [CellItem.degree, cellDim, detCount]
  · have hdeg : ∀ y ∈ pairItems R x, (f bl₂ y).degree d = (f bl₁ y).degree d := fun y hy => by
      have hlen' : ((y.word.flatMap (expandSlot s first bl₂))).length =
          (y.word.flatMap (expandSlot s first bl₁)).length := by
        rcases List.mem_append.1 hy with hy | hy
        · simpa using congrArg List.length (hfst y hy)
        · simp at hy
          rcases hy with rfl | rfl
          · simp [CellItem.word, ha, hc']
          · rfl
      cases y <;> simp only [hf, CellItem.modifyWord, CellItem.degree, cellDim, detCount,
        CellItem.word] at hlen' ⊢ <;> simp only [hlen']
    obtain ⟨k, k₁, k₂⟩ := exists_sign_of_perm (K := K) (d := d) hF hp.perm_pairItems
      (f₁ := f bl₂) (f₂ := f bl₁) hdeg
    obtain ⟨k', hk'⟩ := hp.exists_sign_edge (K := K) (d := d) hF
    refine k₁.trans (Eq.trans ?_ k₂.symm)
    change _ • F (insertCircle s first bl₂ _) = _ • F (insertCircle s first bl₁ _)
    rw [hY₁, hY₂, hTeq, hk', hk']
    refine congrArg (sign K k • sign K k' • ·) ?_
    have hXm : ∀ y ∈ [oppositeEnd R x, x, 1, q.1],
        y < 2 ∨ y ∈ C ∨ y ∈ (first :: rest).map Prod.fst := fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [.inr (.inl hp.opposite_mem), .inr (.inl hp.mem), .inl (by omega),
        .inr (.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem (by rw [← hflat]; simp [hbl₁]))))]
    have hfr₂ := hp.isFrozen h hfr hc (hk ▸ hd) (hk ▸ hsub) (hk ▸ hs) hflat₂
      (X := [oppositeEnd R x, x, 1, q.1]) hXm
    have hfr₁ := hp.isFrozen h hfr hc hd hsub hs hflat
      (X := [oppositeEnd R x, x, q.1, 1]) (fun y hy => hXm y (by simp at hy ⊢; tauto))
    rw [hY₁] at hfr₁
    rw [hY₂, hTeq] at hfr₂
    have hlast : lastBrane (first :: (P.flatMap Prod.snd ++ [q])) = q.2 := by
      rw [← List.cons_append]
      exact lastBrane_append_singleton _ q
    simp only [List.append_nil, List.nil_append, List.cons_append, hlast] at hfr₁ hfr₂ ⊢
    rw [hFdef, glueValue_unit_three (q := (1, lastBrane (first :: P.flatMap Prod.snd))) (r := q)
        hfr₂, glueValue_unit_three (q := q)
        (r := (1, lastBrane (first :: P.flatMap Prod.snd))) hfr₁, ← hFdef]
    have e := hF.rotate [] q [(1, lastBrane (first :: P.flatMap Prod.snd))]
      (insertCircle s first bl₁ (unitRest x Rr))
    simpa [sign] using e.symm

end

/-- **A slot joined to a unit gives no node terms.** -/
theorem fillSum_pairTerm_unit
    (h : IsSplitGlue (Sum.inr c) first rest (Sum.inr c) s R C)
    (hfr : IsFrozen (c :: cs) (withCircle (Sum.inr c) first rest (Sum.inr c) s R) [])
    (hc : c ∉ cs)
    {x : ℕ} (hx : x ∈ stableSlots R) (hxs : x ≠ s) {lb : Option L}
    (hu : CellItem.disc [(oppositeEnd R x, lb)] ∈ R) :
    fillSum (hasRoom R) C rest
      (pairTerm K d (glueValue K d (lowerValue K d) cs) s first R x) = 0 := by
  have hF : IsLocalInvariant (K := K) d
      (glueValue K d (lowerValue K d) cs : List (PairItem α β γ) → SurfaceChains K d α γ) :=
    (isGlueInvariant_lowerValue.glueValue cs).toIsLocalInvariant
  set F := (glueValue K d (lowerValue K d) cs : List (PairItem α β γ) → SurfaceChains K d α γ)
    with hFdef
  set x' := oppositeEnd R x with hx'
  set p := (nextSlot R).symm x with hp
  obtain ⟨hwn, hRn, hdis⟩ := h.nodup
  have hxR : x ∈ itemSlots R := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, hzi⟩ := List.mem_flatMap.1 hz
    exact mem_itemSlots.2 ⟨i, (List.mem_filter.1 hi).1, List.mem_map_of_mem hzi⟩
  have h2R : ∀ {v}, v ∈ itemSlots R → 2 ≤ v :=
    fun {v} hv => h.two_le_of_mem (List.mem_append_right _ hv)
  have hxroom : hasRoom R x = true := mem_stableSlots.1 hx
  have hx'R : x' ∈ itemSlots R := mem_itemSlots.2 ⟨_, hu, by simp [CellItem.word]⟩
  have hx'room : hasRoom R x' = false := by
    rw [hasRoom_of_mem hRn hu (by simp [CellItem.word])]
    rfl
  have hne : x' ≠ x := fun e => by simp [e, hxroom] at hx'room
  have hinv : oppositeEnd R x' = x := h.oppositeEnd_oppositeEnd hxR
  have hxs' : x' ≠ s := fun e => hxs (by rw [← hinv, e, h.oppositeEnd_mark])
  have hx2 := h2R hxR
  have hx'2 := h2R hx'R
  set G := withCircle (Sum.inr c) first rest (Sum.inr c) s R with hGdef
  have hRG : ∀ {i}, i ∈ R → i ∈ G := fun hi =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
  have hstep' : boundaryStep G x' = x := by
    have hn : nextSlot R x' = x' := by
      rw [nextSlot_of_mem hRn hu (by simp [CellItem.word])]
      simp [CellItem.word]
    rw [boundaryStep_apply, h.nextSlot_eq hx'R, hn, IsSplitGlue.oppositeEnd_eq, hinv]
  obtain ⟨hpR, hproom⟩ := h.prev_spec hxR
  have hcongr : ∀ v ∈ C, hasRoom R v = splitRoom R v := fun v hv => by
    simp [splitRoom, show ¬ v < 2 by have := h.two_le_corner hv; omega]
  by_cases hxC : x ∈ C
  swap
  · -- nothing can be put on the new disc
    have hpC : p ∉ C := fun hm => hxC (by
      have h₁ := h.circle.apply_mem hm
      rw [h.step_prev hxR] at h₁
      have h₂ := h.circle.apply_mem h₁
      rwa [hstep'] at h₂)
    refine fillSum_eq_zero fun bl hbl => ?_
    obtain ⟨hk, -, -⟩ := mem_fillings.1 hbl
    obtain ⟨-, h1, -⟩ := h.not_key hk
    rw [← hk] at hxC hpC
    rw [pairTerm, openSum, blockOf_eq_nil hpC, wordSum, openBlocks_of_notMem hpC, openSum,
      blockOf_eq_nil hxC, wordSum, openBlocks_of_notMem hxC, classValue, pairDisc,
      List.flatMap_cons, List.flatMap_singleton,
      IsCircleInsertion.expandSlot_of_notMem (z := (x, braneAfter R x)) hxC,
      IsCircleInsertion.expandSlot_of_notMem (z := (1, braneBefore R x)) h1]
    simp
  have hx'C : x' ∈ C := h.circle.mem_of_apply_mem (by rwa [hstep'])
  -- the places: `A`, the new slot, the unit, `x`, the other new slot, `B`
  obtain ⟨A, B, hCAB⟩ : ∃ A B, C = A ++ x' :: x :: B := by
    obtain ⟨A, T, hAT⟩ := List.append_of_mem hx'C
    cases T with
    | nil => exact absurd ((h.circle.apply_last hAT).symm.trans hstep') (Ne.symm hxs)
    | cons y T =>
      obtain rfl : y = x := (h.circle.apply_next hAT).symm.trans hstep'
      exact ⟨A, T, hAT⟩
  have hCn := h.circle.nodup
  rw [hCAB] at hCn
  have hC2 : refineAfter x 0 (refineAfter p 1 C) = A ++ (([1, x', x] : List ℕ) ++ 0 :: B) := by
    rw [h.refineAfter_pair hxR hxs' hne, hCAB]
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hCn
    have hkeep : ∀ V : List ℕ, x ∉ V → x' ∉ V → V.flatMap (pairPlaces x x') = V := fun V h₁ h₂ => by
      refine Eq.trans ?_ (List.flatMap_singleton' V)
      exact List.flatMap_congr fun y hy => by
        rw [pairPlaces, if_neg fun e : y = x => h₁ (e ▸ hy), if_neg fun e : y = x' => h₂ (e ▸ hy)]
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
      hkeep A (fun hm => hCn.2.2 x hm x (.inr (.inl rfl)) rfl)
        (fun hm => hCn.2.2 x' hm x' (.inl rfl) rfl),
      hkeep B hCn.2.1.2.1 hCn.2.1.1.2]
    simp [pairPlaces, hne, ← hx']
  have hn₁ : (refineAfter p 1 C).Nodup :=
    nodup_refineAfter h.circle.nodup fun hm => absurd (h.two_le_corner hm) (by omega)
  have hn₀ : (A ++ (([1, x', x] : List ℕ) ++ 0 :: B)).Nodup := hC2 ▸ nodup_refineAfter hn₁
    fun hm => by
      rcases mem_refineAfter.1 hm with hm | ⟨hm, -⟩
      · exact absurd (h.two_le_corner hm) (by omega)
      · exact absurd hm (by omega)
  have hsubC : ∀ v ∈ A ++ (([1, x', x] : List ℕ) ++ 0 :: B), v < 2 ∨ v ∈ C := fun v hv => by
    rw [hCAB]
    simp at hv ⊢
    rcases hv with hv | rfl | rfl | rfl | rfl | hv <;> simp_all
  have hsC2 : s ∈ A ++ (([1, x', x] : List ℕ) ++ 0 :: B) := by
    have := h.circle.self_mem
    rw [hCAB] at this
    simp at this ⊢
    tauto
  simp only [show pairTerm K d F s first R x = openSum p 1 (openSum x 0
    (classValue K d F s first (pairDisc R x) (pairItems R x))) from rfl]
  rw [fillSum_room_congr hcongr,
    ← fillSum_refineAfter h.circle.nodup (fun _ => by simp [splitRoom, hp, hproom, hxroom])
      (by simp [splitRoom]),
    ← fillSum_refineAfter hn₁ (fun _ => by simp [splitRoom, hxroom]) (by simp [splitRoom]), hC2]
  obtain ⟨a, b, hab, hor⟩ := h.exists_edge hxR hne
  obtain ⟨Rr, hR⟩ : ∃ Rr, R.Perm (.disc [(x', lb)] :: .edge a b :: Rr) := by
    classical
    refine ⟨(R.erase (.disc [(x', lb)])).erase (.edge a b), (List.perm_cons_erase hu).trans ?_⟩
    exact (List.perm_cons_erase ((List.mem_erase_of_ne (by simp)).2 hab)).cons _
  have hp : IsUnitPair R C s x lb a b Rr := ⟨hxC, hx'C, hxs, hxs', hne, hR, hor⟩
  rw [fillSum_append]
  refine Eq.trans (wordSum_congr fun w₁ w₂ hw => fillSum_eq_zero fun P hP => ?_) (wordSum_zero _)
  rw [fillSum_append]
  refine Eq.trans (wordSum_congr fun u₂ v₂ huv₂ => ?_) (wordSum_zero _)
  obtain ⟨hPk, hPf, -⟩ := mem_fillings.1 hP
  have hroomx' : splitRoom R x' = false := by
    simp [splitRoom, hx'room, show ¬ x' < 2 by omega]
  rw [fillSum_cons, if_pos (by simp [splitRoom]), wordSum_congr fun u v _ => by
    rw [fillSum_cons, if_neg (by simp [hroomx']),
      fillSum_singleton (by simp [splitRoom, hxroom] : splitRoom R x = true)]]
  have hfacts : ∀ {u v Q}, u ++ v = u₂ → Q ∈ fillings (splitRoom R) (0 :: B) v₂ →
      ∀ {bl}, bl = P ++ (([(1, u), (x', []), (x, v)] : List (ℕ × List (ℕ × Option L))) ++ Q) →
      (bl.map Prod.fst).Nodup ∧ (∀ v ∈ bl.map Prod.fst, v < 2 ∨ v ∈ C) ∧
        s ∈ bl.map Prod.fst ∧ bl.flatMap Prod.snd = rest := fun {u v Q} huv hQ {bl} hbl => by
    obtain ⟨hQk, hQf, -⟩ := mem_fillings.1 hQ
    have hk : bl.map Prod.fst = A ++ (([1, x', x] : List ℕ) ++ 0 :: B) := by
      simp [hbl, hPk, hQk]
    refine ⟨hk ▸ hn₀, hk ▸ hsubC, hk ▸ hsC2, ?_⟩
    rw [← hw, ← huv₂, ← huv, hbl]
    simp [List.flatMap_append, hPf, hQf]
  obtain hu₂ | ⟨q, hu₂⟩ | hu₂ : u₂ = [] ∨ (∃ q, u₂ = [q]) ∨ 2 ≤ u₂.length := by
    rcases u₂ with _ | ⟨q, _ | ⟨q', u₂⟩⟩ <;> simp
  · subst hu₂
    simp only [wordSum]
    refine fillSum_eq_zero fun Q hQ => ?_
    obtain ⟨hd, -⟩ := hfacts (u := []) (v := []) rfl hQ rfl
    rw [classValue, (hp.expand (first := first) (h.two_le_corner h.circle.self_mem) rfl hd).2.1,
      if_neg]
    simp
  · subst hu₂
    simp only [wordSum]
    rw [← fillSum_add]
    refine fillSum_eq_zero fun Q hQ => ?_
    obtain ⟨hd, hsub, hs, hflat⟩ := hfacts (u := []) (v := [q]) rfl hQ rfl
    rw [add_comm]
    exact hp.classValue_add_eq_zero h hfr hc hF rfl rfl hd hsub hs hflat
  · refine Eq.trans (wordSum_congr fun u v huv => fillSum_eq_zero fun Q hQ => ?_)
      (wordSum_zero _)
    obtain ⟨hd, hsub, hs, hflat⟩ := hfacts huv hQ rfl
    exact hp.classValue_eq_zero h hfr hc hF rfl hd hsub hs hflat
      (by rw [← List.length_append, huv]; exact hu₂)

open Classical in
/-- **A mark alone on its disc gives no degenerations around the marked point.** -/
theorem cutSum_wrap_unit (h : IsSplitGlue (Sum.inr c) first rest (Sum.inr c) s R C)
    (hfr : IsFrozen (c :: cs) (withCircle (Sum.inr c) first rest (Sum.inr c) s R) [])
    (hc : c ∉ cs)
    {lb : Option L} (hu : CellItem.disc [(s, lb)] ∈ R) :
    cutSum (fun P B Q => if WrapCond P B Q then
      fillSum (hasRoom R) C B (fun bl =>
        normalValue K d (glueValue K d (lowerValue K d) cs) (insertCircle s (0, lastBrane P) bl
          (R ++ [.disc (Q ++ P ++ [(1, lastBrane (P ++ B))]), .edge 0 1]))) else 0)
      (first :: rest) = 0 := by
  have hF : IsLocalInvariant (K := K) d
      (glueValue K d (lowerValue K d) cs : List (PairItem α β γ) → SurfaceChains K d α γ) :=
    (isGlueInvariant_lowerValue.glueValue cs).toIsLocalInvariant
  set F := (glueValue K d (lowerValue K d) cs : List (PairItem α β γ) → SurfaceChains K d α γ)
    with hFdef
  obtain ⟨hwn, hRn, hdis⟩ := h.nodup
  set G := withCircle (Sum.inr c) first rest (Sum.inr c) s R with hGdef
  have hRG : ∀ {i}, i ∈ R → i ∈ G := fun hi =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
  have hsR : s ∈ itemSlots R := h.mem_others h.circle.self_mem
  have h2R : ∀ {v}, v ∈ itemSlots R → 2 ≤ v :=
    fun {v} hv => h.two_le_of_mem (List.mem_append_right _ hv)
  have hs2 := h2R hsR
  have hroom : hasRoom R s = false := by
    rw [hasRoom_of_mem hRn hu (by simp [CellItem.word])]
    rfl
  have hstep : boundaryStep G s = s := by
    have hn : nextSlot R s = s := by
      rw [nextSlot_of_mem hRn hu (by simp [CellItem.word])]
      simp [CellItem.word]
    rw [boundaryStep_apply, h.nextSlot_eq hsR, hn, IsSplitGlue.oppositeEnd_eq, h.oppositeEnd_mark]
  obtain rfl : C = [s] := h.circle.eq ⟨⟨[], rfl⟩, List.nodup_singleton s, fun y hy => by
    obtain rfl := List.mem_singleton.1 hy
    simpa using hstep⟩
  obtain ⟨Rr, hR⟩ : ∃ Rr, R.Perm (.disc [(s, lb)] :: Rr) := by
    classical
    exact ⟨_, List.perm_cons_erase hu⟩
  have hRr : ∀ {i}, i ∈ Rr → i ∈ R := fun hi => hR.mem_iff.2 (List.mem_cons_of_mem _ hi)
  have hsRr : ∀ i ∈ Rr, s ∉ i.word.map Prod.fst := fun i hi hm => by
    have hn := ((hR.flatMap_right CellItem.word).map Prod.fst).nodup_iff.1 hRn
    simp only [List.flatMap_cons, CellItem.word, List.map_cons, List.cons_append,
      List.nil_append, List.nodup_cons] at hn
    exact hn.1 (mem_itemSlots.2 ⟨i, hi, hm⟩)
  set ins := fun (o : Option L) =>
    CellItem.modifyWord (L := L) (W := Fin γ.numClosed ⊕ Fin β.numClosed)
      (CI := Fin α.numClosed ⊕ Fin β.numClosed) (OI := Fin α.numOpen ⊕ Fin β.numOpen)
      (OO := Fin γ.numOpen ⊕ Fin β.numOpen)
      fun w => w.flatMap (expandSlot s (0, o) [(s, [])]) with hins
  have hmark : ∀ o l, expandSlot s ((0 : ℕ), o) [(s, ([] : List (ℕ × Option L)))] (s, l) =
      [(0, o)] := fun o l => by
    rw [expandSlot_split (A := []) (C := []) (B := []) (by simp) (by simp), renameMark, if_pos rfl]
    simp [lastBrane]
  have hid : ∀ o, ∀ i : PairItem α β γ, s ∉ i.word.map Prod.fst → ins o i = i := fun o i hi => by
    have hw : i.word.flatMap (expandSlot s (0, o) [(s, [])]) = i.word :=
      flatMap_expandSlot_of_notMem fun z hz => by
        simpa using fun e : z.1 = s => hi (e ▸ List.mem_map_of_mem hz)
    cases i <;> simp_all [CellItem.modifyWord, CellItem.word]
  -- a term as a value at a list with the unit in front
  have hterm : ∀ P Q : List (ℕ × Option L), (P ++ Q).Perm (first :: rest) →
      ∀ D : List (ℕ × Option L), D = Q ++ P ++ [(1, lastBrane P)] →
      insertCircle s (0, lastBrane P) [(s, [])] (R ++ [.disc D, .edge 0 1]) =
        R.map (ins (lastBrane P)) ++ [.disc D, .edge 0 1] ∧
      IsFrozen cs (.disc [(0, lastBrane P)] :: .edge 1 0 ::
        .disc ((1, lastBrane P) :: (Q ++ P)) :: Rr) (0 :: 1 :: (Q ++ P).map Prod.fst) := by
    intro P Q hPQ D hD
    have hwm : ∀ z ∈ Q ++ P, z.1 ∈ (first :: rest).map Prod.fst := fun z hz =>
      List.mem_map_of_mem (hPQ.mem_iff.1 (by simp at hz ⊢; tauto))
    have hsD : s ∉ D.map Prod.fst := fun hm => by
      rw [hD, List.map_append, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
        exact hdis s (e ▸ hwm z hz) hsR
      · simp at hm
        omega
    refine ⟨?_, ?_⟩
    · rw [insertCircle_append]
      refine congrArg (R.map (ins (lastBrane P)) ++ ·) ?_
      change [ins (lastBrane P) (.disc D), ins (lastBrane P) (.edge 0 1)] = _
      rw [hid _ (.disc D) hsD]
      rfl
    have h2w : ∀ z ∈ Q ++ P, 2 ≤ z.1 := fun z hz =>
      h.two_le_of_mem (List.mem_append_left _ (hwm z hz))
    have hslots : (itemSlots (CellItem.disc [(0, lastBrane P)] :: .edge 1 0 ::
        .disc ((1, lastBrane P) :: (Q ++ P)) :: Rr)).Perm
          (0 :: 1 :: ((first :: rest).map Prod.fst ++ itemSlots Rr)) := by
      simp only [itemSlots, List.flatMap_cons, CellItem.word, List.nil_append, List.cons_append,
        List.map_cons, List.map_append]
      refine List.Perm.cons _ (List.Perm.cons _ ?_)
      simpa using ((List.perm_append_comm.trans hPQ).map Prod.fst).append_right _
    have hRrn : (itemSlots R).Perm (s :: itemSlots Rr) := by
      simpa [itemSlots, CellItem.word] using (hR.flatMap_right CellItem.word).map Prod.fst
    have hn : (0 :: 1 :: ((first :: rest).map Prod.fst ++ itemSlots Rr)).Nodup := by
      have hsub : ∀ v ∈ itemSlots Rr, v ∈ itemSlots R := fun v hv =>
        hRrn.mem_iff.2 (List.mem_cons_of_mem _ hv)
      have h2' : ∀ v ∈ (first :: rest).map Prod.fst ++ itemSlots Rr, 2 ≤ v := fun v hv => by
        rcases List.mem_append.1 hv with hv | hv
        · exact h.two_le_of_mem (List.mem_append_left _ hv)
        · exact h2R (hsub v hv)
      refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_cons.2
        ⟨fun hm => absurd (h2' 1 hm) (by omega), List.nodup_append.2
          ⟨hwn, (List.nodup_cons.1 (hRrn.nodup_iff.1 hRn)).2,
            fun v hv v' hv' e => hdis v hv (hsub v (e ▸ hv'))⟩⟩⟩
      rcases List.mem_cons.1 hm with e | hm
      exacts [absurd e (by omega), absurd (h2' 0 hm) (by omega)]
    refine hfr.transport hc h.circle (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self (hslots.nodup_iff.2 hn) (fun c' _ v hv => ?_)
      fun y hy hyC hyw hyS => ?_
    · simp at hv
      exact hRG (hRr hv)
    have hyR : y ∈ itemSlots R := by
      rw [IsCircleInsertion.itemSlots_before] at hy
      exact (List.mem_append.1 hy).resolve_left hyw
    obtain ⟨i, hi, hyi⟩ := mem_itemSlots.1 hyR
    have hiRr : i ∈ Rr := by
      rcases List.mem_cons.1 (hR.mem_iff.1 hi) with rfl | hi'
      · simp [CellItem.word] at hyi
        exact absurd (by simp [hyi]) hyC
      · exact hi'
    have hGends : (G.flatMap CellItem.ends).Nodup :=
      h.wellFormed.ends_perm.nodup_iff.2 h.wellFormed.nodup_slots
    have hends : ((CellItem.disc [(0, lastBrane P)] :: .edge 1 0 ::
        .disc ((1, lastBrane P) :: (Q ++ P)) :: Rr : List (PairItem α β γ)).flatMap
          CellItem.ends).Nodup := by
      have hRre : (Rr.flatMap CellItem.ends).Nodup := by
        have hRe : (R.flatMap CellItem.ends).Nodup := hGends.sublist
          (List.Sublist.flatMap (((List.Sublist.refl R).cons _).cons _) _)
        have := (hR.flatMap_right CellItem.ends).nodup_iff.1 hRe
        simpa [CellItem.ends] using this
      have h2e : ∀ v ∈ Rr.flatMap CellItem.ends, 2 ≤ v := fun v hv => by
        obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.1 hv
        exact h.two_le v (h.wellFormed.end_mem_slots (hRG (hRr hi)) hvi)
      simp only [List.flatMap_cons, CellItem.ends, List.nil_append, List.cons_append,
        List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨by omega, fun hm => absurd (h2e 1 hm) (by omega)⟩,
        fun hm => absurd (h2e 0 hm) (by omega), hRre⟩
    refine ⟨mem_itemSlots.2 ⟨i, by simp [hiRr], hyi⟩, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, not_or]
      have := h2R hyR
      refine ⟨by omega, by omega, fun hm => ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
      exact hyw (hwm z hz)
    · refine boundaryStep_eq_of_mem hGends hends ?_ hy (fun e he hze => ?_) h.wellFormed.ends_perm
      · rw [nextSlot_of_mem (hslots.nodup_iff.2 hn) (by simp [hiRr] : i ∈ _) hyi,
          nextSlot_of_mem h.wellFormed.nodup_slots (hRG hi) hyi]
      · rcases List.mem_cons.1 he with rfl | he
        · simp [CellItem.ends] at hze
        rcases List.mem_cons.1 he with rfl | he
        · refine absurd (show boundaryStep G y ∈ [s] from ?_) hyS
          rw [boundaryStep_apply, List.mem_singleton.1 hze, IsSplitGlue.oppositeEnd_eq,
            h.oppositeEnd_mark]
          exact List.mem_singleton_self s
        rcases List.mem_cons.1 (hR.mem_iff.1 he) with rfl | he'
        · simp [CellItem.ends] at hze
        · exact ⟨e, by simp [he'], rfl⟩
    · intro c' _ w hw hyw'
      simp at hw
      exact ⟨w, hRG (hRr hw), hyw'⟩
  -- the value with the unit in front
  set ψ := fun (o : Option L) (D : List (ℕ × Option L)) (y : Option (PairItem α β γ)) =>
    y.elim (CellItem.disc D : PairItem α β γ) (ins o) with hψ
  have hperm : (R.map some ++ [none, some (CellItem.edge 0 1 : PairItem α β γ)]).Perm
      (some (.disc [(s, lb)]) :: some (.edge 0 1) :: none :: Rr.map some) := by
    refine ((hR.map some).append_right _).trans ?_
    simp only [List.map_cons, List.cons_append]
    refine List.Perm.cons _ (List.perm_append_comm.trans ?_)
    exact List.Perm.swap _ _ _
  have hψmap : ∀ o D, (R.map some ++ [none, some (CellItem.edge 0 1 : PairItem α β γ)]).map
      (ψ o D) = R.map (ins o) ++ [.disc D, .edge 0 1] ∧
      (some (CellItem.disc [(s, lb)] : PairItem α β γ) :: some (.edge 0 1) :: none ::
        Rr.map some).map (ψ o D) = .disc [(0, o)] :: .edge 0 1 :: .disc D :: Rr := fun o D => by
    refine ⟨by simp [hψ, Function.comp_def, hins, CellItem.modifyWord], ?_⟩
    simp only [List.map_cons, List.map_map, hψ, Option.elim_some, Option.elim_none,
      Function.comp_def]
    rw [List.map_congr_left fun i hi => hid o i (hsRr i hi), List.map_id']
    simp [hins, CellItem.modifyWord, hmark]
  have hval : ∀ (o : Option L) (w : List (ℕ × Option L)) (l : Option L),
      F (.disc [(0, o)] :: .edge 0 1 :: .disc (w ++ [(1, l)]) :: Rr) =
        (sign K d * sign K (((1, l) :: w).length - 3 : ℕ)) •
          F (.disc [(0, o)] :: .edge 1 0 :: .disc ((1, l) :: w) :: Rr) := fun o w l => by
    have e₁ := hF.reverse [CellItem.disc [(0, o)]] 0 1 (.disc (w ++ [(1, l)]) :: Rr)
    have e₂ := hF.rotate [CellItem.disc [(0, o)], .edge 1 0] (1, l) w Rr
    simp only [List.cons_append, List.nil_append] at e₁ e₂
    rw [e₁, e₂, smul_smul, mul_assoc, ← sign_add]
    simp [sign]
  rw [cutSum_cons_of_eq_zero fun B Q => if_neg fun hh => hh.1 rfl]
  set Φ := fun P B Q : List (ℕ × Option L) => if WrapCond (first :: P) B Q then
      fillSum (hasRoom R) [s] B (fun bl =>
        normalValue K d F (insertCircle s (0, lastBrane (first :: P)) bl
          (R ++ [.disc (Q ++ (first :: P) ++ [(1, lastBrane (first :: P ++ B))]), .edge 0 1])))
      else 0 with hΦ
  have hB : ∀ P B Q, B ≠ [] → Φ P B Q = 0 := fun P B Q hne => by
    simp only [hΦ]
    split_ifs
    · rw [fillSum_cons, if_neg (by simp [hroom]), fillSum_nil, if_neg (by simpa using hne)]
    · rfl
  have hnil : ∀ P Q, WrapCond (first :: P) [] Q → Φ P [] Q = normalValue K d F
      (insertCircle s (0, lastBrane (first :: P)) [(s, [])]
        (R ++ [.disc (Q ++ (first :: P) ++ [(1, lastBrane (first :: P))]), .edge 0 1])) :=
    fun P Q hw => by
      simp only [hΦ, if_pos hw, fillSum_cons, hroom, Bool.false_eq_true, if_false, fillSum_nil,
        List.isEmpty_nil, if_true, List.append_nil]
  show cutSum Φ rest = 0
  obtain hr | ⟨r, hr⟩ | hr : rest = [] ∨ (∃ r, rest = [r]) ∨ 2 ≤ rest.length := by
    rcases rest with _ | ⟨r, _ | ⟨r', rest⟩⟩ <;> simp
  · subst hr
    simp [cutSum, wordSum, hΦ, WrapCond]
  · subst hr
    simp only [cutSum, wordSum]
    rw [hB [] [r] [] (by simp), add_zero, hnil _ _ (by simp [WrapCond]),
      hnil _ _ (by simp [WrapCond])]
    obtain ⟨i₁, hfr₁⟩ := hterm [first] [r] (List.Perm.refl _) _ rfl
    obtain ⟨i₂, hfr₂⟩ := hterm [first, r] [] (List.Perm.refl _) _ rfl
    rw [i₁, i₂]
    refine normalValue_add_eq_zero ?_ ?_
    · rw [itemLetters_append, itemLetters_append, hins, itemLetters_map_congr
        (f := fun w => w.flatMap (expandSlot s (0, lastBrane [first]) [(s, [])]))
        (f' := fun w => w.flatMap (expandSlot s (0, lastBrane [first, r]) [(s, [])]))
        (g := R) fun i _ => ?_]
      · simp only [itemLetters, List.flatMap_cons, List.flatMap_nil, CellItem.letters,
          CellItem.word, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.append_nil]
        rw [markerParity_swap_pair _ _ ?_]
        · simp [CellItem.degree, cellDim, detCount]
        · intro e
          have := hwn
          simp [e] at this
      · rw [List.map_flatMap, List.map_flatMap]
        refine List.flatMap_congr fun z _ => ?_
        by_cases e : z.1 = s
        · obtain ⟨z, l⟩ := z
          simp only at e
          rw [e, hmark, hmark]
          rfl
        · rw [IsCircleInsertion.expandSlot_of_notMem (by simpa using e),
            IsCircleInsertion.expandSlot_of_notMem (by simpa using e)]
    · have hdeg : ∀ y ∈ R.map some ++ [none, some (CellItem.edge 0 1 : PairItem α β γ)],
          (ψ (lastBrane [first]) ([r] ++ [first] ++ [(1, lastBrane [first])]) y).degree d =
          (ψ (lastBrane [first, r]) ([] ++ [first, r] ++ [(1, lastBrane [first, r])]) y).degree
            d := fun y hy => by
        rcases y with _ | y
        · rfl
        · simp only [hψ, Option.elim_some, hins]
          have hl : ∀ o, ((y.word.flatMap (expandSlot s (0, o) [(s, [])]))).length =
              y.word.length := fun o => by
            induction y.word with
            | nil => rfl
            | cons z w ih =>
              rw [List.flatMap_cons, List.length_append, ih, List.length_cons, expandSlot,
                List.length_cons]
              suffices blockAt [(s, ([] : List (ℕ × Option L)))] z.1 = [] by simp [this]; omega
              unfold blockAt
              by_cases e : z.1 = s <;> simp [List.lookup_cons, e, beq_false_of_ne]
          cases y <;> simp only [CellItem.modifyWord, CellItem.degree, cellDim, detCount,
            CellItem.word] at hl ⊢ <;> simp only [hl]
      obtain ⟨k, k₁, k₂⟩ := exists_sign_of_perm (K := K) (d := d) hF hperm hdeg
      simp only [(hψmap _ _).1, (hψmap _ _).2] at k₁ k₂
      rw [k₁, k₂]
      refine congrArg (sign K k • ·) ?_
      rw [hval, hval]
      refine congrArg (_ • ·) ?_
      have hl₁ : lastBrane [first] = first.2 := rfl
      have hl₂ : lastBrane [first, r] = r.2 := rfl
      simp only [List.cons_append, List.nil_append, hl₁, hl₂, List.map_cons, List.map_nil]
        at hfr₁ hfr₂ ⊢
      rw [hFdef, glueValue_unit_three (q := r) (r := first) hfr₁,
        glueValue_unit_three (q := first) (r := r) hfr₂, ← hFdef]
      have e := hF.rotate [] r [first] Rr
      simpa [sign] using e
  · rw [cutSum, ← wordSum_zero rest]
    refine wordSum_congr fun P v hPv => ?_
    rw [← wordSum_zero v]
    refine wordSum_congr fun B Q hBQ => ?_
    by_cases hne : B = []
    swap
    · exact hB P B Q hne
    subst hne
    have hPQ : (first :: P) ++ Q = first :: rest := by rw [← hPv, ← hBQ]; simp
    have hlen : 3 ≤ (Q ++ first :: P).length := by
      have := congrArg List.length hPQ
      simp at this ⊢
      omega
    rw [hnil P Q (by simp [WrapCond] at hlen ⊢; omega)]
    obtain ⟨i₁, hfr₁⟩ := hterm (first :: P) Q (List.Perm.of_eq hPQ) _ rfl
    rw [i₁]
    obtain ⟨k, k₁, -⟩ := exists_sign_of_perm (K := K) (d := d) hF hperm
      (f₁ := ψ (lastBrane (first :: P)) (Q ++ (first :: P) ++ [(1, lastBrane (first :: P))]))
      (f₂ := ψ (lastBrane (first :: P)) (Q ++ (first :: P) ++ [(1, lastBrane (first :: P))]))
      (fun _ _ => rfl)
    simp only [(hψmap _ _).1, (hψmap _ _).2] at k₁
    rw [normalValue, k₁, hval, hFdef, glueValue_unit_large hlen hfr₁]
    have h0 : ∀ r : K, r • (0 : SurfaceChains K d α γ) = 0 :=
      fun r => smul_zero (A := SurfaceChains K d α γ) r
    exact (congrArg (_ • ·) ((congrArg (_ • ·) (h0 _)).trans (h0 _))).trans (h0 _)

end CellList

end ChainFactorization
