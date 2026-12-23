/-
The crossings of a diagram that fits two discs apart.
-/
import Canon.FoamCategories.Ball.Proofs.ApartExchange.Signs
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.Interchange.ApartInsertion
import Canon.Lemmas.FloerLinks.TangleMaps.Middle
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap

/-!
# Crossings of a diagram that fits two discs apart

Each crossing is in the first disc, numbered last, in the second, numbered last after the
renumbering, or between the two.  Diagrams around a square of changes in the discs share the
crossings between, and their choices are given by the values at the three kinds.

## Main results

* `FloerLinks.LocalMaps.exists_corner`: the three kinds of crossings.
* `FloerLinks.LocalMaps.Corner.sameOuter_iff`, `FloerLinks.LocalMaps.Corner.sameOuter_iff'`:
  equal choices outside one of the discs.
* `FloerLinks.LocalMaps.Corner.renumberSign_eq`: the sign of the renumbering.
-/

noncomputable section

open FoamCat GlFoam Set
open FloerLinks.MoveStep (crossingEnds crossingEnds_injective)

namespace FloerLinks.LocalMaps

variable {D X Y : DrawnDiagram} {U W : Set (ℝ × ℝ)} {m m' k : ℕ}

/-- The sign of a parity. -/
def paritySign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- The sign of a sum of parities. -/
theorem paritySign_add : ∀ y z : ZMod 2, paritySign (y + z) = paritySign y * paritySign z := by
  decide

/-- The crossing is outside both sets. -/
def IsBetween (D : DrawnDiagram) (U W : Set (ℝ × ℝ)) (c : Fin D.numCrossings) : Prop :=
  ¬InDisc D U (D.overEdge c) ∧ ¬InDisc D W (D.overEdge c)

/-- Crossings with the same ends lie between alike. -/
theorem isBetween_congr {x : Fin X.numCrossings} {y : Fin Y.numCrossings}
    (h : crossingEnds X x = crossingEnds Y y) : IsBetween X U W x ↔ IsBetween Y U W y :=
  and_congr (not_congr (Interchange.inDisc_crossing_congr h).1)
    (not_congr (Interchange.inDisc_crossing_congr h).1)

/-- A renumbered crossing has the ends of the crossing. -/
theorem crossingEnds_renumber (π : Equiv.Perm (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    crossingEnds (renumber D π) (π c) = crossingEnds D c := by
  simp [crossingEnds]

/-- A crossing is in the first disc if and only if it is numbered last. -/
theorem le_iff_inDisc_first (h : AgreeOutside X Y U m) (c : Fin X.numCrossings) :
    m ≤ (c : ℕ) ↔ InDisc X U (X.overEdge c) :=
  (Interchange.le_iff_inDisc h.1.convex h.2.2.1 h.2.2.2.2.2.1 c).1

/-- A crossing is in the second disc if and only if its new number is last. -/
theorem le_iff_inDisc_second {π : Equiv.Perm (Fin X.numCrossings)}
    (h : AgreeOutside (renumber X π) Y W k) (c : Fin X.numCrossings) :
    k ≤ (π c : ℕ) ↔ InDisc X W (X.overEdge c) := by
  rw [(Interchange.le_iff_inDisc h.1.convex h.2.2.1 h.2.2.2.2.2.1 (π c)).1]
  exact (Interchange.inDisc_crossing_congr (crossingEnds_renumber π c)).1

/-- A crossing between is in each diagram that agrees outside the first disc. -/
theorem exists_between_twin (h : AgreeOutside X Y U m) {c : Fin X.numCrossings}
    (hc : IsBetween X U W c) :
    ∃ c', IsBetween Y U W c' ∧ crossingEnds Y c' = crossingEnds X c := by
  obtain ⟨c', -, e⟩ := Interchange.exists_outer_twin h
    (not_le.1 fun hle => hc.1 ((le_iff_inDisc_first h c).1 hle))
  exact ⟨c', (isBetween_congr e).2 hc, e⟩

/-- A crossing between is in each diagram that agrees, renumbered, outside the second disc. -/
theorem exists_between_twin_renumber {π : Equiv.Perm (Fin X.numCrossings)}
    {π' : Equiv.Perm (Fin Y.numCrossings)}
    (h : AgreeOutside (renumber X π) (renumber Y π') W k) {c : Fin X.numCrossings}
    (hc : IsBetween X U W c) :
    ∃ c', IsBetween Y U W c' ∧ crossingEnds Y c' = crossingEnds X c := by
  obtain ⟨j, -, e⟩ := Interchange.exists_outer_twin h
    (not_le.1 fun hle => hc.2 ((le_iff_inDisc_second h c).1 hle))
  obtain ⟨c', rfl⟩ := π'.surjective j
  rw [crossingEnds_renumber, crossingEnds_renumber] at e
  exact ⟨c', (isBetween_congr e).2 hc, e⟩

/-- The same crossing outside has one number in diagrams that agree outside. -/
theorem val_eq_of_ends (h : AgreeOutside X Y U m) {x : Fin X.numCrossings}
    {y : Fin Y.numCrossings} (hx : (x : ℕ) < m) (e : crossingEnds Y y = crossingEnds X x) :
    (y : ℕ) = x := by
  obtain ⟨-, -, -, -, -, -, hf', -, hcr⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hcr x ⟨x, hx.trans_le hf'.1⟩ rfl hx
  exact congrArg Fin.val (crossingEnds_injective Y
    (e.trans (by simp only [crossingEnds, h₁, h₂, h₃, h₄] :
      crossingEnds X x = crossingEnds Y ⟨x, hx.trans_le hf'.1⟩)))

/-- Crossings of one place inside have the same ends in diagrams that agree inside. -/
theorem ends_eq_of_sameInside (h : SameInside X Y U m m') {x : Fin X.numCrossings}
    {y : Fin Y.numCrossings} {i : ℕ} (hx : (x : ℕ) = m + i) (hy : (y : ℕ) = m' + i) :
    crossingEnds Y y = crossingEnds X x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2.2 x y (by omega) (by omega)
  simp only [crossingEnds, h₁, h₂, h₃, h₄]

/-- The crossings of a diagram between two discs, with given ends, in the first, numbered from `m`
on, and in the second, numbered from `k` on after the renumbering `π`. -/
structure Corner {O : Type} (ends : O → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
    (D : DrawnDiagram) (π : Equiv.Perm (Fin D.numCrossings)) (m k p q : ℕ) where
  /-- The three kinds. -/
  equiv : O ⊕ (Fin p ⊕ Fin q) ≃ Fin D.numCrossings
  /-- The crossings between have the given ends. -/
  ends_between : ∀ o, crossingEnds D (equiv (.inl o)) = ends o
  /-- Those in the first disc are numbered last. -/
  first : ∀ i, (equiv (.inr (.inl i)) : ℕ) = m + i
  /-- Those in the second disc are numbered last after the renumbering. -/
  second : ∀ j, (π (equiv (.inr (.inr j))) : ℕ) = k + j
  /-- Those between come before the first disc. -/
  between_lt : ∀ o, (equiv (.inl o) : ℕ) < m
  /-- Those between come before the second disc. -/
  between_lt' : ∀ o, (π (equiv (.inl o)) : ℕ) < k
  /-- Those in the second disc come before the first. -/
  second_lt : ∀ j, (equiv (.inr (.inr j)) : ℕ) < m
  /-- Those in the first disc come before the second. -/
  first_lt : ∀ i, (π (equiv (.inr (.inl i))) : ℕ) < k

/-- **A diagram that fits two discs apart has the three kinds of crossings.** -/
theorem exists_corner {O : Type} {ends : O → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
    (hinj : Function.Injective ends) {π : Equiv.Perm (Fin D.numCrossings)} {p q : ℕ}
    (hUW : Disjoint U W) (hU : AgreeOutside D X U m) (hW : AgreeOutside (renumber D π) Y W k)
    (hto : ∀ o, ∃ c, IsBetween D U W c ∧ crossingEnds D c = ends o)
    (hfrom : ∀ c, IsBetween D U W c → ∃ o, crossingEnds D c = ends o)
    (hp : D.numCrossings = m + p) (hq : D.numCrossings = k + q) :
    Nonempty (Corner ends D π m k p q) := by
  choose j hj hje using hto
  have hex : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → (π c : ℕ) < k := fun c hc => not_le.1 fun hk =>
    Set.disjoint_left.1 hUW ((le_iff_inDisc_first hU c).1 hc).1
      ((le_iff_inDisc_second hW c).1 hk).1
  have hjm : ∀ o, (j o : ℕ) < m := fun o =>
    not_le.1 fun h => (hj o).1 ((le_iff_inDisc_first hU _).1 h)
  have hjk : ∀ o, (π (j o) : ℕ) < k := fun o =>
    not_le.1 fun h => (hj o).2 ((le_iff_inDisc_second hW _).1 h)
  let u : Fin p → Fin D.numCrossings := fun i => ⟨m + i, by have := i.2; omega⟩
  let w : Fin q → Fin D.numCrossings := fun i => π.symm ⟨k + i, by have := i.2; omega⟩
  have hwk : ∀ i, (π (w i) : ℕ) = k + i := fun i => by simp [w]
  have hwm : ∀ i, (w i : ℕ) < m := fun i => not_le.1 fun h => by
    have := hex _ h
    have := hwk i
    omega
  have hbij : Function.Bijective (Sum.elim j (Sum.elim u w)) := by
    refine ⟨fun x y hxy => ?_, fun c => ?_⟩
    · have hm := congrArg Fin.val hxy
      have hk := congrArg (fun c => (π c : ℕ)) hxy
      rcases x with o | i | i <;> rcases y with o' | i' | i' <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hxy hm hk
      · exact congrArg Sum.inl (hinj (by rw [← hje o, ← hje o', hxy]))
      · have := hjm o
        simp only [u] at hm
        omega
      · have := hjk o
        have := hwk i'
        omega
      · have := hjm o'
        simp only [u] at hm
        omega
      · simp only [u] at hm
        rw [show i = i' from Fin.ext (by omega)]
      · have := hwm i'
        simp only [u] at hm
        omega
      · have := hjk o'
        have := hwk i
        omega
      · have := hwm i
        simp only [u] at hm
        omega
      · have := hwk i
        have := hwk i'
        rw [show i = i' from Fin.ext (by omega)]
    · rcases le_or_gt m (c : ℕ) with hm | hm
      · exact ⟨.inr (.inl ⟨(c : ℕ) - m, by have := c.2; omega⟩),
          Fin.ext (Nat.add_sub_cancel' hm)⟩
      rcases le_or_gt k (π c : ℕ) with hk | hk
      · refine ⟨.inr (.inr ⟨(π c : ℕ) - k, by have := (π c).2; omega⟩), π.injective (Fin.ext ?_)⟩
        exact (hwk _).trans (Nat.add_sub_cancel' hk)
      · obtain ⟨o, ho⟩ := hfrom c ⟨fun h => hm.not_ge ((le_iff_inDisc_first hU c).2 h),
          fun h => hk.not_ge ((le_iff_inDisc_second hW c).2 h)⟩
        exact ⟨.inl o, crossingEnds_injective D ((hje o).trans ho.symm)⟩
  exact ⟨{ equiv := Equiv.ofBijective _ hbij, ends_between := hje, first := fun i => rfl
           second := hwk, between_lt := hjm, between_lt' := hjk, second_lt := hwm
           first_lt := fun i => hex _ (Nat.le_add_right _ _) }⟩

namespace Corner

variable {O : Type} {ends : O → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
  {π : Equiv.Perm (Fin X.numCrossings)} {π' : Equiv.Perm (Fin Y.numCrossings)} {p p' q q' k' : ℕ}
  (C : Corner ends X π m k p q)

/-- The values of a choice at the three kinds. -/
def value (r : X.State) (x : O ⊕ (Fin p ⊕ Fin q)) : ℕ :=
  r (C.equiv x)

/-- The values determine the choice. -/
theorem value_injective : Function.Injective C.value := fun r r' h => funext fun c => by
  obtain ⟨x, rfl⟩ := C.equiv.surjective c
  exact Fin.ext (congrFun h x)

/-- The values are below two. -/
theorem value_lt (hX : X.IsUncoloured) (r : X.State) (x : O ⊕ (Fin p ⊕ Fin q)) :
    C.value r x < 2 :=
  TangleMaps.state_lt_two hX r _

/-- A choice is known by its values at the three kinds. -/
theorem eq_of_values {x y : X.State} (ho : ∀ o, C.value x (.inl o) = C.value y (.inl o))
    (hu : ∀ i, C.value x (.inr (.inl i)) = C.value y (.inr (.inl i)))
    (hw : ∀ j, C.value x (.inr (.inr j)) = C.value y (.inr (.inr j))) : x = y :=
  C.value_injective (funext fun z => by
    rcases z with o | i | j
    exacts [ho o, hu i, hw j])

/-- Every family of values below two is that of a choice. -/
theorem exists_value (hX : X.IsUncoloured) (v : O ⊕ (Fin p ⊕ Fin q) → ℕ) (hv : ∀ x, v x < 2) :
    ∃ r : X.State, C.value r = v := by
  refine ⟨fun c => ⟨v (C.equiv.symm c), ?_⟩, funext fun x => ?_⟩
  · simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hX _, min_self]
    exact hv _
  · simp [value]

/-- The choices inside the first disc. -/
theorem innerState_eq (hp : X.numCrossings = m + p) (r : X.State) (i : ℕ) :
    innerState X m r i = if h : i < p then C.value r (.inr (.inl ⟨i, h⟩)) else 0 := by
  unfold innerState
  by_cases h : i < p
  · rw [dif_pos (show m + i < X.numCrossings by omega), dif_pos h]
    exact congrArg (fun c => (r c : ℕ)) (Fin.ext (C.first ⟨i, h⟩).symm)
  · rw [dif_neg (by omega), dif_neg h]

/-- The choices inside the second disc, renumbered. -/
theorem innerState_eq' (hX : X.IsUncoloured) (hq : X.numCrossings = k + q) (r : X.State)
    (i : ℕ) :
    innerState (renumber X π) k (renumberState π hX r) i =
      if h : i < q then C.value r (.inr (.inr ⟨i, h⟩)) else 0 := by
  unfold innerState
  by_cases h : i < q
  · have hlt : k + i < (renumber X π).numCrossings := by
      show k + i < X.numCrossings
      omega
    rw [dif_pos hlt, dif_pos h]
    refine (congrArg (fun c => (renumberState π hX r c : ℕ))
      (Fin.ext (C.second ⟨i, h⟩).symm : (⟨k + i, hlt⟩ : Fin _) = π (C.equiv _))).trans ?_
    exact (renumberMatch X π).val_stateEquiv hX (uncoloured_renumber π hX) r _
  · rw [dif_neg (show ¬k + i < X.numCrossings by omega), dif_neg h]

/-- The order of the numbers at a corner. -/
theorem orders :
    (∀ o i, (C.equiv (.inl o) : ℕ) < C.equiv (.inr (.inl i))) ∧
      (∀ i j, (C.equiv (.inr (.inr j)) : ℕ) < C.equiv (.inr (.inl i))) ∧
      (∀ o j, (π (C.equiv (.inl o)) : ℕ) < π (C.equiv (.inr (.inr j)))) ∧
      ∀ i j, (π (C.equiv (.inr (.inl i))) : ℕ) < π (C.equiv (.inr (.inr j))) := by
  refine ⟨fun o i => ?_, fun i j => ?_, fun o j => ?_, fun i j => ?_⟩
  · rw [C.first]; exact (C.between_lt o).trans_le (Nat.le_add_right _ _)
  · rw [C.first]; exact (C.second_lt j).trans_le (Nat.le_add_right _ _)
  · rw [C.second]; exact (C.between_lt' o).trans_le (Nat.le_add_right _ _)
  · rw [C.second]; exact (C.first_lt i).trans_le (Nat.le_add_right _ _)

/-- The crossings between and in the second disc have the same numbers across a change in the
first. -/
theorem val_eq {C' : Corner ends Y π' m k' p' q} (h : AgreeOutside X Y U m)
    (hin : SameInside (renumber Y π') (renumber X π) W k' k) :
    (∀ o, (C'.equiv (.inl o) : ℕ) = C.equiv (.inl o)) ∧
      ∀ j, (C'.equiv (.inr (.inr j)) : ℕ) = C.equiv (.inr (.inr j)) := by
  refine ⟨fun o => val_eq_of_ends h (C.between_lt o)
    ((C'.ends_between o).trans (C.ends_between o).symm), fun j => ?_⟩
  have e := ends_eq_of_sameInside hin (C'.second j) (C.second j)
  rw [crossingEnds_renumber, crossingEnds_renumber] at e
  exact val_eq_of_ends h (C.second_lt j) e.symm

/-- The crossings between and in the first disc have the same new numbers across a change in the
second. -/
theorem val_eq' {C' : Corner ends Y π' m' k p q'}
    (h : AgreeOutside (renumber X π) (renumber Y π') W k) (hin : SameInside X Y U m m') :
    (∀ o, (π' (C'.equiv (.inl o)) : ℕ) = π (C.equiv (.inl o))) ∧
      ∀ i, (π' (C'.equiv (.inr (.inl i))) : ℕ) = π (C.equiv (.inr (.inl i))) := by
  refine ⟨fun o => val_eq_of_ends h (C.between_lt' o) ?_,
    fun i => val_eq_of_ends h (C.first_lt i) ?_⟩
  · rw [crossingEnds_renumber, crossingEnds_renumber, C'.ends_between, C.ends_between]
  · rw [crossingEnds_renumber, crossingEnds_renumber]
    exact ends_eq_of_sameInside hin (C.first i) (C'.first i)

/-- **Equal choices outside the first disc.** -/
theorem sameOuter_iff {C' : Corner ends Y π' m k' p' q} (h : AgreeOutside X Y U m)
    (hin : SameInside (renumber Y π') (renumber X π) W k' k) (r : X.State) (a : Y.State) :
    SameOuter X Y m r a ↔ (∀ o, C.value r (.inl o) = C'.value a (.inl o)) ∧
      ∀ j, C.value r (.inr (.inr j)) = C'.value a (.inr (.inr j)) := by
  obtain ⟨ho, hs⟩ := C.val_eq (C' := C') h hin
  refine ⟨fun hra => ⟨fun o => hra _ _ (ho o).symm (C.between_lt o),
    fun j => hra _ _ (hs j).symm (C.second_lt j)⟩, fun hv c c' hcc hc => ?_⟩
  obtain ⟨x, rfl⟩ := C.equiv.surjective c
  rcases x with o | i | j
  · rw [show c' = C'.equiv (.inl o) from Fin.ext (hcc.symm.trans (ho o).symm)]
    exact hv.1 o
  · have := C.first i
    omega
  · rw [show c' = C'.equiv (.inr (.inr j)) from Fin.ext (hcc.symm.trans (hs j).symm)]
    exact hv.2 j

/-- **Equal choices outside the second disc.** -/
theorem sameOuter_iff' {C' : Corner ends Y π' m' k p q'} (hX : X.IsUncoloured)
    (hY : Y.IsUncoloured) (h : AgreeOutside (renumber X π) (renumber Y π') W k)
    (hin : SameInside X Y U m m') (r : X.State) (b : Y.State) :
    SameOuter (renumber X π) (renumber Y π') k (renumberState π hX r) (renumberState π' hY b) ↔
      (∀ o, C.value r (.inl o) = C'.value b (.inl o)) ∧
        ∀ i, C.value r (.inr (.inl i)) = C'.value b (.inr (.inl i)) := by
  obtain ⟨ho, hs⟩ := C.val_eq' (C' := C') h hin
  have hl := fun c => (renumberMatch X π).val_stateEquiv hX (uncoloured_renumber π hX) r c
  have hr := fun c => (renumberMatch Y π').val_stateEquiv hY (uncoloured_renumber π' hY) b c
  refine ⟨fun hrb => ⟨fun o => ?_, fun i => ?_⟩, fun hv c c' hcc hc => ?_⟩
  · exact (hl _).symm.trans ((hrb _ _ (ho o).symm (C.between_lt' o)).trans (hr _))
  · exact (hl _).symm.trans ((hrb _ _ (hs i).symm (C.first_lt i)).trans (hr _))
  obtain ⟨d, rfl⟩ := π.surjective c
  obtain ⟨d', rfl⟩ := π'.surjective c'
  refine (hl d).trans (Eq.trans ?_ (hr d').symm)
  obtain ⟨x, rfl⟩ := C.equiv.surjective d
  rcases x with o | i | j
  · rw [π'.injective (Fin.ext (hcc.symm.trans (ho o).symm) : π' d' = π' (C'.equiv (.inl o)))]
    exact hv.1 o
  · rw [π'.injective
      (Fin.ext (hcc.symm.trans (hs i).symm) : π' d' = π' (C'.equiv (.inr (.inl i))))]
    exact hv.2 i
  · have := C.second j
    omega

variable [Fintype O]

/-- The degree of a choice modulo two is the sum of its values. -/
theorem cast_stateDegree (r : X.State) :
    (X.stateDegree r : ZMod 2) = ∑ x, (C.value r x : ZMod 2) := by
  rw [DrawnDiagram.stateDegree, Int.cast_neg, ZMod.neg_eq_self_mod_two, Int.cast_sum,
    ← C.equiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [DrawnDiagram.crossingSign]
  split_ifs <;> simp [value, ZMod.neg_eq_self_mod_two]

/-- **The sign of the renumbering** is that of the inversions of the two numberings. -/
theorem renumberSign_eq (r : X.State) :
    renumberSign (D' := renumber X π) π r = paritySign (inversions
      (fun x => (C.equiv x : ℕ)) (fun x => (π (C.equiv x) : ℕ))
      fun x => (C.value r x : ZMod 2)) := by
  classical
  have key : ∀ z : ℤ, ((z.negOnePow : ℤˣ) : ℤ) = paritySign (z : ZMod 2) := fun z => by
    rcases Int.even_or_odd z with h | h
    · rw [Int.negOnePow_even z h, paritySign, if_pos (h.intCast_zmod_two)]
      rfl
    · rw [Int.negOnePow_odd z h, paritySign, if_neg]
      · rfl
      · rw [h.intCast_zmod_two]
        decide
  rw [renumberSign, key]
  refine congrArg paritySign ?_
  rw [Finset.sum_filter, Int.cast_sum, Fintype.sum_prod_type]
  refine Eq.trans ?_ (inversions_comp C.equiv (fun c : Fin X.numCrossings => (c : ℕ))
    (fun c => (π c : ℕ)) fun c => ((r c : ℕ) : ZMod 2))
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a < b ∧ π b < π a
  · rw [if_pos h, if_pos (show (a : ℕ) < b ∧ (π b : ℕ) < π a from h)]
    push_cast
    rfl
  · rw [if_neg h, if_neg (show ¬((a : ℕ) < b ∧ (π b : ℕ) < π a) from h), Int.cast_zero]

end Corner

end FloerLinks.LocalMaps

end
