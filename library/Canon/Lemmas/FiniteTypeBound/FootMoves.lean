/-
Chord diagrams on a line, renumberings of their feet, and their classes modulo the four-term
relations on the circle.
-/
import Canon.Lemmas.ChordDiagram.Splice
import Canon.Topology.Knot.FiniteType.Vassiliev

/-!
# Moving one foot of a linearised chord diagram

A linear chord diagram `D` gives a chord diagram on the circle, hence a class
`LinearChordDiagram.circleClass R D` in the space of chord diagrams on a circle; every diagram on
the circle arises.  Moving the foot at the position `i` to the position `t` is a renumbering of
the feet (`LinearChordDiagram.moveFoot`), and the four-term relation says that the alternating
sum of the four diagrams in which the moved foot lands just before and just after the two feet of
another chord is zero (`LinearChordDiagram.circleClass_fourTerm`).
-/

noncomputable section

namespace LinearChordDiagram

/-- The partner of a foot of a linear chord diagram is again a foot. -/
theorem pair_lt_numFeet (D : LinearChordDiagram) {i : ℕ} (h : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra hc
  have h1 := (D.pair_eq_self (D.pair i)).2 (not_lt.1 hc)
  rw [D.pair_pair] at h1
  have := (D.pair_eq_self i).1 h1.symm
  omega

/-- The two feet of a chord are different. -/
theorem pair_ne_of_lt (D : LinearChordDiagram) {i : ℕ} (h : i < 2 * D.degree) : D.pair i ≠ i :=
  fun e => absurd ((D.pair_eq_self i).1 e) (not_le.2 h)

/-- The partner map of a linear chord diagram is injective. -/
theorem pair_inj (D : LinearChordDiagram) {a b : ℕ} : D.pair a = D.pair b ↔ a = b :=
  ⟨fun h => by rw [← D.pair_pair a, h, D.pair_pair], congrArg _⟩

/-- A linear chord diagram with its feet renumbered by a permutation that fixes all numbers
beyond the feet. -/
def renumber (D : LinearChordDiagram) (σ : Equiv.Perm ℕ)
    (hσ : ∀ j, 2 * D.degree ≤ j → σ j = j) : LinearChordDiagram where
  degree := D.degree
  pair j := σ (D.pair (σ.symm j))
  pair_pair j := by simp [D.pair_pair]
  pair_eq_self j := by
    rw [← σ.symm.injective.eq_iff, σ.symm_apply_apply, D.pair_eq_self]
    constructor
    · intro h
      have e := hσ _ h
      rw [σ.apply_symm_apply] at e
      rw [e]
      exact h
    · intro h
      have e : σ.symm j = j := by rw [Equiv.symm_apply_eq, hσ j h]
      rw [e]
      exact h

/-- The new number of the foot `j` when the foot `i` is moved to the position `t` and the feet in
between are shifted by one. -/
def moveFun (i t j : ℕ) : ℕ :=
  if j = i then t
  else if i < j ∧ j ≤ t then j - 1
  else if t ≤ j ∧ j < i then j + 1
  else j

/-- Moving a foot back undoes the move. -/
theorem moveFun_moveFun (i t j : ℕ) : moveFun t i (moveFun i t j) = j := by
  unfold moveFun
  split_ifs <;> omega

/-- The renumbering of the feet that moves the foot `i` to the position `t`. -/
def movePerm (i t : ℕ) : Equiv.Perm ℕ where
  toFun := moveFun i t
  invFun := moveFun t i
  left_inv := moveFun_moveFun i t
  right_inv := moveFun_moveFun t i

/-- The linear chord diagram with the foot `i` moved to the position `t`; it is the diagram
itself if one of the two numbers is not the number of a foot. -/
def moveFoot (D : LinearChordDiagram) (i t : ℕ) : LinearChordDiagram :=
  D.renumber (if i < 2 * D.degree ∧ t < 2 * D.degree then movePerm i t else 1) fun j hj => by
    split_ifs with h
    · show moveFun i t j = j
      unfold moveFun
      split_ifs <;> omega
    · rfl

/-- Moving a foot does not change the number of chords. -/
theorem degree_moveFoot (D : LinearChordDiagram) (i t : ℕ) :
    (D.moveFoot i t).degree = D.degree := rfl

/-- The partner map after a foot is moved. -/
theorem pair_moveFoot (D : LinearChordDiagram) {i t : ℕ} (hi : i < 2 * D.degree)
    (ht : t < 2 * D.degree) (j : ℕ) :
    (D.moveFoot i t).pair j = moveFun i t (D.pair (moveFun t i j)) := by
  show (if i < 2 * D.degree ∧ t < 2 * D.degree then movePerm i t else 1 : Equiv.Perm ℕ) _ = _
  rw [if_pos ⟨hi, ht⟩]
  rfl

/-- Moving a foot to its own position changes nothing. -/
theorem moveFoot_self (D : LinearChordDiagram) (i : ℕ) : D.moveFoot i i = D := by
  have h : (if i < 2 * D.degree ∧ i < 2 * D.degree then movePerm i i else 1) = 1 := by
    split_ifs with h
    · refine Equiv.ext fun j => ?_
      show moveFun i i j = j
      unfold moveFun
      split_ifs <;> omega
    · rfl
  refine LinearChordDiagram.ext rfl (funext fun j => ?_)
  simp only [moveFoot, renumber, h]
  rfl

/-- Two successive moves of one foot are one move. -/
theorem moveFoot_moveFoot (D : LinearChordDiagram) {i t u : ℕ} (hi : i < 2 * D.degree)
    (ht : t < 2 * D.degree) (hu : u < 2 * D.degree) :
    (D.moveFoot i t).moveFoot t u = D.moveFoot i u := by
  refine LinearChordDiagram.ext rfl (funext fun j => ?_)
  have e : ∀ (a b c x : ℕ), moveFun b c (moveFun a b x) = moveFun a c x := fun a b c x => by
    unfold moveFun
    split_ifs <;> omega
  rw [pair_moveFoot _ (show t < 2 * (D.moveFoot i t).degree from ht)
    (show u < 2 * (D.moveFoot i t).degree from hu), pair_moveFoot D hi ht, pair_moveFoot D hi hu,
    e, e]

/-- The number `f` names the chords of `D`: two feet get one name exactly when they belong to one
chord. -/
def IsNaming (D : LinearChordDiagram) (f : ℕ → ℕ) : Prop :=
  ∀ a < 2 * D.degree, ∀ b < 2 * D.degree, f a = f b ↔ (b = a ∨ b = D.pair a)

/-- Naming a chord by its first foot is a naming. -/
theorem isNaming_min (D : LinearChordDiagram) : D.IsNaming fun j => min j (D.pair j) := by
  intro a _ b _
  constructor
  · intro h
    simp only at h
    rcases min_choice a (D.pair a) with ha | ha <;> rcases min_choice b (D.pair b) with hb | hb <;>
      rw [ha, hb] at h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, D.pair_pair])
    · exact Or.inr h.symm
    · exact Or.inl (D.pair_inj.1 h).symm
  · rintro (rfl | rfl)
    · rfl
    · simp only [D.pair_pair, min_comm]

/-- The word of a linear chord diagram in the names `f`, as a family of words on one circle. -/
def namedWord (D : LinearChordDiagram) (f : ℕ → ℕ) : Fin 1 → List ℕ :=
  fun _ => (List.range (2 * D.degree)).map f

/-- The word of a linear chord diagram in the names of a naming is a Gauss code. -/
theorem isCode_namedWord {D : LinearChordDiagram} {f : ℕ → ℕ} (hf : D.IsNaming f) :
    ChordDiagram.IsCode (D.namedWord f) := by
  classical
  intro c x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at ha
  rw [Fin.sum_univ_one, namedWord, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hs : ((List.range (2 * D.degree)).filter ((fun y => y == f a) ∘ f)).toFinset =
      {a, D.pair a} := by
    ext b
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp_apply,
      beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, h⟩
      exact (hf a ha b hb).1 h.symm
    · intro h
      have hb : b < 2 * D.degree := by
        rcases h with rfl | rfl
        exacts [ha, D.pair_lt_numFeet ha]
      exact ⟨hb, ((hf a ha b hb).2 h).symm⟩
  rw [hs, Finset.card_pair (D.pair_ne_of_lt ha).symm]

/-- The chord diagram on the circle of a linear chord diagram, modulo the four-term relations. -/
def circleClass (R : Type*) [CommRing R] (D : LinearChordDiagram) : ChordDiagram.Space R 1 :=
  ChordDiagram.Space.ofWords R (D.namedWord fun j => min j (D.pair j))

variable {R : Type*} [CommRing R]

/-- The class of a linear chord diagram does not depend on the names of its chords. -/
theorem circleClass_eq_ofWords {D : LinearChordDiagram} {f : ℕ → ℕ} (hf : D.IsNaming f) :
    D.circleClass R = ChordDiagram.Space.ofWords R (D.namedWord f) := by
  have hmin := isCode_namedWord D.isNaming_min
  have hfeq : D.namedWord f =
      fun c => (D.namedWord (fun j => min j (D.pair j)) c).map f := by
    funext c
    rw [namedWord, namedWord, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    rcases min_choice j (D.pair j) with h | h <;> simp only [Function.comp_apply, h]
    exact (hf j hj _ (D.pair_lt_numFeet hj)).2 (Or.inr rfl)
  have hinj : ∀ a ∈ ChordDiagram.flat (D.namedWord fun j => min j (D.pair j)),
      ∀ b ∈ ChordDiagram.flat (D.namedWord fun j => min j (D.pair j)), f a = f b → a = b := by
    have hmem : ∀ a ∈ ChordDiagram.flat (D.namedWord fun j => min j (D.pair j)),
        a < 2 * D.degree ∧ a ≤ D.pair a := by
      intro a ha
      obtain ⟨c, hc⟩ := ChordDiagram.mem_flat.1 ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      rw [List.mem_range] at hj
      rcases min_choice j (D.pair j) with h | h <;> simp only [h]
      · exact ⟨hj, by omega⟩
      · exact ⟨D.pair_lt_numFeet hj, by rw [D.pair_pair]; omega⟩
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := hmem a ha
    obtain ⟨hb1, hb2⟩ := hmem b hb
    rcases (hf a ha1 b hb1).1 hab with h | h
    · exact h.symm
    · subst h
      rw [D.pair_pair] at hb2
      omega
  rw [circleClass, hfeq, ChordDiagram.Space.ofWords_of_isCode R hmin,
    ChordDiagram.Space.ofWords_of_isCode R (hmin.map f hinj), ChordDiagram.OnCircles.mk_map hmin f
      hinj]

/-- The word after moving a foot: the moved name is taken out and put back at the new place. -/
theorem namedWord_moveFoot (D : LinearChordDiagram) (f : ℕ → ℕ) {i t : ℕ}
    (hi : i < 2 * D.degree) (ht : t < 2 * D.degree) :
    ((List.range (2 * D.degree)).map f |>.eraseIdx i).insertIdx t (f i) =
      (List.range (2 * D.degree)).map (f ∘ moveFun t i) := by
  refine List.ext_getElem ?_ fun j h1 h2 => ?_
  · rw [List.length_insertIdx_of_le_length, List.length_eraseIdx_of_lt] <;>
      simp only [List.length_map, List.length_range, List.length_eraseIdx] <;>
      (try split_ifs) <;> omega
  · simp only [List.getElem_insertIdx, List.getElem_eraseIdx, List.getElem_map,
      List.getElem_range, Function.comp_apply, moveFun]
    split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- The class of a linear chord diagram with one foot moved. -/
theorem circleClass_moveFoot (D : LinearChordDiagram) {i t : ℕ} (hi : i < 2 * D.degree)
    (ht : t < 2 * D.degree) :
    (D.moveFoot i t).circleClass R = ChordDiagram.Space.ofWords R
      (ChordDiagram.insertAt
        (fun _ => ((List.range (2 * D.degree)).map fun j => min j (D.pair j)).eraseIdx i)
        (0 : Fin 1) t (min i (D.pair i))) := by
  have hn : (D.moveFoot i t).IsNaming ((fun j => min j (D.pair j)) ∘ moveFun t i) := by
    intro a ha b hb
    rw [degree_moveFoot] at ha hb
    have hlt : ∀ x, x < 2 * D.degree → moveFun t i x < 2 * D.degree := by
      intro x hx
      unfold moveFun
      split_ifs <;> omega
    simp only [Function.comp_apply]
    rw [D.isNaming_min _ (hlt a ha) _ (hlt b hb), pair_moveFoot D hi ht]
    constructor
    · rintro (h | h)
      · exact Or.inl (by rw [← moveFun_moveFun t i b, h, moveFun_moveFun])
      · exact Or.inr (by rw [← moveFun_moveFun t i b, h])
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, moveFun_moveFun])
  rw [circleClass_eq_ofWords hn]
  congr 1
  funext c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rw [ChordDiagram.insertAt, Function.update_self]
  exact (namedWord_moveFoot D (fun j => min j (D.pair j)) hi ht).symm

/-- The position that the foot `p` gets when the foot `i` is taken out. -/
def posWithout (i p : ℕ) : ℕ := if p < i then p else p - 1

/-- **The four-term relation for linearised diagrams.**  The foot `i` is moved, the chord of the
foot `p` stays: the diagrams with the moved foot just before and just after the two feet of that
chord have alternating sum zero. -/
theorem circleClass_fourTerm (D : LinearChordDiagram) {i p : ℕ} (hi : i < 2 * D.degree)
    (hp : p < 2 * D.degree) (h1 : p ≠ i) (h2 : D.pair p ≠ i) :
    (D.moveFoot i (posWithout i p)).circleClass R
      - (D.moveFoot i (posWithout i p + 1)).circleClass R
      + (D.moveFoot i (posWithout i (D.pair p))).circleClass R
      - (D.moveFoot i (posWithout i (D.pair p) + 1)).circleClass R = 0 := by
  have hq := D.pair_lt_numFeet hp
  have b1 : posWithout i p + 1 < 2 * D.degree ∧ posWithout i p < 2 * D.degree := by
    unfold posWithout
    split_ifs <;> omega
  have b2 : posWithout i (D.pair p) + 1 < 2 * D.degree ∧
      posWithout i (D.pair p) < 2 * D.degree := by
    unfold posWithout
    split_ifs <;> omega
  rw [circleClass_moveFoot D hi b1.2, circleClass_moveFoot D hi b1.1,
    circleClass_moveFoot D hi b2.2, circleClass_moveFoot D hi b2.1]
  set g : ℕ → ℕ := fun j => min j (D.pair j) with hg
  set w : Fin 1 → List ℕ := fun _ => ((List.range (2 * D.degree)).map g).eraseIdx i with hw
  have hget : ∀ x, x < 2 * D.degree → x ≠ i → (w 0)[posWithout i x]? = some (g x) := by
    intro x hx hxi
    rw [hw]
    simp only [posWithout]
    split_ifs with hlt
    · rw [List.getElem?_eraseIdx_of_lt hlt, List.getElem?_map, List.getElem?_range hx]
      rfl
    · rw [List.getElem?_eraseIdx_of_ge (by omega), List.getElem?_map,
        List.getElem?_range (by omega), Nat.sub_add_cancel (by omega)]
      rfl
  refine ChordDiagram.Space.fourTerm_relation R ?_ (a := g p) (hget p hp h1) ?_ ?_
  · refine ChordDiagram.IsCodeMissing.of_isCode_insertAt (c := (0 : Fin 1)) (p := i) ?_ ?_
    · rw [hw]
      simp [List.length_eraseIdx, hi]
      omega
    · have e : ChordDiagram.insertAt w (0 : Fin 1) i (min i (D.pair i)) = D.namedWord g := by
        funext c
        obtain rfl : c = 0 := Subsingleton.elim _ _
        rw [ChordDiagram.insertAt, Function.update_self, hw, namedWord,
          namedWord_moveFoot D g hi hi]
        refine List.map_congr_left fun j _ => ?_
        show g (moveFun i i j) = g j
        congr 1
        unfold moveFun
        split_ifs <;> omega
      rw [e]
      exact isCode_namedWord D.isNaming_min
  · rw [hget _ hq h2]
    congr 1
    show min (D.pair p) (D.pair (D.pair p)) = min p (D.pair p)
    rw [D.pair_pair, min_comm]
  · intro h
    have hne := D.pair_ne_of_lt hp
    have := (Prod.mk.injEq .. ▸ h : (0 : Fin 1) = 0 ∧ posWithout i p = posWithout i (D.pair p)).2
    unfold posWithout at this
    split_ifs at this <;> omega

/-- The class of a linear chord diagram has its number of chords as degree. -/
theorem circleClass_mem_degree (D : LinearChordDiagram) :
    D.circleClass R ∈ ChordDiagram.Space.degree R 1 D.degree := by
  have h := isCode_namedWord D.isNaming_min
  rw [circleClass, ChordDiagram.Space.ofWords_of_isCode R h]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  show (ChordDiagram.OnCircles.mk _ h).order = D.degree
  rw [ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one, namedWord, List.length_map,
    List.length_range]
  omega

/-- Every chord diagram on a circle is the closure of a linear chord diagram. -/
theorem exists_circleClass_eq (R : Type*) [CommRing R] (E : ChordDiagram.OnCircles 1) :
    ∃ D : LinearChordDiagram, D.degree = E.order ∧
      D.circleClass R = ChordDiagram.Space.of R E := by
  classical
  obtain ⟨w, hw, rfl⟩ := E.exists_mk
  set l := w 0 with hl
  have hwl : w = fun _ => l := funext fun c => by rw [hl, Subsingleton.elim c 0]
  have hcount : ∀ j < l.length, ((Finset.range l.length).filter fun x =>
      l[x]? = l[j]?).card = 2 := by
    intro j hj
    have h := hw 0 l[j] (List.getElem_mem hj)
    rw [Fin.sum_univ_one, ← ChordDiagram.card_filter_getElem_eq_count] at h
    refine Eq.trans ?_ h
    refine (Finset.card_bij (fun (x : Fin (w 0).length) _ => (x : ℕ)) ?_ ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨x.2, ?_⟩
      exact (List.getElem?_eq_getElem x.2).trans
        ((congrArg some (Finset.mem_filter.1 hx).2).trans (List.getElem?_eq_getElem hj).symm)
    · intro x _ y _ h
      exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Option.some.inj
        ((List.getElem?_eq_getElem hx.1).symm.trans (hx.2.trans (List.getElem?_eq_getElem hj)))
  have hother : ∀ j, ∃ q, (j < l.length → q < l.length ∧ q ≠ j ∧ l[q]? = l[j]?) ∧
      (l.length ≤ j → q = j) := by
    intro j
    by_cases hj : j < l.length
    · obtain ⟨q, hq⟩ := Finset.exists_mem_ne
        (s := (Finset.range l.length).filter fun x => l[x]? = l[j]?) (by rw [hcount j hj]; omega) j
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      exact ⟨q, fun _ => ⟨hq.1.1, hq.2, hq.1.2⟩, fun h => absurd hj (not_lt.2 h)⟩
    · exact ⟨j, fun h => absurd h hj, fun _ => rfl⟩
  choose pr hpr1 hpr2 using hother
  have huniq : ∀ j < l.length, ∀ x < l.length, x ≠ j → l[x]? = l[j]? → x = pr j := by
    intro j hj x hx hxj hxl
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := hpr1 j hj
    have hsub : ({j, x, pr j} : Finset ℕ) ⊆
        (Finset.range l.length).filter fun y => l[y]? = l[j]? := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases hy with rfl | rfl | rfl
      exacts [⟨hj, rfl⟩, ⟨hx, hxl⟩, ⟨h1, h3⟩]
    have hc := Finset.card_le_card hsub
    rw [hcount j hj, Finset.card_insert_of_notMem (by simp [Ne.symm hxj, Ne.symm h2]),
      Finset.card_pair hne] at hc
    omega
  have hord : (ChordDiagram.OnCircles.mk w hw).order = l.length / 2 := by
    rw [ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one]
  have heven : 2 * (l.length / 2) = l.length := by
    have h := ChordDiagram.IsCode.length_flat hw
    rw [ChordDiagram.flat_fin_one, ← hl] at h
    omega
  refine ⟨⟨l.length / 2, pr, fun j => ?_, fun j => ?_⟩, hord.symm, ?_⟩
  · by_cases hj : j < l.length
    · obtain ⟨h1, h2, h3⟩ := hpr1 j hj
      exact (huniq _ h1 j hj h2.symm h3.symm).symm
    · rw [hpr2 j (not_lt.1 hj), hpr2 j (not_lt.1 hj)]
  · rw [heven]
    refine ⟨fun h => ?_, hpr2 j⟩
    by_contra hc
    exact (hpr1 j (not_le.1 hc)).2.1 h
  · have hmap : l = (List.range l.length).map fun j => l.getD j 0 :=
      List.ext_getElem (by simp) fun j h1 h2 => by simp [List.getD_eq_getElem?_getD, h1]
    rw [circleClass_eq_ofWords (f := fun j => l.getD j 0), ← ChordDiagram.Space.ofWords_of_isCode
      R hw]
    · congr 1
      funext c
      rw [hwl]
      show (List.range (2 * (l.length / 2))).map (fun j => l.getD j 0) = l
      rw [heven, ← hmap]
    · intro a ha b hb
      simp only [heven] at ha hb
      show l.getD a 0 = l.getD b 0 ↔ b = a ∨ b = pr a
      have hiff : l.getD a 0 = l.getD b 0 ↔ l[a]? = l[b]? := by
        simp [List.getD_eq_getElem?_getD, ha, hb]
      rw [hiff]
      constructor
      · intro h
        by_cases hba : b = a
        · exact Or.inl hba
        · exact Or.inr (huniq a ha b hb hba h.symm)
      · rintro (rfl | rfl)
        exacts [rfl, (hpr1 a ha).2.2.symm]

end LinearChordDiagram

end
