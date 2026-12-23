/-
Points, and an interval with a point inside, as labelled complexes.
-/
import Canon.DefectTQFT.Bord.Complex

/-!
# Small complexes in dimension one

* `DefectTQFT.Witness.dots`: a finite set of labelled signed points.
* `DefectTQFT.Witness.wallLabel`: two phases and one point defect.
* `DefectTQFT.Witness.wallPair`, `DefectTQFT.Witness.wallAdjacency`: the pair of points around
  the defect, with the phase `false` first when it is positive, and the adjacency maps of it.
* `DefectTQFT.Witness.segment`, `DefectTQFT.Witness.crossing`: an interval subdivided at an inner
  point, and the interval on which one meets the defect there.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.Witness

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-! ### Complexes of points -/

/-- A complex whose shift exceeds the dimension has no simplices. -/
theorem eq_empty_of_lt (P : StratifiedComplex L c) (h : n < c) :
    P = StratifiedComplex.empty L c := by
  have key : ∀ u, P.label u = none := fun u => Option.eq_none_iff_forall_ne_some.2 fun x hx => by
    have := P.card_le hx
    have := card_pos.2 (nonempty_of_mem_faces (P := P) (s := u) (by rw [mem_faces, hx]; rfl))
    have := x.1.is_le
    omega
  refine StratifiedComplex.ext (funext key) (funext fun u => ?_)
  exact P.orient_eq_one u fun x hx => absurd hx (by rw [key u]; simp)

/-- In a complex of shift `n` the simplices are points. -/
theorem exists_eq_singleton {P : StratifiedComplex L n} {u : Finset ℕ} (hu : u ∈ P.faces) :
    ∃ v, u = {v} := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hu
  have := P.card_le hx
  have := x.1.is_le
  have := card_pos.2 (nonempty_of_mem_faces hu)
  exact card_eq_one.1 (by omega)

/-- In a complex of shift `n` every point is top and lies in a stratum of index `n`. -/
theorem index_eq_last {P : StratifiedComplex L n} {v : ℕ} {x : Σ i, L i}
    (hx : P.label {v} = some x) : x.1 = Fin.last n ∧ P.IsTop {v} := by
  have h := P.card_le hx
  have := x.1.is_le
  rw [card_singleton] at h
  exact ⟨Fin.ext (by rw [Fin.val_last]; omega), x, hx, by rw [card_singleton]; omega⟩

/-- Complexes of points with the same labels and signs at the points are equal. -/
theorem eq_of_points {P Q : StratifiedComplex L n} (hl : ∀ v, P.label {v} = Q.label {v})
    (ho : ∀ v, ({v} : Finset ℕ) ∈ P.faces → P.orient {v} = Q.orient {v}) : P = Q := by
  have hlab : ∀ u, P.label u = Q.label u := fun u => by
    by_cases hu : ∃ v, u = {v}
    · obtain ⟨v, rfl⟩ := hu
      exact hl v
    · have hP : P.label u = none :=
        Option.not_isSome_iff_eq_none.1 fun h => hu (exists_eq_singleton h)
      have hQ : Q.label u = none :=
        Option.not_isSome_iff_eq_none.1 fun h => hu (exists_eq_singleton h)
      rw [hP, hQ]
  refine StratifiedComplex.ext (funext hlab) (funext fun u => ?_)
  by_cases hu : u ∈ P.faces
  · obtain ⟨v, rfl⟩ := exists_eq_singleton hu
    exact ho v hu
  · rw [mem_faces, Option.not_isSome_iff_eq_none] at hu
    rw [P.orient_eq_one u fun x hx => absurd (hu.symm.trans hx) (by simp),
      Q.orient_eq_one u fun x hx => absurd ((hu.symm.trans (hlab u)).trans hx) (by simp)]

/-- The points of `s` with the labels `lab` and the signs `o`. -/
def dots (L : Fin (n + 1) → Type u) (s : Finset ℕ) (lab : ℕ → L (Fin.last n)) (o : ℕ → ℤˣ) :
    StratifiedComplex L n where
  label u := if u.card = 1 ∧ u ⊆ s then some ⟨Fin.last n, lab (u.sum id)⟩ else none
  label_empty := by simp
  finite_faces := by
    refine (s.powerset.finite_toSet).subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq] at hu
    split_ifs at hu with h
    · exact mem_powerset.2 h.2
    · simp at hu
  isSome_of_subset u t hu htu ht := by
    split_ifs at hu with h
    · rw [eq_of_subset_of_card_le htu (h.1.le.trans (card_pos.2 ht)), if_pos h]
      rfl
    · simp at hu
  card_le u x hx := by
    split_ifs at hx with h
    obtain rfl := Option.some_inj.1 hx
    simp only [Fin.val_last]
    omega
  orient := topOrient (fun u => if u.card = 1 ∧ u ⊆ s
    then some (⟨Fin.last n, lab (u.sum id)⟩ : Σ i, L i) else none) n fun u => o (u.sum id)
  orient_eq_one := topOrient_eq_one _ _ _

section

variable {s : Finset ℕ} {lab : ℕ → L (Fin.last n)} {o : ℕ → ℤˣ}

theorem label_dots {v : ℕ} (hv : v ∈ s) :
    (dots L s lab o).label {v} = some ⟨Fin.last n, lab v⟩ := by
  change (if _ then _ else _) = _
  rw [if_pos ⟨card_singleton v, singleton_subset_iff.2 hv⟩, sum_singleton]
  rfl

theorem mem_vertices_dots {v : ℕ} : v ∈ (dots L s lab o).vertices ↔ v ∈ s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change (if _ then _ else _ : Option (Σ i, L i)).isSome at h
    split_ifs at h with h'
    · exact singleton_subset_iff.1 h'.2
    · simp at h
  · change ((dots L s lab o).label {v}).isSome
    rw [label_dots h]
    rfl

theorem orient_dots {v : ℕ} (hv : v ∈ s) : (dots L s lab o).orient {v} = o v := by
  refine (if_pos (index_eq_last (label_dots (o := o) hv)).2).trans ?_
  rw [sum_singleton]; rfl

end

/-! ### One wall between two phases -/

/-- Two phases, `false` and `true`, and one point defect. -/
abbrev wallLabel : Fin 2 → Type := ![Unit, Bool]

/-- A phase as a label of top index. -/
def wallPhase (b : Bool) : wallLabel (Fin.last 1) := b

/-- The phase `b`. -/
abbrev phase (b : Bool) : Σ i, wallLabel i := ⟨Fin.last 1, wallPhase b⟩

/-- The label of the defect. -/
def wallPoint : wallLabel 0 := ()

/-- The point defect. -/
abbrev wall : Σ i, wallLabel i := ⟨0, wallPoint⟩

theorem phase_injective {b b' : Bool} (h : phase b = phase b') : b = b' :=
  eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- The transverse pair of points of the defect of sign `ε`, in the signs of a link: for a
positive defect the phase `false` comes first. -/
def wallPair (ε : ℤˣ) : StratifiedComplex wallLabel 1 :=
  dots (n := 1) wallLabel {0, 1} (fun v => wallPhase (v == 1)) fun v => if v = 1 then ε else -ε

theorem label_wallPair (ε : ℤˣ) :
    (wallPair ε).label {0} = some (phase false) ∧ (wallPair ε).label {1} = some (phase true) :=
  ⟨label_dots (by simp), label_dots (by simp)⟩

theorem orient_wallPair (ε : ℤˣ) :
    (wallPair ε).orient {0} = -ε ∧ (wallPair ε).orient {1} = ε :=
  ⟨(orient_dots (by simp)).trans (if_neg (by simp)), (orient_dots (by simp)).trans (if_pos rfl)⟩

theorem mem_vertices_wallPair {ε : ℤˣ} {v : ℕ} :
    v ∈ (wallPair ε).vertices ↔ v = 0 ∨ v = 1 := by
  rw [wallPair, mem_vertices_dots]
  simp

/-- In the pair the phase `true` has the sign of the defect and `false` the opposite one. -/
theorem orient_eq_of_label_wallPair {ε : ℤˣ} {v : ℕ} {b : Bool}
    (h : (wallPair ε).label {v} = some (phase b)) :
    (wallPair ε).orient {v} = if b then ε else -ε := by
  obtain rfl | rfl := mem_vertices_wallPair.1
    (show v ∈ (wallPair ε).vertices by
      change ((wallPair ε).label {v}).isSome
      rw [h]; rfl)
  · rw [(label_wallPair ε).1, Option.some_inj] at h
    simp [← phase_injective h, (orient_wallPair ε).1]
  · rw [(label_wallPair ε).2, Option.some_inj] at h
    simp [← phase_injective h, (orient_wallPair ε).2]

/-- The adjacency maps of the wall. -/
def wallAdjacency : ∀ i : Fin 1, wallLabel i.castSucc → ℤˣ → Class wallLabel (i + 1)
  | ⟨0, _⟩ => fun _ ε => Class.mk (wallPair ε)

/-- The five simplices of an interval subdivided at `2`. -/
def segmentFaces : Finset (Finset ℕ) := {{1}, {1, 2}, {3}, {2, 3}, {2}}

/-- The labels of a segment: the phase `p` below `2`, `q` above, and `m` at `2`. -/
def segmentLabel (p q : Bool) (m : Σ i, wallLabel i) (u : Finset ℕ) :
    Option (Σ i, wallLabel i) :=
  if u ∈ segmentFaces then
    some (if u = {2} then m else if u = {1} ∨ u = {1, 2} then phase p else phase q)
  else none

/-- The interval on the vertices `1, 2, 3`, running upwards, in the phase `p` below `2` and `q`
above, the inner point `2` having the label `m` and, if it is a point stratum, the sign `ε`. -/
def segment (p q : Bool) (m : Σ i, wallLabel i) (ε : ℤˣ) : StratifiedComplex wallLabel 0 where
  label := segmentLabel p q m
  label_empty := if_neg (by decide)
  finite_faces := by
    refine segmentFaces.finite_toSet.subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq, segmentLabel] at hu
    by_contra h
    rw [if_neg (mt mem_coe.2 h)] at hu
    simp at hu
  isSome_of_subset u t hu htu ht := by
    have key : ∀ u ∈ segmentFaces, ∀ t ∈ u.powerset, t.Nonempty → t ∈ segmentFaces := by decide
    simp only [segmentLabel] at hu ⊢
    have h : u ∈ segmentFaces := by
      by_contra h
      rw [if_neg h] at hu
      simp at hu
    rw [if_pos (key u h t (mem_powerset.2 htu) ht)]
    rfl
  card_le u x hx := by
    have key : ∀ u ∈ segmentFaces, u.card ≤ 2 ∧ (u = {2} → u.card ≤ 1) := by decide
    simp only [segmentLabel] at hx
    split_ifs at hx with h h1 h0 <;> obtain rfl := Option.some_inj.1 hx <;>
      obtain ⟨hle, hle'⟩ := key u h
    · have := hle' h1; omega
    all_goals simpa using hle
  orient := topOrient (segmentLabel p q m) 0 fun u => if u = {2} then ε else 1
  orient_eq_one := topOrient_eq_one _ _ _

theorem mem_vertices_segment {p q : Bool} {m : Σ i, wallLabel i} {ε : ℤˣ} {v : ℕ} :
    v ∈ (segment p q m ε).vertices ↔ v = 1 ∨ v = 2 ∨ v = 3 := by
  have hiff : (segmentLabel p q m {v}).isSome ↔ ({v} : Finset ℕ) ∈ segmentFaces := by
    by_cases h : ({v} : Finset ℕ) ∈ segmentFaces <;> simp [segmentLabel, h]
  refine hiff.trans ⟨fun h => ?_, ?_⟩
  · simp only [segmentFaces, mem_insert, mem_singleton, singleton_inj] at h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · simpa using congrArg card h
    · exact Or.inr (Or.inr h)
    · simpa using congrArg card h
    · exact Or.inr (Or.inl h)
  · rintro (rfl | rfl | rfl) <;> decide

theorem orient_segment {p q : Bool} {m : Σ i, wallLabel i} {ε : ℤˣ} {u : Finset ℕ}
    (h : (segment p q m ε).IsTop u) :
    (segment p q m ε).orient u = if u = {2} then ε else 1 :=
  if_pos h

/-- The link of the middle: the lower point has sign `+` and the upper one `-`. -/
theorem link_segment_middle (p q : Bool) (m : Σ i, wallLabel i) (ε : ℤˣ) :
    let K := (segment p q m ε).link 2
    K.label {1} = some (phase p) ∧ K.label {3} = some (phase q) ∧ K.orient {1} = 1 ∧
      K.orient {3} = -1 ∧ ∀ w ∈ K.vertices, w = 1 ∨ w = 3 := by
  intro K
  have h1 : K.label {1} = some (phase p) := rfl
  have h3 : K.label {3} = some (phase q) := rfl
  have hol : ∀ u, K.IsTop u →
      K.orient u = (segment p q m ε).orient (insert 2 u) * shuffleSign u {2} := fun _ h => if_pos h
  refine ⟨h1, h3, ?_, ?_, fun w hw => ?_⟩
  · refine (hol _ (index_eq_last h1).2).trans ?_
    rw [show shuffleSign ({1} : Finset ℕ) {2} = 1 by decide, mul_one,
      orient_segment ⟨phase p, rfl, rfl⟩,
      if_neg (show (insert 2 {1} : Finset ℕ) ≠ {2} by decide)]
  · refine (hol _ (index_eq_last h3).2).trans ?_
    rw [show shuffleSign ({3} : Finset ℕ) {2} = -1 by decide,
      orient_segment ⟨phase q, rfl, rfl⟩,
      if_neg (show (insert 2 {3} : Finset ℕ) ≠ {2} by decide), one_mul]
  · have h := hw
    change (if 2 ∈ ({w} : Finset ℕ) ∨ ({w} : Finset ℕ) = ∅ then none
      else (segment p q m ε).label (insert 2 {w})).isSome at h
    split_ifs at h with h'
    · simp at h
    have hw2 : w ≠ 2 := fun he => h' (Or.inl (by simp [he]))
    rcases mem_vertices_segment.1 (mem_vertices_of_mem (P := segment p q m ε) h
      (mem_insert_of_mem (mem_singleton_self w))) with h | h | h
    · exact Or.inl h
    · exact absurd h hw2
    · exact Or.inr h

/-- The wall of sign `ε` crossed from the phase `p` to the phase `q`. -/
def crossing (p q : Bool) (ε : ℤˣ) : StratifiedComplex wallLabel 0 := segment p q wall ε

/-- A point of the join over the wall is a point of the transverse sphere, with opposite sign. -/
theorem exists_of_label_joinSphere {S : StratifiedComplex wallLabel 1} {w : ℕ} {b : Bool}
    (h : (joinSphere 1 wall 1 S).label {w} = some (phase b)) :
    S.label {w / 2} = some (phase b) ∧
      (joinSphere 1 wall 1 S).orient {w} = -S.orient {w / 2} ∧ w % 2 = 1 := by
  have htop := (index_eq_last h).2
  have h' : joinLabel 1 wall S {w} = some (phase b) := h
  unfold joinLabel at h'
  split_ifs at h' with h1 h2
  · simp at h'
  have hw2 : w % 2 = 1 := by
    by_contra hne
    exact h2 (by simp [oddPart, filter_singleton, hne])
  have hor : oddPart ({w} : Finset ℕ) = {w / 2} := by simp [oddPart, filter_singleton, hw2]
  have hev : evenPart ({w} : Finset ℕ) = ∅ := by
    simp [evenPart, filter_singleton, show w % 2 ≠ 0 by omega]
  refine ⟨hor ▸ h', (if_pos htop).trans ?_, hw2⟩
  rw [hor, hev, if_neg (singleton_ne_empty _)]
  simp [shuffleSign]

/-- The plain sphere of dimension zero: two points of opposite signs. -/
theorem joinSphere_pair (y : L (Fin.last n)) (o : ℤˣ)
    (S : StratifiedComplex L ((Fin.last n : ℕ) + 1)) :
    (joinSphere n ⟨Fin.last n, y⟩ o S).label {0} = some ⟨Fin.last n, y⟩ ∧
      (joinSphere n ⟨Fin.last n, y⟩ o S).label {2} = some ⟨Fin.last n, y⟩ ∧
      (joinSphere n ⟨Fin.last n, y⟩ o S).orient {0} = -o ∧
      (joinSphere n ⟨Fin.last n, y⟩ o S).orient {2} = o := by
  have hr : (Fin.last n : ℕ) + 1 - n + 1 = 2 := by rw [Fin.val_last]; omega
  have hn : ¬ (Fin.last n : ℕ) + 1 < n := by rw [Fin.val_last]; omega
  have hlab : ∀ v ∈ ({0, 2} : Finset ℕ),
      (joinSphere n ⟨Fin.last n, y⟩ o S).label {v} = some ⟨Fin.last n, y⟩ := by
    intro v hv
    change joinLabel (n := n) (L := L) n ⟨Fin.last n, y⟩ S {v} = _
    dsimp only [joinLabel]
    rw [hr]
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;>
      rw [if_neg (not_or.2 ⟨by decide, not_or.2 ⟨by decide, hn⟩⟩), if_pos (by decide)]
  have h0 := hlab 0 (by decide)
  have h2 := hlab 2 (by decide)
  refine ⟨h0, h2, ?_, ?_⟩
  · refine (if_pos (index_eq_last h0).2).trans ?_
    rw [hr, show (range 2 \ evenPart {0}).sum id = 1 by decide,
      if_pos (by decide), show shuffleSign ((oddPart ({0} : Finset ℕ)).image (2 * · + 1))
        ((evenPart {0}).image (2 * ·)) = 1 by decide]
    simp
  · refine (if_pos (index_eq_last h2).2).trans ?_
    rw [hr, show (range 2 \ evenPart {2}).sum id = 0 by decide,
      if_pos (by decide), show shuffleSign ((oddPart ({2} : Finset ℕ)).image (2 * · + 1))
        ((evenPart {2}).image (2 * ·)) = 1 by decide]
    simp

/-- The plain sphere of dimension zero has two points. -/
theorem eq_zero_or_two_of_label_joinSphere {y : L (Fin.last n)} {o : ℤˣ} {w : ℕ}
    {z : Σ i, L i}
    (h : (joinSphere n ⟨Fin.last n, y⟩ o (StratifiedComplex.empty L _)).label {w} = some z) :
    w = 0 ∨ w = 2 := by
  change joinLabel (n := n) (L := L) n ⟨Fin.last n, y⟩ (StratifiedComplex.empty L _) {w} = some z
    at h
  unfold joinLabel at h
  split_ifs at h with h1 h2
  · simp only [not_or, not_not] at h1
    have hw2 : w % 2 = 0 := by
      by_contra hne
      simp [oddPart, filter_singleton, show w % 2 = 1 by omega] at h2
    have hlt := h1.2.1.subset (show w / 2 ∈ evenPart {w} by simp [evenPart, filter_singleton, hw2])
    simp only [Fin.val_last, mem_range] at hlt
    omega
  · simp [StratifiedComplex.empty] at h

/-- The links of the two ends of a crossing: the middle, with the sign of the incoming and of
the outgoing end. -/
theorem link_crossing_end (p q : Bool) (ε : ℤˣ) :
    (((crossing p q ε).link 1).label {2} = some (phase p) ∧
      ((crossing p q ε).link 1).orient {2} = -1 ∧
      ∀ w ∈ ((crossing p q ε).link 1).vertices, w = 2) ∧
    (((crossing p q ε).link 3).label {2} = some (phase q) ∧
      ((crossing p q ε).link 3).orient {2} = 1 ∧
      ∀ w ∈ ((crossing p q ε).link 3).vertices, w = 2) := by
  have hK : ∀ a w : ℕ, w ∈ ((crossing p q ε).link a).vertices →
      w ≠ a ∧ insert a ({w} : Finset ℕ) ∈ segmentFaces := fun a w hw => by
    change (if a ∈ ({w} : Finset ℕ) ∨ ({w} : Finset ℕ) = ∅ then none
      else segmentLabel p q wall (insert a {w})).isSome at hw
    split_ifs at hw with h
    · simp at hw
    refine ⟨fun e => h (Or.inl (by simp [e])), ?_⟩
    by_contra hm
    rw [segmentLabel, if_neg hm] at hw
    simp at hw
  have ho : ∀ a u, ((crossing p q ε).link a).IsTop u →
      ((crossing p q ε).link a).orient u =
        (crossing p q ε).orient (insert a u) * shuffleSign u {a} :=
    fun _ _ h => if_pos h
  have l1 : ((crossing p q ε).link 1).label {2} = some (phase p) := rfl
  have l3 : ((crossing p q ε).link 3).label {2} = some (phase q) := rfl
  have hkey : ∀ a, a = 1 ∨ a = 3 → ∀ w ∈ ((crossing p q ε).link a).vertices, w = 2 := by
    intro a ha w hw
    obtain ⟨hwa, hm⟩ := hK a w hw
    simp only [segmentFaces, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm | hm | hm <;>
      have h1 := (Finset.ext_iff.1 hm w).1 (by simp) <;>
      have h2 := (Finset.ext_iff.1 hm a).1 (by simp) <;>
      simp at h1 h2 <;> omega
  refine ⟨⟨l1, ?_, hkey 1 (Or.inl rfl)⟩, ⟨l3, ?_, hkey 3 (Or.inr rfl)⟩⟩
  · rw [ho _ _ (index_eq_last l1).2, crossing, orient_segment ⟨phase p, rfl, rfl⟩,
      if_neg (by decide), show shuffleSign ({2} : Finset ℕ) {1} = -1 by decide, one_mul]
  · rw [ho _ _ (index_eq_last l3).2, crossing, orient_segment ⟨phase q, rfl, rfl⟩,
      if_neg (by decide), show shuffleSign ({2} : Finset ℕ) {3} = 1 by decide, one_mul]

/-- The end cone of a single point: the apex, with the sign of the point times that of the end. -/
theorem endCone_point (b : Bool) (o κ : ℤˣ) :
    let K := (dots (n := 1) wallLabel {0} (fun _ => wallPhase b) fun _ => o).endCone 0 κ
    K.label {0} = some (phase b) ∧ K.orient {0} = κ * o ∧ ∀ w ∈ K.vertices, w = 0 := by
  intro K
  have hM : (dots (n := 1) wallLabel {0} (fun _ => wallPhase b) fun _ => o).label {0} =
      some (phase b) := label_dots (L := wallLabel) (mem_singleton_self 0)
  have hl : K.label {0} = some (phase b) := hM
  refine ⟨hl, ?_, fun w hw => ?_⟩
  · have hol : ∀ u, K.IsTop u → K.orient u = κ *
        (dots (n := 1) wallLabel {0} (fun _ => wallPhase b) fun _ => o).orient
          (insert 0 ((u.erase 0).image (· - 1))) *
        shuffleSign ((u.erase 0).image (· - 1)) {0} * (-1) ^ (u.erase 0).card := fun _ h => if_pos h
    rw [hol _ (index_eq_last hl).2]
    rw [show (({0} : Finset ℕ).erase 0).image (· - 1) = ∅ by decide,
      show (({0} : Finset ℕ).erase 0).card = 0 by decide,
      show (insert 0 ∅ : Finset ℕ) = {0} by decide,
      orient_dots (L := wallLabel) (mem_singleton_self 0),
      show shuffleSign ∅ ({0} : Finset ℕ) = 1 by decide]
    simp
  · have h := hw
    change (if ({w} : Finset ℕ) = ∅ ∨ 0 ∈ (({w} : Finset ℕ).erase 0).image (· - 1) then none
      else (dots (n := 1) wallLabel {0} (fun _ => wallPhase b) fun _ => o).label
        (insert 0 ((({w} : Finset ℕ).erase 0).image (· - 1)))).isSome at h
    split_ifs at h with h'
    · simp at h
    by_contra hw0
    rw [show ({w} : Finset ℕ).erase 0 = {w} from erase_eq_of_notMem (by simpa using Ne.symm hw0),
      image_singleton] at h h'
    obtain ⟨v, hv⟩ := exists_eq_singleton (n := 1) (L := wallLabel) h
    have h1 := (Finset.ext_iff.1 hv 0).1 (by simp)
    have h2 := (Finset.ext_iff.1 hv (w - 1)).1 (by simp)
    simp at h1 h2
    exact h' (Or.inr (by rw [mem_singleton]; omega))

end DefectTQFT.Witness

end
