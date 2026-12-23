import Canon.DefectTQFT.Bord.Bordism
import Canon.DefectTQFT.Orbifold.Decoration
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Examples.PointData

/-!
# Decorated duals of the boundary of the triangle and its parts

The decorated duals of the boundary of the triangle and of its parts, for the data of points on
lines, are computed simplex by simplex.

## Main definitions

* `DefectTQFT.PointModel.dualValue`, `DefectTQFT.PointModel.dualSign`: labels and signs of a
  decorated dual, computably.
* `DefectTQFT.PointModel.lineTuple b q`: the labels with `b` on lines, the first label on positive
  points and `q`, by default the second, on negative ones.
-/

noncomputable section

namespace DefectTQFT.PointModel

open StratifiedComplex Finset

/-- The labels with the label `b` on lines, the first label on positive points and `q`, by default
the second, on negative ones. -/
def lineTuple (b : Bool) (q : Bool := false) : OrbifoldLabels pointData :=
  OrbifoldLabels.mk (fun _ => b) true q

/-- The change of labels that puts `q` for the second label of points. -/
def secondAs (q : Bool) : (Σ i, pointLabels i) → Σ i, pointLabels i
  | ⟨0, false⟩ => ⟨0, q⟩
  | x => x

/-- The label of a set of numbers in the decorated dual of the complex with the faces `F`. -/
def dualValue (b : Bool) (c : ℕ) (F : Finset (Fin 3) → Prop) [DecidablePred F]
    (σ : Finset (Fin 3) → ℤˣ) (u : Finset ℕ) : Option (Σ i, pointLabels i) :=
  if ((∀ m ∈ u, barycentreNumber (vertexSetOf 3 m) = m) ∧ (chainOf 3 u).Nonempty ∧
      (∀ s ∈ chainOf 3 u, F s) ∧ ∀ p ∈ chainOf 3 u, ∀ q ∈ chainOf 3 u, p ⊆ q ∨ q ⊆ p) ∧
      ∀ s ∈ chainOf 3 u, s.card + c ≤ 2 then
    some (if (dualCell (chainOf 3 u)).card ≤ 1 then
        if 0 < (dualCell (chainOf 3 u)).card then ⟨1, b⟩ else ⟨0, true⟩
      else ⟨0, if σ (dualCell (chainOf 3 u)) = 1 then true else false⟩)
  else none

/-- The increasing listing of a set of three vertices, for computation. -/
def listing (s : Finset (Fin 3)) : List (Fin 3) := (List.finRange 3).filter (· ∈ s)

theorem sort_eq_listing (s : Finset (Fin 3)) : s.sort (· ≤ ·) = listing s := by
  refine List.Perm.eq_of_pairwise' (pairwise_sort s _)
    ((List.pairwise_le_finRange 3).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (sort_nodup s _) ((List.nodup_finRange 3).filter _)).2 ?_
  intro a
  simp

/-- The listing of a set of numbers below eight, for computation. -/
def numbers (u : Finset ℕ) : List ℕ := (List.range 8).filter (· ∈ u)

theorem sort_eq_numbers {u : Finset ℕ} (hu : ∀ w ∈ u, w < 8) :
    u.sort (· ≤ ·) = numbers u := by
  refine List.Perm.eq_of_pairwise' (pairwise_sort u _)
    ((List.pairwise_le_range (n := 8)).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (sort_nodup u _) ((List.nodup_range).filter _)).2 ?_
  intro a
  simp only [mem_sort, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => ⟨hu a h, h⟩, fun h => h.2⟩

/-- The vertices of a chain in their order of appearance, for computation. -/
def flag (t : Finset (Fin 3)) : List (Finset (Fin 3)) → List (Fin 3)
  | [] => []
  | s :: l => listing (s \ t) ++ flag s l

theorem flagList_eq_flag (t : Finset (Fin 3)) : ∀ l, flagList t l = flag t l
  | [] => rfl
  | s :: l => by rw [flagList, flag, sort_eq_listing, flagList_eq_flag s l]

/-- The sign of a dual cell, for computation. -/
def cellSign (o : List (Fin 3) → ℤˣ) : List (Finset (Fin 3)) → ℤˣ
  | [] => 1
  | s :: l => (-1) ^ ((s.card - 1) * l.length) * o (flag ∅ (s :: l))

/-- The sign of a set of numbers top in its stratum. -/
def dualSign (c : ℕ) (σ : Finset (Fin 3) → ℤˣ) (u : Finset ℕ) : ℤˣ :=
  (-1) ^ (c * (1 + 1 - (dualCell (chainOf 3 u)).card + 1)) *
    cellSign (listingSign σ) ((numbers u).map (vertexSetOf 3))

variable {b q : Bool} {c : ℕ} {K : PreAbstractSimplicialComplex (Fin 3)}
  {F : Finset (Fin 3) → Prop} [DecidablePred F] {σ : Finset (Fin 3) → ℤˣ}

theorem label_dualComplex (hF : ∀ s, s ∈ K.faces ↔ F s) (u : Finset ℕ) :
    ((lineTuple b).dualComplex c K σ).label u = dualValue b c F σ u := by
  change OrbifoldLabels.dualLabel (lineTuple b) c K σ u = _
  have hchain : ∀ C : Finset (Finset (Fin 3)), IsChain (· ⊆ ·) (C : Set (Finset (Fin 3))) ↔
      ∀ p ∈ C, ∀ q ∈ C, p ⊆ q ∨ q ⊆ p := fun C => by
    refine ⟨fun h p hp q hq => h.total hp hq, fun h p hp q hq _ => h p hp q hq⟩
  have hiff : IsNumberedChain K u ↔ (∀ m ∈ u, barycentreNumber (vertexSetOf 3 m) = m) ∧
      (chainOf 3 u).Nonempty ∧ (∀ s ∈ chainOf 3 u, F s) ∧
        ∀ p ∈ chainOf 3 u, ∀ q ∈ chainOf 3 u, p ⊆ q ∨ q ⊆ p := by
    simp only [IsNumberedChain, barycentricSubdivision, Set.mem_ofPred_eq, hF, hchain]
  by_cases h : IsNumberedChain K u ∧ ∀ s ∈ chainOf 3 u, s.card + c ≤ 1 + 1
  · rw [OrbifoldLabels.dualLabel, if_pos h, dualValue, if_pos ⟨hiff.1 h.1, h.2⟩]
    simp only [OrbifoldLabels.stratum]
    generalize (dualCell (chainOf 3 u)).card = p
    congr 1
    split_ifs with h1 h2
    · have : p = 1 := by omega
      subst this
      rfl
    all_goals rfl
  · rw [OrbifoldLabels.dualLabel, if_neg h, dualValue, if_neg fun h' => h ⟨hiff.2 h'.1, h'.2⟩]
    rfl

/-- Another label on negative points changes only their labels. -/
theorem label_dualComplex_secondAs (hF : ∀ s, s ∈ K.faces ↔ F s) (u : Finset ℕ) :
    ((lineTuple b q).dualComplex c K σ).label u = (dualValue b c F σ u).map (secondAs q) := by
  rw [← label_dualComplex hF]
  change OrbifoldLabels.dualLabel (lineTuple b q) c K σ u =
    (OrbifoldLabels.dualLabel (lineTuple b) c K σ u).map _
  unfold OrbifoldLabels.dualLabel
  split_ifs
  · simp only [OrbifoldLabels.stratum]
    generalize (dualCell (chainOf 3 u)).card = p
    congr 1
    split_ifs with h1
    · obtain rfl : p = 1 := by omega
      rfl
    all_goals rfl
  · rfl

theorem label_eq_lineLabel (hF : ∀ s, s ∈ K.faces ↔ F s) {u : Finset ℕ}
    (h : dualValue b c F σ u = some lineLabel) :
    ((lineTuple b q).dualComplex c K σ).label u = some lineLabel := by
  rw [label_dualComplex_secondAs hF, h]
  rfl

theorem isSome_dualValue (hF : ∀ s, s ∈ K.faces ↔ F s) {u : Finset ℕ}
    (h : (((lineTuple b q).dualComplex c K σ).label u).isSome) :
    (dualValue b c F σ u).isSome := by
  rw [label_dualComplex_secondAs hF] at h
  cases hd : dualValue b c F σ u with
  | none => rw [hd] at h; exact h
  | some y => rfl

/-- The numbers of sets of three vertices are below eight. -/
theorem lt_of_mem_vertices {v : ℕ} (hv : v ∈ ((lineTuple b q).dualComplex c K σ).vertices) :
    v < 8 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
  change OrbifoldLabels.dualLabel (lineTuple b q) c K σ {v} = some x at hx
  unfold OrbifoldLabels.dualLabel at hx
  split_ifs at hx with h
  rw [← h.1.1 v (mem_singleton_self v)]
  have : ∀ s : Finset (Fin 3), barycentreNumber s < 8 := by decide
  exact this _

theorem orient_dualComplex {u : Finset ℕ} (h : ((lineTuple b q).dualComplex c K σ).IsTop u) :
    ((lineTuple b q).dualComplex c K σ).orient u = dualSign c σ u := by
  have hu : ∀ w ∈ u, w < 8 := fun w hw => lt_of_mem_vertices
    (mem_vertices_of_mem (mem_faces.2 (by obtain ⟨y, hy, -⟩ := h; rw [hy]; rfl)) hw)
  refine (if_pos h).trans ?_
  rw [dualSign, sort_eq_numbers hu]
  cases (numbers u).map (vertexSetOf 3) with
  | nil => rfl
  | cons r l => rw [dualOrientation, flagSign, cellSign, flagList_eq_flag]

/-- A vertex with two neighbours in the stratum of lines, of opposite signs, is modelled on the
data. -/
theorem isModelledAt_pair (P : StratifiedComplex pointLabels 0) {v a a' : ℕ}
    {x : Σ i, pointLabels i} (hx : P.label {v} = some x) (ha : a ≠ v) (ha' : a' ≠ v)
    (hne : a ≠ a') (hline : x.1 ≠ 0 → x = lineLabel)
    (hnb : ∀ w, w ≠ v → ((P.label {v, w}).isSome ↔ w = a ∨ w = a'))
    (hla : P.label {v, a} = some lineLabel) (hla' : P.label {v, a'} = some lineLabel)
    (ho : P.orient {v, a'} * shuffleSign {a'} {v} = -(P.orient {v, a} * shuffleSign {a} {v})) :
    StratifiedComplex.IsModelledAt pointData.adjacency P v := by
  have hl : ∀ w, w ≠ v → (P.link v).label {w} = P.label {v, w} := fun w hw => by
    refine (if_neg ?_).trans rfl
    simp [Ne.symm hw]
  have hvert : (P.link v).vertices = {a, a'} := by
    ext w
    change ((P.link v).label {w}).isSome = true ↔ _
    by_cases hw : w = v
    · subst hw
      rw [show (P.link w).label {w} = none from if_pos (Or.inl (mem_singleton_self w))]
      simp [Ne.symm ha, Ne.symm ha']
    · rw [hl w hw, hnb w hw]
      simp
  have hor : ∀ w, w ≠ v → P.label {v, w} = some lineLabel →
      (P.link v).orient {w} = P.orient {v, w} * shuffleSign {w} {v} := fun w hw h =>
    if_pos ⟨lineLabel, (hl w hw).trans h, rfl⟩
  have hpair : ∀ (y : Σ i, pointLabels i) (o : ℤˣ) (S : StratifiedComplex pointLabels (y.1 + 1))
      (r r' : ℕ), r ≠ r' → (joinSphere 1 y o S).vertices = {r, r'} →
      (joinSphere 1 y o S).label {r} = some lineLabel →
      (joinSphere 1 y o S).label {r'} = some lineLabel →
      (joinSphere 1 y o S).orient {r'} = -(joinSphere 1 y o S).orient {r} →
      Equivalent (P.link v) (joinSphere 1 y o S) := fun y o S r r' hrr hS h h' h'' => by
    refine equivalent_pair (isDiscrete_of_le _ le_rfl) (isDiscrete_of_le _ le_rfl) hvert hS hne
      hrr ((hl a ha).trans hla) ((hl a' ha').trans hla') h h' ?_ h''
    rw [hor a ha hla, hor a' ha' hla', ho]
  obtain ⟨i, y⟩ := x
  fin_cases i
  · refine ⟨_, 1, hx, Nat.zero_le _, Or.inr ⟨0, y, P.orient {v}, twoPoints (P.orient {v}), rfl,
      rfl, fun _ => one_mul _, fun h => absurd h (lt_irrefl 0), fun _ => rfl, ?_⟩⟩
    have hl' : ∀ w, (joinSphere 1 (⟨0, y⟩ : Σ i, pointLabels i) 1
        (twoPoints (P.orient {v}))).label {w} = if w = 1 ∨ w = 3 then some lineLabel else none := by
      intro w
      refine (label_joinSphere_singleton _ 1 _ w).trans ?_
      simp only [twoPoints, singleton_inj, Fin.val_zero]
      split_ifs <;> first | rfl | omega
    refine hpair ⟨0, y⟩ 1 (twoPoints (P.orient {v})) 1 3 (by decide) ?_ (hl' 1) (hl' 3) ?_
    · ext w
      change ((joinSphere 1 (⟨0, y⟩ : Σ i, pointLabels i) 1
        (twoPoints (P.orient {v}))).label {w}).isSome = true ↔ _
      rw [hl']
      split_ifs with h <;> simp [h]
    · rw [orient_joinSphere_singleton _ 1 _ 1 ⟨lineLabel, hl' 1, rfl⟩,
        orient_joinSphere_singleton _ 1 _ 3 ⟨lineLabel, hl' 3, rfl⟩]
      simp [(orient_twoPoints _).1, (orient_twoPoints _).2]
  · obtain rfl : y = true := eq_of_heq (Sigma.mk.inj (hline (fun h => absurd h (by simp)))).2
    refine ⟨_, 1, hx, Nat.zero_le _, Or.inl ⟨rfl, fun h => absurd h (by decide), ?_⟩⟩
    have hl' : ∀ w, (joinSphere 1 lineLabel 1 (empty pointLabels 2)).label {w} =
        if w = 0 ∨ w = 2 then some lineLabel else none := by
      intro w
      refine (label_joinSphere_singleton lineLabel 1 _ w).trans ?_
      simp only [StratifiedComplex.empty, Fin.val_one]
      split_ifs <;> first | rfl | omega
    refine hpair lineLabel 1 (empty pointLabels 2) 0 2 (by decide) ?_ (hl' 0) (hl' 2) ?_
    · ext w
      change ((joinSphere 1 lineLabel 1 (empty pointLabels 2)).label {w}).isSome = true ↔ _
      rw [hl']
      split_ifs with h <;> simp [h]
    · rw [orient_joinSphere_singleton lineLabel 1 _ 0 ⟨lineLabel, hl' 0, rfl⟩,
        orient_joinSphere_singleton lineLabel 1 _ 2 ⟨lineLabel, hl' 2, rfl⟩]
      decide

local instance decEqPointLabels : ∀ i, DecidableEq (pointLabels i) := fun _ => instDecidableEqBool

local instance fintypePointLabels : ∀ i, Fintype (pointLabels i) := fun _ => Bool.fintype

/-- Both neighbours of a point in a decorated dual carry lines and have opposite signs. -/
abbrev PairAt (b : Bool) (F : Finset (Fin 3) → Prop) [DecidablePred F]
    (σ : Finset (Fin 3) → ℤˣ) (v : ℕ) : Prop :=
  (∀ y : Bool, dualValue b 0 F σ {v} = some (⟨1, y⟩ : Σ i, pointLabels i) → y = true) ∧
    ∃ a < 8, ∃ a' < 8, a ≠ v ∧ a' ≠ v ∧ a ≠ a' ∧
      dualValue b 0 F σ {v, a} = some lineLabel ∧ dualValue b 0 F σ {v, a'} = some lineLabel ∧
      (∀ w < 8, w ≠ v → (dualValue b 0 F σ {v, w}).isSome → w = a ∨ w = a') ∧
      dualSign 0 σ {v, a'} * shuffleSign {a'} {v} = -(dualSign 0 σ {v, a} * shuffleSign {a} {v})

theorem isModelledAt_of_pairAt (hF : ∀ s, s ∈ K.faces ↔ F s) {v : ℕ}
    (hv : v ∈ ((lineTuple b q).dualComplex 0 K σ).vertices) (h : PairAt b F σ v) :
    StratifiedComplex.IsModelledAt pointData.adjacency ((lineTuple b q).dualComplex 0 K σ) v := by
  obtain ⟨hline, a, -, a', -, ha, ha', hne, hla, hla', hnb, ho⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
  have hla1 := label_eq_lineLabel (q := q) hF hla
  have hla2 := label_eq_lineLabel (q := q) hF hla'
  refine isModelledAt_pair _ hx ha ha' hne (fun h1 => ?_) (fun w hw => ⟨fun hw' => ?_, ?_⟩)
    hla1 hla2 ?_
  · obtain ⟨i, y⟩ := x
    obtain rfl : i = 1 := (Fin.exists_fin_two.1 ⟨i, rfl⟩ : i = 0 ∨ i = 1).resolve_left h1
    obtain ⟨⟨j, z⟩, hz, hzx⟩ :=
      Option.map_eq_some_iff.1 ((label_dualComplex_secondAs hF _).symm.trans hx)
    fin_cases j
    · cases z <;> exact absurd (congrArg Fin.val (Sigma.mk.inj hzx).1) Nat.zero_ne_one
    · obtain rfl := eq_of_heq (Sigma.mk.inj hzx).2
      rw [hline z hz]
      rfl
  · exact hnb w (lt_of_mem_vertices (mem_vertices_of_mem (s := {v, w}) hw' (by simp))) hw
      (isSome_dualValue hF hw')
  · rintro (rfl | rfl)
    · rw [hla1]; rfl
    · rw [hla2]; rfl
  · rw [orient_dualComplex ⟨lineLabel, hla1, by rw [card_pair ha.symm]; rfl⟩,
      orient_dualComplex ⟨lineLabel, hla2, by rw [card_pair ha'.symm]; rfl⟩]
    exact ho

/-- The signs of the increasingly listed facets of the boundary of the triangle. -/
def boundarySign (ε : ℤˣ) (s : Finset (Fin 3)) : ℤˣ :=
  simplexBoundaryOrientation 1 ε (listing s)

/-- The simplices of a side of a move. -/
abbrev SideFace (S s : Finset (Fin 3)) : Prop := s.Nonempty ∧ ∃ i ∈ S, i ∉ s

set_option synthInstance.maxSize 512 in
/-- Around the whole boundary every point has two neighbours. -/
theorem pairAt_sphere : ∀ ε : ℤˣ, ∀ v < 8,
    (dualValue true 0 (SideFace univ) (boundarySign ε) {v}).isSome →
      PairAt true (SideFace univ) (boundarySign ε) v := by
  decide +kernel

/-- The dual of the boundary of the triangle is modelled on the data. -/
theorem isModelledAt_boundary (ε : ℤˣ) {v : ℕ}
    (hv : v ∈ ((lineTuple true q).dualComplex 0 (simplexBoundaryBall 1 univ)
      (boundarySign ε)).vertices) :
    StratifiedComplex.IsModelledAt pointData.adjacency
      ((lineTuple true q).dualComplex 0 (simplexBoundaryBall 1 univ) (boundarySign ε)) v :=
  isModelledAt_of_pairAt (F := SideFace univ) (fun _ => Iff.rfl) hv
    (pairAt_sphere ε v (lt_of_mem_vertices hv)
      (isSome_dualValue (F := SideFace univ) (fun _ => Iff.rfl) hv))

/-- A complex of lines and points as a decorated manifold of dimension zero. -/
def objOf (P : StratifiedComplex pointLabels 1) : DefectObj pointData where
  complex := P
  isModelled v hv := by
    obtain ⟨⟨i, y⟩, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hv)
    have := P.card_le hx
    rw [card_singleton] at this
    obtain rfl : i = 1 := Fin.ext (le_antisymm i.is_le (Nat.le_of_succ_le_succ this))
    exact ⟨_, P.orient {v}, hx, le_rfl, Or.inl ⟨rfl, fun _ => rfl,
      equivalent_of_vertices_eq_empty (vertices_eq_empty_of_lt _ (by simp))
        (vertices_eq_empty_of_lt _ (by simp))⟩⟩

/-- The simplices of the common boundary of two sides. -/
abbrev SeamFace (S s : Finset (Fin 3)) : Prop := SideFace S s ∧ SideFace Sᶜ s

/-- The signs of the common boundary, for computation. -/
def endSign (S : Finset (Fin 3)) (ε : ℤˣ) (f : Finset (Fin 3)) : ℤˣ :=
  simplexBoundaryOrientation 1 ε (listing (Sᶜ \ f) ++ listing f)

/-- The side `S₁` has the boundary of `S` with the sign `ε`: a point of it has one neighbour, on a
line, with its sign, and every other point has two. -/
abbrev EndsAt (S : Finset (Fin 3)) (ε : ℤˣ) (S₁ : Finset (Fin 3)) (ε₁ : ℤˣ) : Prop :=
  ∀ v < 8,
    ((dualValue true 1 (SeamFace S) (endSign S ε) {v}).isSome →
      dualValue true 1 (SeamFace S) (endSign S ε) {v} = some lineLabel ∧
      dualValue true 0 (SideFace S₁) (boundarySign ε₁) {v} = some lineLabel ∧
      ∃ a < 8, a ≠ v ∧
        dualValue true 0 (SideFace S₁) (boundarySign ε₁) {v, a} = some lineLabel ∧
        (∀ w < 8, w ≠ v → (dualValue true 0 (SideFace S₁) (boundarySign ε₁) {v, w}).isSome →
          w = a) ∧
        dualSign 0 (boundarySign ε₁) {v, a} * shuffleSign {a} {v} = dualSign 1 (endSign S ε) {v}) ∧
    ((dualValue true 0 (SideFace S₁) (boundarySign ε₁) {v}).isSome →
      dualValue true 1 (SeamFace S) (endSign S ε) {v} = none →
      PairAt true (SideFace S₁) (boundarySign ε₁) v)

set_option synthInstance.maxSize 1024 in
/-- Both sides of every move end on the common boundary with its signs. -/
theorem endsAt_moves : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ univ → ∀ ε : ℤˣ,
    EndsAt S ε S ε ∧ EndsAt S ε Sᶜ (-ε) := by
  decide +kernel

/-- A vertex with one neighbour, on a line, is at the end of a collar on a point of a line, when
the signs agree with that of the end. -/
theorem equivalentRel_link_endCone (E : StratifiedComplex pointLabels 1)
    (P : StratifiedComplex pointLabels 0) {v v' a : ℕ} {κ : ℤˣ} (f : ℕ → ℕ)
    (h1 : E.label {v} = some lineLabel) (ha : a ≠ v') (hla' : P.label {v', a} = some lineLabel)
    (hnb : ∀ w, w ≠ v' → (P.label {v', w}).isSome → w = a)
    (ho : P.orient {v', a} * shuffleSign {a} {v'} = κ * E.orient {v}) :
    EquivalentRel (E.link v).faces (P.link v', f) (E.endCone v κ, (· + 1)) := by
  have hfaces : (E.link v).faces = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
    obtain ⟨w, hw⟩ := nonempty_of_mem_faces hs
    have := mem_vertices_of_mem hs hw
    simp [vertices_eq_empty_of_lt (E.link v) (show 1 < 1 + 1 by simp)] at this
  have hl : (P.link v').label {a} = some lineLabel :=
    (if_neg (by simp [ha.symm])).trans hla'
  have hlink : (P.link v').vertices = {a} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun w hw => ?_⟩
    · show ((P.link v').label {a}).isSome = true
      rw [hl]; rfl
    · change ((P.link v').label {w}).isSome = true at hw
      by_cases hwv : w = v'
      · subst hwv
        rw [show (P.link w).label {w} = none from if_pos (Or.inl (mem_singleton_self w))] at hw
        simp at hw
      · rw [show (P.link v').label {w} = P.label {v', w} from if_neg (by simp [Ne.symm hwv])] at hw
        exact hnb w hwv hw
  have hcone : ∀ w, (E.endCone v κ).label {w} = if w = 0 then some lineLabel else none := by
    intro w
    by_cases hw : w = 0
    · subst hw
      rw [if_pos rfl, ← h1]
      show (if ({0} : Finset ℕ) = ∅ ∨ v ∈ (({0} : Finset ℕ).erase 0).image (· - 1) then none
        else E.label (insert v ((({0} : Finset ℕ).erase 0).image (· - 1)))) = _
      simp
    · rw [if_neg hw]
      refine Option.not_isSome_iff_eq_none.1 fun hs => ?_
      change (if ({w} : Finset ℕ) = ∅ ∨ v ∈ (({w} : Finset ℕ).erase 0).image (· - 1) then none
        else E.label (insert v ((({w} : Finset ℕ).erase 0).image (· - 1)))).isSome = true at hs
      split_ifs at hs with hc
      · simp at hs
      · have h2 := isDiscrete_of_le E le_rfl _ hs
        rw [card_insert_of_notMem fun hv => hc (Or.inr hv),
          erase_eq_of_notMem (by simp [Ne.symm hw]), image_singleton, card_singleton] at h2
        simp at h2
  have hvert : (E.endCone v κ).vertices = {0} := by
    ext w
    change ((E.endCone v κ).label {w}).isSome = true ↔ _
    rw [hcone]
    by_cases hw : w = 0
    · rw [if_pos hw, hw]
      exact iff_of_true rfl rfl
    · rw [if_neg hw]
      exact iff_of_false Bool.false_ne_true (by simpa using hw)
  refine (equivalent_of_discrete (P := P.link v') (Q := E.endCone v κ) (isDiscrete_of_le _ le_rfl)
    (isDiscrete_of_le _ le_rfl) (fun _ => 0) ?_ ?_ ?_).elim fun e => ⟨e, ?_⟩
  · rw [hlink, hvert]
    exact ⟨fun _ _ => rfl, fun x hx y hy _ => hx.trans hy.symm,
      fun w hw => ⟨a, rfl, hw.symm⟩⟩
  · rw [hlink]
    rintro w rfl
    rw [hcone, if_pos rfl, hl]
  · rw [hlink]
    rintro w rfl _
    refine (if_pos ⟨lineLabel, (hcone 0).trans (if_pos rfl), rfl⟩).trans ?_
    have hPo : (P.link v').orient {w} = P.orient {v', w} * shuffleSign {w} {v'} :=
      if_pos ⟨lineLabel, hl, rfl⟩
    rw [hPo, ho]
    simp [shuffleSign]
  · intro s hs
    exact absurd (show s ∈ (E.link v).faces from hs) (by simp [hfaces])

/-- A side that ends on the common boundary is a bordism to it from any empty manifold. -/
theorem exists_bordism_of_endsAt {S S₁ : Finset (Fin 3)} {ε ε₁ : ℤˣ} (h : EndsAt S ε S₁ ε₁)
    {K : PreAbstractSimplicialComplex (Fin 3)} (hK : ∀ s, s ∈ K.faces ↔ SeamFace S s)
    (M : DefectObj pointData) (hM : M.complex.vertices = ∅) :
    ∃ B : DefectBordism M (objOf ((lineTuple true q).dualComplex 1 K (endSign S ε))),
      B.complex = (lineTuple true q).dualComplex 0 (simplexBoundaryBall 1 S₁) (boundarySign ε₁) ∧
        B.outMap = id := by
  set E := (lineTuple true q).dualComplex 1 K (endSign S ε)
  set P := (lineTuple true q).dualComplex 0 (simplexBoundaryBall 1 S₁) (boundarySign ε₁)
  have hE : ∀ {u}, dualValue true 1 (SeamFace S) (endSign S ε) u = some lineLabel →
      E.label u = some lineLabel := label_eq_lineLabel hK
  have hP : ∀ {u}, dualValue true 0 (SideFace S₁) (boundarySign ε₁) u = some lineLabel →
      P.label u = some lineLabel := label_eq_lineLabel (F := SideFace S₁) (fun _ => Iff.rfl)
  have hEv : ∀ v ∈ E.vertices, (dualValue true 1 (SeamFace S) (endSign S ε) {v}).isSome :=
    fun v hv => isSome_dualValue hK hv
  refine ⟨{
    complex := P
    inMap := id
    outMap := id
    injOn_in := Set.injOn_id _
    injOn_out := Set.injOn_id _
    label_in := fun s hs => ?_
    label_out := fun s hs => ?_
    disjoint_ends := ?_
    isModelled := fun v hv _ hv' => ?_
    cone_in := fun v hv => absurd hv (by simp [hM])
    cone_out := fun v hv => ?_ }, rfl, rfl⟩
  · obtain ⟨w, hw⟩ := nonempty_of_mem_faces hs
    exact absurd (mem_vertices_of_mem hs hw) (by simp [hM])
  · obtain ⟨v, rfl⟩ := card_eq_one.1 (isDiscrete_of_le E le_rfl s hs)
    have hv : v ∈ E.vertices := hs
    obtain ⟨h1, h2, -⟩ := (h v (lt_of_mem_vertices hv)).1 (hEv v hv)
    rw [image_id]
    exact (hP h2).trans (hE h1).symm
  · simp [hM]
  · refine isModelledAt_of_pairAt (F := SideFace S₁) (fun _ => Iff.rfl) hv
      ((h v (lt_of_mem_vertices hv)).2
        (isSome_dualValue (F := SideFace S₁) (fun _ => Iff.rfl) hv) ?_)
    refine Option.not_isSome_iff_eq_none.1 fun hs => hv' ⟨v, ?_, rfl⟩
    show (E.label {v}).isSome
    rw [hE ((h v (lt_of_mem_vertices hv)).1 hs).1]
    rfl
  · obtain ⟨h1, -, a, -, ha, hla, hnb, ho⟩ := (h v (lt_of_mem_vertices hv)).1 (hEv v hv)
    refine equivalentRel_link_endCone E P (v' := v) id (hE h1) ha (hP hla)
      (fun w hwv hw => hnb w (lt_of_mem_vertices (mem_vertices_of_mem (s := {v, w}) hw (by simp)))
        hwv (isSome_dualValue (F := SideFace S₁) (fun _ => Iff.rfl) hw)) ?_
    rw [show P.orient {v, a} = dualSign 0 (boundarySign ε₁) {v, a} from orient_dualComplex
      ⟨lineLabel, hP hla, by rw [card_pair ha.symm]; rfl⟩, ho, one_mul,
      show E.orient {v} = dualSign 1 (endSign S ε) {v} from
        orient_dualComplex ⟨lineLabel, hE h1, rfl⟩]

/-- A point with a line of the second label next to it has no neighbourhood of the data. -/
theorem not_isModelledAt_of_second_line (P : StratifiedComplex pointData.Label 0) {v a : ℕ}
    (h3 : ∃ b : Bool, P.label {v} = some (⟨0, b⟩ : Σ i, pointLabels i))
    (h31 : P.label {v, a} = some (⟨1, false⟩ : Σ i, pointLabels i)) :
    ¬ StratifiedComplex.IsModelledAt pointData.adjacency P v := by
  have ha : a ≠ v := fun e => by
    obtain ⟨b, hb⟩ := h3
    rw [e, pair_eq_singleton] at h31
    exact absurd (congrArg Fin.val (Sigma.mk.inj (Option.some_inj.1 (hb.symm.trans h31))).1)
      Nat.zero_ne_one
  rintro ⟨x, o, hx, -, h | ⟨i, y, ε', S, rfl, hS, -, -, -, ⟨e⟩⟩⟩
  · obtain ⟨b, hb⟩ := h3
    obtain rfl := Option.some_inj.1 (hb.symm.trans hx)
    exact absurd h.1 (fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one)
  obtain rfl := Fin.fin_one_eq_zero i
  have hl : (P.link v).label {a} = some (⟨1, false⟩ : Σ i, pointLabels i) :=
    (show (if v ∈ ({a} : Finset ℕ) ∨ ({a} : Finset ℕ) = ∅ then none else P.label (insert v {a})) =
      some _ from (if_neg (by simpa using ha.symm)).trans h31)
  obtain ⟨p, hp⟩ := exists_point (P := P.link v) (v := a)
    (show ((P.link v).label {a}).isSome = true by rw [hl]; rfl) (isDiscrete_of_le _ le_rfl)
  obtain ⟨w, -, hw, -⟩ := (isDiscrete_of_le (joinSphere 1 (⟨Fin.castSucc 0, y⟩ : Σ i, pointLabels i)
    o S) le_rfl).exists_eq_single (e.toHomeomorph p)
  have hlab := e.labelAt_eq p
  rw [labelAt, labelAt, hp, hl] at hlab
  replace hlab : (joinSphere 1 (⟨Fin.castSucc 0, y⟩ : Σ i, pointLabels i) o S).label {w} =
      some (⟨1, false⟩ : Σ i, pointLabels i) := (congrArg _ hw.symm).trans hlab
  replace hlab := (label_joinSphere_singleton (c := 1) (L := pointLabels)
    (⟨Fin.castSucc 0, y⟩ : Σ i, pointLabels i) o S w).symm.trans hlab
  simp only [Fin.castSucc_zero, Fin.val_zero] at hlab
  split_ifs at hlab with h1 h2 h4
  · exact absurd h4.2 (by decide)
  have hSeq : Equivalent S (twoPoints ε') :=
    Equivalence.eqvGen_iff equivalence_equivalent |>.1 (Quot.eqvGen_exact hS)
  obtain ⟨f⟩ := hSeq
  obtain ⟨q, hq⟩ := exists_point (P := S) (v := w / 2)
    (show (S.label {w / 2}).isSome = true by rw [hlab]; rfl) (isDiscrete_of_le _ le_rfl)
  obtain ⟨r, hr, hr', -⟩ := (isDiscrete_twoPoints ε').exists_eq_single (f.toHomeomorph q)
  have hlab' := f.labelAt_eq q
  have hc := ((label_twoPoints hr).symm.trans ((congrArg _ hr'.symm).trans hlab')).trans
    ((congrArg _ hq).trans hlab)
  exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj (Option.some_inj.1 hc)).2)

/-- With the second label on lines the middle of the first edge of the triangle has no neighbourhood
of the data. -/
theorem not_isModelledAt_boundary (ε : ℤˣ) :
    ¬ StratifiedComplex.IsModelledAt pointData.adjacency
      ((lineTuple false).dualComplex 0 (simplexBoundaryBall 1 univ) (boundarySign ε)) 3 := by
  have hd : (∃ b : Bool, dualValue false 0 (SideFace univ) (boundarySign ε) {3} =
      some (⟨0, b⟩ : Σ i, pointLabels i)) ∧
      dualValue false 0 (SideFace univ) (boundarySign ε) {3, 1} =
        some (⟨1, false⟩ : Σ i, pointLabels i) := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> decide +kernel
  obtain ⟨⟨b, hb⟩, h⟩ := hd
  exact not_isModelledAt_of_second_line _ (a := 1)
    ⟨b, (label_dualComplex (F := SideFace univ) (fun _ => Iff.rfl) _).trans hb⟩
    ((label_dualComplex (F := SideFace univ) (fun _ => Iff.rfl) _).trans h)

end DefectTQFT.PointModel
