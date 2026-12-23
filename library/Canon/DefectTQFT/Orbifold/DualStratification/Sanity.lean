import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.AlgebraicTopology.Quasicategory.Shape.Transfer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Defs

/-!
# Tests of the dual stratification
-/

namespace DefectTQFT.DualStratificationSanity

variable {V : Type*}

/-- Every face of a complex is a vertex of its barycentric subdivision. -/
theorem singleton_mem_barycentricSubdivision (K : PreAbstractSimplicialComplex V) {s : Finset V}
    (hs : s ∈ K.faces) : {s} ∈ (barycentricSubdivision K).faces := by
  refine ⟨Finset.singleton_nonempty s, by simpa using hs, ?_⟩
  simp [IsChain]

/-- The subdivision is that of an abstract simplicial complex on the subtype of its faces, read
in the finite subsets of the vertices. -/
theorem barycentricSubdivision_eq_map (K : AbstractSimplicialComplex V) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces =
      (fun c : Finset K.faces => c.map (Function.Embedding.subtype _)) ''
        K.barycentricSubdivision.faces := by
  ext c
  constructor
  · rintro ⟨hne, hK, hch⟩
    classical
    refine ⟨c.subtype (· ∈ K.faces), ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hne
      exact ⟨⟨a, hK a ha⟩, Finset.mem_subtype.2 ha⟩
    · intro a ha b hb hab
      exact hch (Finset.mem_subtype.1 ha) (Finset.mem_subtype.1 hb) fun h => hab (Subtype.ext h)
    · exact Finset.subtype_map_of_mem hK
  · rintro ⟨d, ⟨hne, hch⟩, rfl⟩
    refine ⟨hne.map, fun s hs => ?_, ?_⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hs
      exact a.2
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
      exact hch ha' hb' fun h => hab (congrArg _ h)

/-- Each subdivided face is a vertex of the subdivision, and the subdivision is a complex. -/
theorem subset_mem_barycentricSubdivision (K : PreAbstractSimplicialComplex V)
    {c d : Finset (Finset V)} (hc : c ∈ (barycentricSubdivision K).faces) (hd : d ⊆ c)
    (hne : d.Nonempty) : d ∈ (barycentricSubdivision K).faces :=
  ((barycentricSubdivision K).isRelLowerSet_faces hc).2 hd hne

/-- The subdivided edge has no simplex joining its two ends. -/
theorem ends_not_mem_barycentricSubdivision (K : PreAbstractSimplicialComplex ℕ) :
    ({{0}, {1}} : Finset (Finset ℕ)) ∉ (barycentricSubdivision K).faces := by
  rintro ⟨-, -, h⟩
  have h' := h (show ({0} : Finset ℕ) ∈ (({{0}, {1}} : Finset (Finset ℕ)) : Set (Finset ℕ)) by simp)
    (show ({1} : Finset ℕ) ∈ (({{0}, {1}} : Finset (Finset ℕ)) : Set (Finset ℕ)) by simp)
    (by decide)
  rcases h' with h' | h' <;> simp at h'

variable [DecidableEq V]

/-- The dual cell through the open simplex of a chain is that of the least member of the chain. -/
theorem dualCell_eq_of_isLeast {c : Finset (Finset V)} {s : Finset V} (hs : s ∈ c)
    (h : ∀ t ∈ c, s ⊆ t) : dualCell c = s := by
  have hc : c.Nonempty := ⟨s, hs⟩
  rw [dualCell, dif_pos hc]
  exact le_antisymm (Finset.inf'_le id hs) (Finset.le_inf' hc id fun t ht => h t ht)

/-- The open simplex of a chain lies on the dual cell of one member of the chain, which lies in
all the others. -/
theorem dualCell_mem (K : PreAbstractSimplicialComplex V) {c : Finset (Finset V)}
    (hc : c ∈ (barycentricSubdivision K).faces) :
    dualCell c ∈ c ∧ dualCell c ∈ K.faces ∧ ∀ t ∈ c, dualCell c ⊆ t := by
  obtain ⟨hne, hK, hch⟩ := hc
  obtain ⟨s, hs, hmin⟩ := c.exists_minimal hne
  have h : ∀ t ∈ c, s ⊆ t := fun t ht => (hch.total hs ht).elim id fun h => hmin ht h
  rw [dualCell_eq_of_isLeast hs h]
  exact ⟨hs, hK s hs, h⟩

/-- The dual cells close up in the opposite order: a face of an open simplex on the dual cell of
`s` lies on the dual cell of a simplex that contains `s`. -/
theorem dualCell_subset {c d : Finset (Finset V)} (hd : d.Nonempty) (hdc : d ⊆ c) :
    dualCell c ⊆ dualCell d := by
  rw [dualCell, dif_pos (hd.mono hdc), dualCell, dif_pos hd]
  exact Finset.le_inf' hd id fun t ht => Finset.inf'_le id (hdc ht)

/-- In a complex of dimension `n` the dual cell of a simplex of dimension `j` has at most the
dimension `n - j`. -/
theorem card_add_card_dualCell_le (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (hn : ∀ s ∈ K.faces, s.card ≤ n + 1) {c : Finset (Finset V)}
    (hc : c ∈ (barycentricSubdivision K).faces) : c.card + (dualCell c).card ≤ n + 2 := by
  obtain ⟨-, -, hle⟩ := dualCell_mem K hc
  have hinj : Set.InjOn Finset.card (c : Set (Finset V)) := fun s hs t ht e =>
    (hc.2.2.total hs ht).elim (fun h => Finset.eq_of_subset_of_card_le h e.ge)
      fun h => (Finset.eq_of_subset_of_card_le h e.le).symm
  have h := Finset.card_le_card_of_injOn Finset.card
    (t := Finset.Icc (dualCell c).card (n + 1))
    (fun s hs => Finset.mem_coe.2 (Finset.mem_Icc.2
      ⟨Finset.card_le_card (hle s hs), hn s (hc.2.1 s hs)⟩)) hinj
  have h' := Finset.card_le_card (hle _ (dualCell_mem K hc).1)
  have h'' := hn _ (dualCell_mem K hc).2.1
  rw [Nat.card_Icc] at h
  omega

/-- It has that dimension where the simplex lies in one of dimension `n`: the dual cell of `s`
contains an open simplex of dimension `n - j`. -/
theorem exists_dualCell_eq (K : PreAbstractSimplicialComplex V) {t : Finset V} (ht : t ∈ K.faces)
    (s : Finset V) (hs : s.Nonempty) (hst : s ⊆ t) :
    ∃ c ∈ (barycentricSubdivision K).faces, dualCell c = s ∧ c.card + s.card = t.card + 1 := by
  induction hk : (t \ s).card generalizing s with
  | zero =>
    obtain rfl : s = t := hst.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk))
    exact ⟨{s}, ⟨Finset.singleton_nonempty s, by simpa using ht, by simp [IsChain]⟩,
      dualCell_eq_of_isLeast (by simp) (by simp), by simp [add_comm]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (t \ s).card by omega)
    obtain ⟨hat, has⟩ := Finset.mem_sdiff.1 ha
    obtain ⟨c, hc, hcs, hcard⟩ := ih (insert a s) (Finset.insert_nonempty a s)
      (Finset.insert_subset hat hst)
      (by rw [Finset.sdiff_insert, Finset.card_erase_of_mem ha, hk, Nat.add_sub_cancel])
    have hle : ∀ u ∈ c, s ⊆ u := fun u hu =>
      (Finset.subset_insert a s).trans (hcs ▸ (dualCell_mem K hc).2.2 u hu)
    have hsc : s ∉ c := fun h =>
      has ((hcs ▸ (dualCell_mem K hc).2.2 s h : insert a s ⊆ s) (Finset.mem_insert_self a s))
    refine ⟨insert s c, ⟨Finset.insert_nonempty s c, ?_, ?_⟩,
      dualCell_eq_of_isLeast (Finset.mem_insert_self s c) ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact (K.isRelLowerSet_faces ht).2 hst hs
      · exact hc.2.1 u hu
    · rw [Finset.coe_insert]
      exact hc.2.2.insert fun u hu _ => Or.inl (hle u hu)
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      exacts [subset_rfl, hle u hu]
    · rw [Finset.card_insert_of_notMem hsc]
      rw [Finset.card_insert_of_notMem has] at hcard
      omega

omit [DecidableEq V] in
/-- An increasing list has no inversion. -/
theorem inversions_increasing [LinearOrder V] :
    ∀ l : List V, l.Pairwise (· ≤ ·) → inversions l = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rw [inversions, inversions_increasing l h.2, add_zero, List.countP_eq_zero]
    exact fun b hb => by simpa using h.1 b hb

/-- The point dual to a top simplex has the sign of that simplex. -/
theorem dualOrientation_point [LinearOrder V] (σ : Finset V → ℤˣ) (s : Finset V) :
    dualOrientation σ [s] = σ s := by
  simp [dualOrientation, flagSign, listingSign, flagList,
    inversions_increasing _ (s.pairwise_sort (· ≤ ·))]

/-- A stratum of full dimension has the orientation of the manifold: on the chain from a vertex
the sign is that of the ordering by the gained vertices. -/
theorem dualOrientation_top [LinearOrder V] (σ : Finset V → ℤˣ) (v : V) (l : List (Finset V)) :
    dualOrientation σ ({v} :: l) = listingSign σ (v :: flagList {v} l) := by
  simp [dualOrientation, flagSign, flagList]

/-- In the orientation in which increasing orders are positive, the point dual to the segment
from `0` to `1` is positive. -/
theorem dualOrientation_segment :
    dualOrientation (fun _ : Finset ℕ => 1) [({0, 1} : Finset ℕ)] = 1 := by
  have h1 : ({0, 1} : Finset ℕ).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  simp [dualOrientation, flagSign, listingSign, flagList, h1, inversions]

/-- In that orientation of the segment its half at the lower end runs with the segment and its
half at the upper end against it: both run from their vertex to the middle. -/
theorem dualOrientation_halves :
    dualOrientation (fun _ : Finset ℕ => 1) [({0} : Finset ℕ), {0, 1}] = 1 ∧
      dualOrientation (fun _ : Finset ℕ => 1) [({1} : Finset ℕ), {0, 1}] = -1 := by
  have h1 : ({0, 1} : Finset ℕ) \ {0} = {1} := by decide
  have h2 : ({0, 1} : Finset ℕ) \ {1} = {0} := by decide
  simp [dualOrientation, flagSign, listingSign, flagList, inversions, h1, h2]

/-- In an oriented triangle with vertices `0, 1, 2` the line dual to the edge from `0` to `1`
points out of the triangle: followed by the edge it gives the orientation of the plane. -/
theorem dualOrientation_edge (σ : Finset ℕ → ℤˣ) :
    dualOrientation σ [({0, 1} : Finset ℕ), {0, 1, 2}] = -σ {0, 1, 2} := by
  have h : flagList ∅ [({0, 1} : Finset ℕ), {0, 1, 2}] = [0, 1, 2] := by
    have h1 : ({0, 1} : Finset ℕ).sort (· ≤ ·) = [0, 1] := by
      rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
    have h2 : ({0, 1, 2} : Finset ℕ) \ {0, 1} = {2} := by decide
    simp [flagList, h1, h2]
  simp [dualOrientation, flagSign, listingSign, inversions, h]

/-- The two triangles of the boundary of a tetrahedron that meet in the edge from `1` to `2` give
their common line the same orientation on either side: pointing out of one, into the other. -/
theorem dualOrientation_edge_coherent :
    dualOrientation (fun f => simplexBoundaryOrientation 2 1 (f.sort (· ≤ ·)))
        [({1, 2} : Finset (Fin 4)), {0, 1, 2}] =
      -dualOrientation (fun f => simplexBoundaryOrientation 2 1 (f.sort (· ≤ ·)))
        [({1, 2} : Finset (Fin 4)), {1, 2, 3}] := by
  have h1 : ({1, 2} : Finset (Fin 4)).sort (· ≤ ·) = [1, 2] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have h2 : ({0, 1, 2} : Finset (Fin 4)) \ {1, 2} = {0} := by decide
  have h3 : ({1, 2, 3} : Finset (Fin 4)) \ {1, 2} = {3} := by decide
  have h4 : ({0, 1, 2} : Finset (Fin 4)).sort (· ≤ ·) = [0, 1, 2] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by decide),
      Finset.sort_insert (r := (· ≤ ·)) (by simp) (by decide), Finset.sort_singleton]
  have h5 : ({1, 2, 3} : Finset (Fin 4)).sort (· ≤ ·) = [1, 2, 3] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by decide),
      Finset.sort_insert (r := (· ≤ ·)) (by simp) (by decide), Finset.sort_singleton]
  have e2 : ([1, 2] ++ ([0] ++ []) : List (Fin 4)).toFinset = {0, 1, 2} := by decide
  have e3 : ([1, 2] ++ ([3] ++ []) : List (Fin 4)).toFinset = {1, 2, 3} := by decide
  simp only [dualOrientation, flagSign, listingSign, flagList, Finset.sdiff_empty, h1, h2, h3,
    Finset.sort_singleton, e2, e3, h4, h5]
  decide

omit [DecidableEq V] in
/-- Exchanging two different neighbours changes the parity of the inversions. -/
theorem inversions_swap [LinearOrder V] {a b : V} (hab : a ≠ b) (Q : List V) :
    ∀ P, (-1 : ℤˣ) ^ inversions (P ++ b :: a :: Q) = -(-1) ^ inversions (P ++ a :: b :: Q)
  | [] => by
    rcases lt_or_gt_of_ne hab with h | h <;>
      simp [inversions, h, h.not_gt, pow_add, mul_comm, mul_left_comm, mul_assoc]
  | x :: P => by
    have e := ((List.Perm.swap a b Q).append_left P).countP_eq fun c => decide (c < x)
    simp [inversions, pow_add, inversions_swap hab Q P, e]

omit [DecidableEq V] in
/-- Moving an entry behind a block that does not contain it changes the parity of the inversions
by the length of the block. -/
theorem moveBlock [LinearOrder V] (a : V) : ∀ B P Q, a ∉ B →
    (-1 : ℤˣ) ^ inversions (P ++ a :: (B ++ Q)) =
      (-1) ^ B.length * (-1) ^ inversions (P ++ B ++ a :: Q) := by
  intro B
  induction B with
  | nil => simp
  | cons b B ih =>
    intro P Q hB
    rw [List.mem_cons, not_or] at hB
    rw [List.cons_append, inversions_swap (Ne.symm hB.1) (B ++ Q) P, List.append_cons,
      ih (P ++ [b]) Q hB.2]
    simp [pow_succ, List.append_assoc]

omit [DecidableEq V] in
/-- Exchanging two blocks without a common entry changes the parity of the inversions by the
product of their lengths. -/
theorem exchangeBlocks [LinearOrder V] : ∀ A B P : List V, (∀ a ∈ A, a ∉ B) →
    (-1 : ℤˣ) ^ inversions (P ++ A ++ B) =
      (-1) ^ (A.length * B.length) * (-1) ^ inversions (P ++ B ++ A) := by
  intro A
  induction A with
  | nil => simp
  | cons a A ih =>
    intro B P hAB
    rw [List.append_cons P a A, ih B (P ++ [a]) fun x hx => hAB x (List.mem_cons_of_mem a hx),
      List.append_assoc P [a] B, List.append_assoc P, List.append_assoc [a] B A,
      List.singleton_append, moveBlock a B P A (hAB a List.mem_cons_self), ← mul_assoc, ← pow_add,
      List.length_cons, Nat.succ_mul]

/-- The stratum followed by the simplex gives the orientation: on a flag that gains at each step
one vertex outside its first simplex, the sign is that of the listing by the first vertex, then
the gained ones, then the other vertices of the first simplex. -/
theorem dualOrientation_stratum_then_simplex [LinearOrder V] (σ : Finset V → ℤˣ) (s : Finset V)
    (u : V) (rest : List V) (l : List (Finset V)) (hs : s.sort (· ≤ ·) = u :: rest)
    (hl : (flagList s l).length = l.length) (hgain : ∀ a ∈ flagList s l, a ∉ s) :
    dualOrientation σ (s :: l) = listingSign σ (u :: (flagList s l ++ rest)) := by
  have hcard : s.card - 1 = rest.length := by
    rw [← Finset.length_sort (· ≤ ·) (s := s), hs]
    simp
  have e := exchangeBlocks (flagList s l) rest [u] fun a ha har =>
    hgain a ha ((Finset.mem_sort (· ≤ ·)).1 (hs ▸ List.mem_cons_of_mem u har))
  have hset : (u :: (rest ++ flagList s l)).toFinset = (u :: (flagList s l ++ rest)).toFinset :=
    List.toFinset_eq_of_perm _ _ ((List.perm_append_comm).cons u)
  simp only [List.cons_append, List.nil_append] at e
  simp only [dualOrientation, flagSign, listingSign, flagList, Finset.sdiff_empty, hs, hcard,
    List.cons_append, hset, e, hl]
  rw [Nat.mul_comm, mul_left_comm]

/-- Two flags of one dual cell that differ in one middle member orient it coherently. -/
theorem dualOrientation_flip [LinearOrder V] (σ : Finset V → ℤˣ) (s : Finset V) (a b : V)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (l : List (Finset V)) :
    dualOrientation σ (s :: insert a s :: insert b (insert a s) :: l) =
      -dualOrientation σ (s :: insert b s :: insert b (insert a s) :: l) := by
  have h1 : insert a s \ s = {a} := by grind
  have h2 : insert b (insert a s) \ insert a s = {b} := by grind
  have h3 : insert b s \ s = {b} := by grind
  have h4 : insert b (insert a s) \ insert b s = {a} := by grind
  simp only [dualOrientation, flagSign, listingSign, flagList, Finset.sdiff_empty, h1, h2, h3, h4,
    Finset.sort_singleton, List.length_cons, List.singleton_append]
  rw [inversions_swap (Ne.symm hab) _ (s.sort (· ≤ ·)), mul_neg, mul_neg,
    List.toFinset_eq_of_perm _ _ ((List.Perm.swap b a _).append_left (s.sort (· ≤ ·)))]

/-- In the standard plane triangle, the line from the barycentre of the edge from `0` to `1` to
that of the triangle, followed by the edge, gives the plane's orientation times the dual sign. -/
theorem dualOrientation_plane :
    0 < ((dualOrientation (fun _ : Finset ℕ => 1)
        [({0, 1} : Finset ℕ), {0, 1, 2}] : ℤ) : ℚ) *
      (!![(1 : ℚ) / 3 - 1 / 2, 1 / 3; 1, 0]).det := by
  rw [dualOrientation_edge]
  simp [Matrix.det_fin_two]

/-- In the standard space tetrahedron, the surface triangle dual to the edge from `0` to `1`,
followed by the edge, gives the orientation of space times the dual sign. -/
theorem dualOrientation_space :
    0 < ((dualOrientation (fun _ : Finset ℕ => 1)
        [({0, 1} : Finset ℕ), {0, 1, 2}, {0, 1, 2, 3}] : ℤ) : ℚ) *
      (!![(1 : ℚ) / 3 - 1 / 2, 1 / 3, 0; 1 / 4 - 1 / 2, 1 / 4, 1 / 4; 1, 0, 0]).det := by
  have h1 : ({0, 1} : Finset ℕ).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have h2 : ({0, 1, 2} : Finset ℕ) \ {0, 1} = {2} := by decide
  have h3 : ({0, 1, 2, 3} : Finset ℕ) \ {0, 1, 2} = {3} := by decide
  simp [dualOrientation, flagSign, listingSign, flagList, h1, h2, h3, Matrix.det_fin_three,
    inversions]

/-- The facets omitting an even and an odd vertex have opposite signs in increasing order. -/
theorem simplexBoundaryOrientation_increasing :
    simplexBoundaryOrientation 2 1 ([1, 2, 3] : List (Fin 4)) = 1 ∧
    simplexBoundaryOrientation 2 1 ([0, 2, 3] : List (Fin 4)) = -1 ∧
    simplexBoundaryOrientation 2 1 ([2, 1, 3] : List (Fin 4)) = -1 ∧
    simplexBoundaryOrientation 2 (-1) ([1, 2, 3] : List (Fin 4)) = -1 := by
  decide

/-- The two sides of a move together fill the boundary of the simplex and nothing more. -/
theorem simplexBoundaryBall_union (n : ℕ) (S : Finset (Fin (n + 2))) :
    (simplexBoundaryBall n S).faces ∪ (simplexBoundaryBall n Sᶜ).faces =
      {s | s.Nonempty ∧ s ≠ Finset.univ} := by
  ext s
  constructor
  · rintro (⟨hs, i, -, his⟩ | ⟨hs, i, -, his⟩) <;>
      exact ⟨hs, fun h => his (h ▸ Finset.mem_univ i)⟩
  · rintro ⟨hs, hne⟩
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hne (Finset.eq_univ_of_forall h)
    by_cases hiS : i ∈ S
    · exact Or.inl ⟨hs, i, hiS, hi⟩
    · exact Or.inr ⟨hs, i, Finset.mem_compl.2 hiS, hi⟩

/-- A side is the subcomplex that its facets generate. -/
theorem simplexBoundaryBall_generated (n : ℕ) (S : Finset (Fin (n + 2)))
    (s : Finset (Fin (n + 2))) :
    s ∈ (simplexBoundaryBall n S).faces ↔
      s.Nonempty ∧ ∃ i ∈ S, s ⊆ ({i}ᶜ : Finset (Fin (n + 2))) := by
  simp [simplexBoundaryBall, Finset.subset_compl_comm (s := s)]

/-- A facet lies on exactly one side of a move. -/
theorem facet_mem_simplexBoundaryBall (n : ℕ) (S : Finset (Fin (n + 2))) (i : Fin (n + 2)) :
    ({i}ᶜ : Finset (Fin (n + 2))) ∈ (simplexBoundaryBall n S).faces ↔ i ∈ S := by
  constructor
  · rintro ⟨-, j, hj, hji⟩
    have : j = i := by simpa using hji
    exact this ▸ hj
  · intro hi
    refine ⟨?_, i, hi, by simp⟩
    rw [← Finset.card_pos, Finset.card_compl]
    simp

/-- An orientation and a chain read in the boundary agree with the same chain read inside: if
`σ'` gives a boundary simplex the orientation induced with the outward normal first, from the top
simplex that gains the vertex `v`, the dual cell in the boundary gets the boundary orientation of
the dual cell in the manifold. -/
theorem dualOrientation_boundary [LinearOrder V] (σ σ' : Finset V → ℤˣ) (s : Finset V)
    (l : List (Finset V)) (top : Finset V) (v : V) (hcard : 0 < s.card)
    (hlast : flagList ∅ (s :: l ++ [top]) = flagList ∅ (s :: l) ++ [v])
    (hnd : (flagList ∅ (s :: l) ++ [v]).Nodup)
    (hlen : (flagList ∅ (s :: l)).length = s.card + l.length)
    (ho : σ' (flagList ∅ (s :: l)).toFinset =
      σ (insert v (flagList ∅ (s :: l)).toFinset) *
        (-1) ^ ((flagList ∅ (s :: l)).toFinset.filter (· < v)).card) :
    dualOrientation σ' (s :: l) =
      (-1) ^ (l.length + 1) * dualOrientation σ (s :: l ++ [top]) := by
  obtain ⟨j, hj⟩ : ∃ j, s.card = j + 1 := ⟨s.card - 1, by omega⟩
  simp only [List.cons_append] at hlast
  simp only [dualOrientation, flagSign, listingSign, List.cons_append, hlast, List.length_append,
    List.length_singleton, hj, Nat.add_sub_cancel]
  set L := flagList ∅ (s :: l) with hL
  rw [List.nodup_append] at hnd
  obtain ⟨hndL, -, hv⟩ := hnd
  have hv' : v ∉ L := fun h => hv v h v (List.mem_singleton_self v) rfl
  have hins : (L ++ [v]).toFinset = insert v L.toFinset := by
    ext x; simp
  have hcount : L.countP (fun b => decide (b < v)) = (L.toFinset.filter (· < v)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hndL.filter _)]
    congr 1
    ext x
    simp
  have e := moveBlock v L [] [] hv'
  simp only [List.nil_append, List.append_nil, inversions, pow_add, hcount] at e
  rw [ho, hins, mul_assoc (σ _), e, hlen, hj]
  rw [mul_left_comm (σ _) ((-1 : ℤˣ) ^ (j + 1 + l.length)), ← mul_assoc, ← mul_assoc, ← pow_add,
    ← mul_assoc, ← mul_assoc, ← pow_add]
  congr 3
  rw [Nat.mul_succ]
  omega

/-- The induced orientation, with the missing vertex put in front: an ordering `l` of the facet
that omits `i` has the sign of the ordering `i, l` of the whole simplex. -/
theorem simplexBoundaryOrientation_eq (n : ℕ) (ε : ℤˣ) (i : Fin (n + 2)) (l : List (Fin (n + 2)))
    (hl : (i :: l).Nodup) (hlen : (i :: l).length = n + 2) :
    simplexBoundaryOrientation n ε l = ε * (-1) ^ inversions (i :: l) := by
  obtain ⟨hi, hnd⟩ := List.nodup_cons.1 hl
  have huniv : (i :: l).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hl, hlen, Fintype.card_fin])
  have hfin : l.toFinset = {i}ᶜ := by
    ext x
    have hx := Finset.ext_iff.1 huniv x
    simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
      iff_true] at hx
    simp only [List.mem_toFinset, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun h e => hi (e ▸ h), fun h => hx.resolve_left h⟩
  have hcount : l.countP (fun b => decide (b < i)) = i := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    refine Eq.trans (congrArg Finset.card ?_) (Fin.card_Iio i)
    ext x
    have hx := Finset.ext_iff.1 hfin x
    simp only [List.mem_toFinset, Finset.mem_compl, Finset.mem_singleton] at hx
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_Iio, hx]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  rw [simplexBoundaryOrientation, inversions, hcount, hfin]
  simp

/-- The boundary is oriented coherently: two facets that meet in a face of codimension one, both
listed with the vertices of that face last, have opposite signs. -/
theorem simplexBoundaryOrientation_coherent (n : ℕ) (ε : ℤˣ) (i j : Fin (n + 2))
    (l : List (Fin (n + 2))) (hl : (i :: j :: l).Nodup) (hlen : (i :: j :: l).length = n + 2) :
    simplexBoundaryOrientation n ε (j :: l) = -simplexBoundaryOrientation n ε (i :: l) := by
  have hij : i ≠ j := fun h => (List.nodup_cons.1 hl).1 (h ▸ List.mem_cons_self)
  rw [simplexBoundaryOrientation_eq n ε i _ hl hlen, simplexBoundaryOrientation_eq n ε j (i :: l)
    ((List.Perm.swap j i l).nodup_iff.1 hl) hlen]
  have h := inversions_swap hij l []
  simp only [List.nil_append] at h
  rw [h, mul_neg, neg_neg]

/-- In the plane triangle with the corners `(0, 0)`, `(1, 0)` and `(0, 1)`, each edge taken in
increasing order has the sign of the outward normal followed by the edge. -/
theorem simplexBoundaryOrientation_plane :
    0 < ((simplexBoundaryOrientation 1 1 ([1, 2] : List (Fin 3)) : ℤ) : ℚ) *
        (!![(1 : ℚ), 1; -1, 1]).det ∧
      0 < ((simplexBoundaryOrientation 1 1 ([0, 2] : List (Fin 3)) : ℤ) : ℚ) *
        (!![(-1 : ℚ), 0; 0, 1]).det ∧
      0 < ((simplexBoundaryOrientation 1 1 ([0, 1] : List (Fin 3)) : ℤ) : ℚ) *
        (!![(0 : ℚ), -1; 1, 0]).det := by
  have h1 : simplexBoundaryOrientation 1 1 ([1, 2] : List (Fin 3)) = 1 := by decide
  have h2 : simplexBoundaryOrientation 1 1 ([0, 2] : List (Fin 3)) = -1 := by decide
  have h3 : simplexBoundaryOrientation 1 1 ([0, 1] : List (Fin 3)) = 1 := by decide
  simp [h1, h2, h3, Matrix.det_fin_two]

end DefectTQFT.DualStratificationSanity
