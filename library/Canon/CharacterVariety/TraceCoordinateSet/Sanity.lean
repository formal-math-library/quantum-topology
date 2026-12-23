import Canon.CharacterVariety.TraceCoordinateSet
import Canon.CharacterVariety.Character.Sanity
import Canon.CharacterVariety.TraceCoordinates.Sanity
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.CharacterVariety.TraceCoordinates

/-!
# Tests for the trace coordinates on the set of characters

The trace coordinates of short lists are the trace functions of a generator, of a product of
two and of three generators; their values at the character of a representation are the traces
of the products of the matrices; the coordinate of the empty list is the constant `2`.  A trace
coordinate does not change when its indices are permuted cyclically, but the order matters:
`t_{123} ≠ t_{321}` for three matrices.  The set `T` has a member for each nonempty set of
indices and no other; it is empty for the empty family, a single function for one element and
the three distinct functions `t_1`, `t_2`, `t_{12}` for a free basis of the free group of rank
two, where it does not contain the constant `2`.  If the family generates the group, `T`
generates the coordinate ring of the set of characters.
-/

namespace CharacterVariety.TraceCoordinateSanity

variable {G : Type*} [Group G]

/-! ### The trace coordinates of short lists -/

/-- The trace coordinate `t_i` is the trace function of `a i`. -/
theorem traceCoordinate_singleton {ι : Type*} (a : ι → G) (i : ι) :
    traceCoordinate a [i] = traceFunction (a i) := by
  simp [traceCoordinate]

/-- The trace coordinate `t_{ij}` is the trace function of `a i * a j`. -/
theorem traceCoordinate_pair {ι : Type*} (a : ι → G) (i j : ι) :
    traceCoordinate a [i, j] = traceFunction (a i * a j) := by
  simp [traceCoordinate]

/-- The trace coordinate `t_{ijk}` is the trace function of `a i * a j * a k`. -/
theorem traceCoordinate_triple {ι : Type*} (a : ι → G) (i j k : ι) :
    traceCoordinate a [i, j, k] = traceFunction (a i * a j * a k) := by
  simp [traceCoordinate, mul_assoc]

/-- The trace coordinate of the empty list is the constant `2`. -/
theorem traceCoordinate_nil {ι : Type*} (a : ι → G) : traceCoordinate a [] = 2 := by
  simp [traceCoordinate, traceFunction_one]

/-- The source's description: at the character of `ρ`, the trace coordinate `t_{ijk}` takes
the value the trace of the product of matrices `ρ (a i) * ρ (a j) * ρ (a k)`. -/
theorem traceCoordinate_triple_apply {ι : Type*} (a : ι → G) (i j k : ι)
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceCoordinate a [i, j, k] (characterMapB ρ) =
      Matrix.trace ((ρ (a i)).1 * (ρ (a j)).1 * (ρ (a k)).1) := by
  rw [traceCoordinate_triple, traceFunction_apply_characterMap, map_mul, map_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]

/-- A trace coordinate does not change when its indices are permuted cyclically. -/
theorem traceCoordinate_append_comm {ι : Type*} (a : ι → G) (l₁ l₂ : List ι) :
    traceCoordinate a (l₁ ++ l₂) = traceCoordinate a (l₂ ++ l₁) := by
  simp only [traceCoordinate, List.map_append, List.prod_append]
  rw [← traceFunction_conj ((l₂.map a).prod * (l₁.map a).prod) (l₁.map a).prod]
  congr 1
  group

/-- The order of the indices matters: for the three matrices `[1, 1; 0, 1]`, `[0, -1; 1, 0]`,
`diag(2, 1/2)` of `SL₂(ℂ)`, the coordinates `t_{123}` and `t_{321}` take the values `2` and
`1/2` at the character of the identity representation. -/
theorem traceCoordinate_triple_ne_reverse :
    traceCoordinate ![sl2Upper (1 : ℂ), sl2Companion 0, sl2Diag 2 2⁻¹ (by norm_num)] [0, 1, 2]
        (characterMapB (MonoidHom.id _)) = 2 ∧
      traceCoordinate ![sl2Upper (1 : ℂ), sl2Companion 0, sl2Diag 2 2⁻¹ (by norm_num)] [2, 1, 0]
        (characterMapB (MonoidHom.id _)) = 1 / 2 := by
  constructor
  · rw [traceCoordinate_triple_apply]
    simp [coe_sl2Upper, coe_sl2Companion, coe_sl2Diag, Matrix.trace_fin_two]
  · rw [traceCoordinate_triple_apply]
    simp [coe_sl2Upper, coe_sl2Companion, coe_sl2Diag, Matrix.trace_fin_two]

/-- Link with the trace coordinates of a representation: the value at the character of `ρ` of
the trace coordinate of the increasing list of the members of a set `I` of indices is the
coordinate of `ρ` indexed by `I`. -/
theorem traceCoordinate_apply_eq_traceCoordinates {n : ℕ} (a : Fin n → G)
    (I : {I : Finset (Fin n) // I.Nonempty}) (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    traceCoordinate a ((List.finRange n).filter (· ∈ I.1)) (characterMapB ρ) =
      traceCoordinates a ρ I :=
  rfl

/-! ### The set of trace coordinates -/

/-- The trace function of each member of the family is in `T`. -/
theorem traceFunction_mem {ι : Type*} [LinearOrder ι] (a : ι → G) (i : ι) :
    traceFunction (a i) ∈ traceCoordinateSet a :=
  ⟨[i], by simp, by simp, (traceCoordinate_singleton a i).symm⟩

/-- The trace function of the product of two members, taken in increasing order of the
indices, is in `T`. -/
theorem traceFunction_mul_mem {ι : Type*} [LinearOrder ι] (a : ι → G) {i j : ι} (h : i < j) :
    traceFunction (a i * a j) ∈ traceCoordinateSet a :=
  ⟨[i, j], by simp, by simp [h], (traceCoordinate_pair a i j).symm⟩

/-- An increasing list of indices in `Fin n` is the list of the members of a finite set, in
increasing order. -/
theorem eq_filter_finRange {n : ℕ} {l : List (Fin n)} (h : l.Pairwise (· < ·)) :
    l = (List.finRange n).filter (· ∈ l.toFinset) := by
  refine List.Perm.eq_of_pairwise' (r := (· < ·)) h
    ((List.sortedLT_finRange n).pairwise.filter _) ?_
  refine (List.perm_ext_iff_of_nodup (h.imp ne_of_lt)
    ((List.nodup_finRange n).filter _)).2 fun x => ?_
  simp

/-- The set `T` has one member for each nonempty set of indices: the trace function of the
product of its members in increasing order. -/
theorem mem_traceCoordinateSet_iff {n : ℕ} (a : Fin n → G) (t : characterSet G → ℂ) :
    t ∈ traceCoordinateSet a ↔
      ∃ I : Finset (Fin n), I.Nonempty ∧ t = traceFunction (orderedProd a I) := by
  constructor
  · rintro ⟨l, hl, hp, rfl⟩
    refine ⟨l.toFinset, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
      exact ⟨x, List.mem_toFinset.2 hx⟩
    · conv_lhs => rw [eq_filter_finRange hp]
      rfl
  · rintro ⟨I, ⟨x, hx⟩, rfl⟩
    refine ⟨(List.finRange n).filter (· ∈ I), ?_, (List.sortedLT_finRange n).pairwise.filter _,
      rfl⟩
    intro h
    have : x ∈ (List.finRange n).filter (· ∈ I) := by simp [hx]
    rw [h] at this
    simp at this

/-- The set `T` of a family of `n` elements is finite. -/
theorem finite_traceCoordinateSet {n : ℕ} (a : Fin n → G) : (traceCoordinateSet a).Finite := by
  refine (Set.finite_range fun I : Finset (Fin n) => traceFunction (orderedProd a I)).subset ?_
  intro t ht
  obtain ⟨I, -, rfl⟩ := (mem_traceCoordinateSet_iff a t).1 ht
  exact ⟨I, rfl⟩

/-- The set `T` of the empty family is empty. -/
theorem traceCoordinateSet_of_isEmpty {ι : Type*} [LinearOrder ι] [IsEmpty ι] (a : ι → G) :
    traceCoordinateSet a = ∅ := by
  ext t
  simp only [traceCoordinateSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨l, hl, -, -⟩
  obtain ⟨x, -⟩ := List.exists_mem_of_ne_nil l hl
  exact isEmptyElim x

/-- The set `T` of a single element is the trace function of that element alone. -/
theorem traceCoordinateSet_fin_one (a : Fin 1 → G) :
    traceCoordinateSet a = {traceFunction (a 0)} := by
  ext t
  rw [mem_traceCoordinateSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨I, hI, rfl⟩
    have h : I = {0} := by
      revert hI
      revert I
      decide
    rw [h, orderedProd_singleton]
  · rintro rfl
    exact ⟨{0}, Finset.singleton_nonempty 0, by rw [orderedProd_singleton]⟩

/-- For two elements, `T` consists of the three functions `t_1`, `t_2` and `t_{12}`. -/
theorem traceCoordinateSet_fin_two (a : Fin 2 → G) :
    traceCoordinateSet a =
      {traceFunction (a 0), traceFunction (a 1), traceFunction (a 0 * a 1)} := by
  ext t
  rw [mem_traceCoordinateSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨I, hI, rfl⟩
    rcases nonempty_finset_fin_two I hI with rfl | rfl | rfl
    · exact Or.inl (by rw [orderedProd_singleton])
    · exact Or.inr (Or.inl (by rw [orderedProd_singleton]))
    · exact Or.inr (Or.inr (by rw [orderedProd_pair]))
  · rintro (rfl | rfl | rfl)
    · exact ⟨{0}, Finset.singleton_nonempty 0, by rw [orderedProd_singleton]⟩
    · exact ⟨{1}, Finset.singleton_nonempty 1, by rw [orderedProd_singleton]⟩
    · exact ⟨{0, 1}, Finset.insert_nonempty 0 {1}, by rw [orderedProd_pair]⟩

/-- The source's case: for the free basis of the free group of rank two, the three members
`t_1`, `t_2`, `t_{12}` of `T` are distinct functions, so `T` has exactly three elements. -/
theorem ncard_traceCoordinateSet_freeGroup_two :
    (traceCoordinateSet (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))).ncard = 3 := by
  obtain ⟨ρ, h0, h1, h01⟩ := exists_character_freeGroup_two_eq 0 1 2
  have e0 : traceFunction (FreeGroup.of (0 : Fin 2)) (characterMapB ρ) = 0 := h0
  have e1 : traceFunction (FreeGroup.of (1 : Fin 2)) (characterMapB ρ) = 1 := h1
  have e01 : traceFunction (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) (characterMapB ρ) = 2 :=
    h01
  rw [traceCoordinateSet_fin_two, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h
    rw [h, e1] at e0
    norm_num at e0
  · intro h
    rw [h, e01] at e0
    norm_num at e0
  · intro h
    rw [h, e01] at e1
    norm_num at e1

/-- For the free basis of the free group of rank two, the trace function of the identity, the
constant `2`, is not a trace coordinate. -/
theorem two_notMem_traceCoordinateSet_freeGroup_two :
    (2 : characterSet (FreeGroup (Fin 2)) → ℂ) ∉
      traceCoordinateSet (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) := by
  obtain ⟨ρ, h0, h1, h01⟩ := exists_character_freeGroup_two_eq 0 0 0
  have e0 : traceFunction (FreeGroup.of (0 : Fin 2)) (characterMapB ρ) = 0 := h0
  have e1 : traceFunction (FreeGroup.of (1 : Fin 2)) (characterMapB ρ) = 0 := h1
  have e01 : traceFunction (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) (characterMapB ρ) = 0 :=
    h01
  rw [traceCoordinateSet_fin_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h | h)
  · rw [← h] at e0
    norm_num at e0
  · rw [← h] at e1
    norm_num at e1
  · rw [← h] at e01
    norm_num at e01

/-- The set `T` is a generating set: if the family generates the group, the trace coordinates
generate the coordinate ring of the set of characters, the algebra generated by all the trace
functions. -/
theorem adjoin_traceCoordinateSet {n : ℕ} (a : Fin n → G)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    Algebra.adjoin ℂ (traceCoordinateSet a) = characterCoordinateRing G := by
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
  · rintro t ⟨l, -, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨P, hP⟩ := exists_mvPolynomial_character_eq a ha g
    have h1 : traceFunction g ∈ Algebra.adjoin ℂ (Set.range fun
        I : {I : Finset (Fin n) // I.Nonempty} => traceFunction (orderedProd a I.1)) := by
      refine (Algebra.mem_adjoin_range_pi_iff _ _).2 ⟨P, fun χ => ?_⟩
      obtain ⟨ρ, rfl⟩ := characterMap_surjective χ
      exact hP ρ
    refine Algebra.adjoin_mono ?_ h1
    rintro _ ⟨I, rfl⟩
    exact (mem_traceCoordinateSet_iff a _).2 ⟨I.1, I.2, rfl⟩

end CharacterVariety.TraceCoordinateSanity
