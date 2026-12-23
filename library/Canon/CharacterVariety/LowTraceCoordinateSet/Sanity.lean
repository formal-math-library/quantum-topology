import Canon.CharacterVariety.LowTraceCoordinateSet
import Canon.CharacterVariety.TraceCoordinateSet.Sanity
import Canon.Lemmas.CharacterVariety.SignFamily
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tests for the trace coordinates of low length

The set `T₀` is a subset of the set `T` of all trace coordinates; it contains the trace
functions of the members of the family and of the products of two and of three members in
increasing order of the index, and its members are exactly these.  It is empty for the empty
family and all of `T` for at most three elements.  For four elements it is a proper subset:
for a family of four central elements of `SL₂(ℂ)⁴` the coordinate `t_{1234}` is in `T` and not
in `T₀`.  For the free basis of a free group, the source's case, trace coordinates with
distinct subscripts are distinct functions, so `T₀` has one member for each set of one, two or
three basis elements, and in rank four `t_{1234}` is not in `T₀`.
-/

namespace CharacterVariety.LowTraceCoordinateSanity

open TraceCoordinateSanity

variable {G : Type*} [Group G]

/-- The set `T₀` is a subset of the set `T` of all trace coordinates. -/
theorem lowTraceCoordinateSet_subset {ι : Type*} [LinearOrder ι] (a : ι → G) :
    lowTraceCoordinateSet a ⊆ traceCoordinateSet a := by
  rintro t ⟨l, hl, hp, -, rfl⟩
  exact ⟨l, hl, hp, rfl⟩

/-- A trace coordinate is in `T₀` exactly when it is in `T` with a subscript of length at most
three. -/
theorem mem_lowTraceCoordinateSet_iff {ι : Type*} [LinearOrder ι] (a : ι → G)
    (t : characterSet G → ℂ) :
    t ∈ lowTraceCoordinateSet a ↔
      ∃ l : List ι, (l ≠ [] ∧ l.Pairwise (· < ·) ∧ t = traceCoordinate a l) ∧ l.length ≤ 3 := by
  constructor
  · rintro ⟨l, hl, hp, h3, rfl⟩
    exact ⟨l, ⟨hl, hp, rfl⟩, h3⟩
  · rintro ⟨l, ⟨hl, hp, rfl⟩, h3⟩
    exact ⟨l, hl, hp, h3, rfl⟩

/-- The trace function of each member of the family is in `T₀`. -/
theorem traceFunction_mem {ι : Type*} [LinearOrder ι] (a : ι → G) (i : ι) :
    traceFunction (a i) ∈ lowTraceCoordinateSet a :=
  ⟨[i], by simp, by simp, by simp, (traceCoordinate_singleton a i).symm⟩

/-- The trace function of the product of two members, in increasing order of the indices, is
in `T₀`. -/
theorem traceFunction_mul_mem {ι : Type*} [LinearOrder ι] (a : ι → G) {i j : ι} (h : i < j) :
    traceFunction (a i * a j) ∈ lowTraceCoordinateSet a :=
  ⟨[i, j], by simp, by simp [h], by simp, (traceCoordinate_pair a i j).symm⟩

/-- The trace function of the product of three members, in increasing order of the indices,
is in `T₀`. -/
theorem traceFunction_mul_mul_mem {ι : Type*} [LinearOrder ι] (a : ι → G) {i j k : ι}
    (hij : i < j) (hjk : j < k) :
    traceFunction (a i * a j * a k) ∈ lowTraceCoordinateSet a :=
  ⟨[i, j, k], by simp, by simp [hij, hjk, hij.trans hjk], by simp,
    (traceCoordinate_triple a i j k).symm⟩

/-- The members of `T₀` are exactly the trace functions of a member of the family, of a product
of two members and of a product of three members, in increasing order of the indices. -/
theorem mem_lowTraceCoordinateSet_iff_exists {ι : Type*} [LinearOrder ι] (a : ι → G)
    (t : characterSet G → ℂ) :
    t ∈ lowTraceCoordinateSet a ↔
      (∃ i, t = traceFunction (a i)) ∨ (∃ i j, i < j ∧ t = traceFunction (a i * a j)) ∨
        ∃ i j k, i < j ∧ j < k ∧ t = traceFunction (a i * a j * a k) := by
  constructor
  · rintro ⟨l, hl, hp, h3, rfl⟩
    rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨m, l⟩⟩⟩⟩
    · exact absurd rfl hl
    · exact Or.inl ⟨i, traceCoordinate_singleton a i⟩
    · refine Or.inr (Or.inl ⟨i, j, ?_, traceCoordinate_pair a i j⟩)
      simpa using hp
    · refine Or.inr (Or.inr ⟨i, j, k, ?_, ?_, traceCoordinate_triple a i j k⟩)
      · simp only [List.pairwise_cons, List.mem_cons] at hp
        exact hp.1 j (Or.inl rfl)
      · simp only [List.pairwise_cons, List.mem_cons] at hp
        exact hp.2.1 k (Or.inl rfl)
    · simp only [List.length_cons] at h3
      omega
  · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, k, hij, hjk, rfl⟩)
    · exact traceFunction_mem a i
    · exact traceFunction_mul_mem a h
    · exact traceFunction_mul_mul_mem a hij hjk

/-- The set `T₀` of the empty family is empty. -/
theorem lowTraceCoordinateSet_of_isEmpty {ι : Type*} [LinearOrder ι] [IsEmpty ι] (a : ι → G) :
    lowTraceCoordinateSet a = ∅ :=
  Set.eq_empty_of_subset_empty
    ((lowTraceCoordinateSet_subset a).trans (traceCoordinateSet_of_isEmpty a).subset)

/-- For three elements, every trace coordinate has low length: `T₀ = T`. -/
theorem lowTraceCoordinateSet_fin_three (a : Fin 3 → G) :
    lowTraceCoordinateSet a = traceCoordinateSet a := by
  refine Set.Subset.antisymm (lowTraceCoordinateSet_subset a) ?_
  rintro t ⟨l, hl, hp, rfl⟩
  refine ⟨l, hl, hp, ?_, rfl⟩
  have h := List.Nodup.length_le_card (hp.imp ne_of_lt)
  simpa using h

/-- For four elements `T₀` is a proper subset of `T`: for the family of the four elements of
`SL₂(ℂ)⁴` that are `-1` in one coordinate and `1` in the others, the coordinate `t_{1234}` is
in `T` and not in `T₀`. -/
theorem traceCoordinate_four_notMem :
    traceCoordinate (signFamily : Fin 4 → Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℂ)
        [0, 1, 2, 3] ∈ traceCoordinateSet (signFamily : Fin 4 → _) ∧
      traceCoordinate (signFamily : Fin 4 → Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℂ)
        [0, 1, 2, 3] ∉ lowTraceCoordinateSet (signFamily : Fin 4 → _) := by
  refine ⟨⟨[0, 1, 2, 3], by simp, by decide, rfl⟩, ?_⟩
  rintro ⟨l, -, hp, h3, ht⟩
  have hnd : l.Nodup := hp.imp ne_of_lt
  have key : ∀ j : Fin 4, j ∈ l := by
    intro j
    have h1 := congrFun ht (characterMapB (Pi.evalMonoidHom _ j))
    have h2 : traceCoordinate (signFamily : Fin 4 → _) [0, 1, 2, 3]
        (characterMapB (Pi.evalMonoidHom (fun _ : Fin 4 => Matrix.SpecialLinearGroup (Fin 2) ℂ)
          j)) = -2 := by
      show Matrix.trace (([0, 1, 2, 3].map signFamily).prod j).1 = -2
      rw [trace_prod_map_signFamily_apply j (by decide), if_pos (by fin_cases j <;> simp)]
    have h3 : traceCoordinate (signFamily : Fin 4 → _) l
        (characterMapB (Pi.evalMonoidHom (fun _ : Fin 4 => Matrix.SpecialLinearGroup (Fin 2) ℂ)
          j)) = if j ∈ l then -2 else 2 :=
      trace_prod_map_signFamily_apply j hnd
    rw [h2, h3] at h1
    by_contra hj
    rw [if_neg hj] at h1
    norm_num at h1
  have h4 : (Finset.univ : Finset (Fin 4)) ⊆ l.toFinset := fun j _ => List.mem_toFinset.2 (key j)
  have h5 := Finset.card_le_card h4
  rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at h5
  omega

/-! ### The free basis of a free group -/

/-- The value of the trace coordinate `t_l` of the free basis of a free group, for a list `l`
of distinct indices, at the character of the representation that sends the `j`-th basis element
to `-1` and the others to `1`: it is `-2` if `j` is in `l` and `2` otherwise. -/
theorem traceCoordinate_freeGroup_apply {ι : Type*} [DecidableEq ι] (j : ι) {l : List ι}
    (hl : l.Nodup) :
    traceCoordinate (FreeGroup.of : ι → FreeGroup ι) l
        (characterMapB ((Pi.evalMonoidHom (fun _ : ι => Matrix.SpecialLinearGroup (Fin 2) ℂ)
          j).comp (FreeGroup.lift signFamily))) = if j ∈ l then -2 else 2 := by
  show Matrix.trace ((FreeGroup.lift signFamily (l.map FreeGroup.of).prod) j).1 = _
  rw [map_list_prod, List.map_map]
  have h : (⇑(FreeGroup.lift (signFamily (ι := ι))) ∘ FreeGroup.of) = signFamily := by
    funext i
    simp
  rw [h]
  exact trace_prod_map_signFamily_apply j hl

/-- For the free basis of a free group, the source's case, the trace coordinates with distinct
subscripts are distinct functions: the subscript `i₁ < ⋯ < i_m` is determined by the function
`t_{i₁ … i_m}`.  So `T₀` has one member for each set of one, two or three basis elements. -/
theorem traceCoordinate_freeGroup_injective {ι : Type*} [LinearOrder ι] {l l' : List ι}
    (hl : l.Pairwise (· < ·)) (hl' : l'.Pairwise (· < ·))
    (h : traceCoordinate (FreeGroup.of : ι → FreeGroup ι) l = traceCoordinate FreeGroup.of l') :
    l = l' := by
  have hnd : l.Nodup := hl.imp ne_of_lt
  have hnd' : l'.Nodup := hl'.imp ne_of_lt
  have hmem : ∀ j, j ∈ l ↔ j ∈ l' := by
    intro j
    have h1 := congrFun h (characterMapB ((Pi.evalMonoidHom
      (fun _ : ι => Matrix.SpecialLinearGroup (Fin 2) ℂ) j).comp (FreeGroup.lift signFamily)))
    rw [traceCoordinate_freeGroup_apply j hnd, traceCoordinate_freeGroup_apply j hnd'] at h1
    by_cases hj : j ∈ l <;> by_cases hj' : j ∈ l' <;> simp [hj, hj'] at h1 ⊢ <;> norm_num at h1
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (lt_asymm hba))
    hl hl' ((List.perm_ext_iff_of_nodup hnd hnd').2 hmem)

/-- For the free basis of the free group of rank four, the coordinate `t_{1234}` is in `T` and
not in `T₀`. -/
theorem traceCoordinate_freeGroup_four_notMem :
    traceCoordinate (FreeGroup.of : Fin 4 → FreeGroup (Fin 4)) [0, 1, 2, 3] ∈
        traceCoordinateSet (FreeGroup.of : Fin 4 → FreeGroup (Fin 4)) ∧
      traceCoordinate (FreeGroup.of : Fin 4 → FreeGroup (Fin 4)) [0, 1, 2, 3] ∉
        lowTraceCoordinateSet (FreeGroup.of : Fin 4 → FreeGroup (Fin 4)) := by
  refine ⟨⟨[0, 1, 2, 3], by simp, by decide, rfl⟩, ?_⟩
  rintro ⟨l, -, hp, h3, ht⟩
  have h := traceCoordinate_freeGroup_injective (by decide) hp ht
  rw [← h] at h3
  simp at h3

end CharacterVariety.LowTraceCoordinateSanity
