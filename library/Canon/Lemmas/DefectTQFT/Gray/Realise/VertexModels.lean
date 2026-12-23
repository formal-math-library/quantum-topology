/-
Vertices of decorated surfaces with a coloured circle as link.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleEquivalence
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# Modelled vertices

A vertex of a decorated surface is modelled on defect data read by source, target and folding maps
when its link is a coloured circle with the word of its stratum: none in a region, one surface
met in both directions on a surface, and the folding word at a line.

## Main results

* `DefectTQFT.StratifiedComplex.isModelledAt_of_region`,
  `DefectTQFT.StratifiedComplex.isModelledAt_of_surface`,
  `DefectTQFT.StratifiedComplex.isModelledAt_of_line`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u}

/-- A plain circle in a region is coloured, without surfaces. -/
theorem exists_cyclicOrder_region (src tgt : L 2 → L 3) (u : L 3) :
    ∃ C : CyclicOrder (StratifiedComplex.joinSphere 2 ⟨3, u⟩ 1 (empty L 4)),
      C.IsColoured src tgt ∧ C.word = [] ∧
      (StratifiedComplex.joinSphere 2 ⟨3, u⟩ 1 (empty L 4)).label
        {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, u⟩ := by
  set T := StratifiedComplex.joinSphere 2 ⟨3, u⟩ 1 (empty L 4) with hT
  set f : ℕ → ℕ := fun i => 2 * (i % 3) with hf
  have hmod : ∀ i, i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := fun i => by omega
  have hval : ∀ i, T.label {f i} = some ⟨3, u⟩ ∧ T.label {f i, f (i + 1)} = some ⟨3, u⟩ ∧
      T.orient {f i, f (i + 1)} = if f i < f (i + 1) then 1 else -1 := by
    intro i
    have h1 : (i + 1) % 3 = (i % 3 + 1) % 3 := (Nat.mod_add_mod i 3 1).symm
    rcases hmod i with h | h | h <;>
      simp [hT, hf, h, h1, StratifiedComplex.joinSphere, joinLabel, topOrient, evenPart, oddPart,
        StratifiedComplex.empty, Finset.filter_insert, Finset.filter_singleton,
        Finset.ssubset_iff_subset_ne] <;> decide
  have hsome : ∀ s, (T.label s).isSome ↔ ∃ i < 3, s = {f i} ∨ s = {f i, f (i + 1)} := by
    intro s
    constructor
    · intro h
      simp only [hT, StratifiedComplex.joinSphere, joinLabel, StratifiedComplex.empty] at h
      split_ifs at h with h1 h2
      · simp at h
      · simp only [not_or, not_not] at h1
        have hu := eq_union_parts s
        rw [h2, Finset.image_empty, Finset.union_empty] at hu
        have hne : evenPart s ≠ ∅ := fun h0 => h1.1 (by rw [hu, h0, Finset.image_empty])
        have hcases : ∀ E ∈ (Finset.range 3).powerset, E ≠ ∅ → E ≠ Finset.range 3 →
            ∃ i < 3, E.image (2 * ·) = {2 * (i % 3)} ∨
              E.image (2 * ·) = {2 * (i % 3), 2 * ((i + 1) % 3)} := by decide
        rw [hu]
        exact hcases _ (Finset.mem_powerset.2 h1.2.1.1) hne h1.2.1.ne
      · simp at h
    · rintro ⟨i, -, rfl | rfl⟩
      · rw [(hval i).1]; rfl
      · rw [(hval i).2.1]; rfl
  let C : CyclicOrder T := ⟨3, f, le_rfl, fun i => by simp [hf], fun i hi j hj h => by
    simp only [Set.mem_Iio] at hi hj
    simp only [hf] at h
    omega, hsome, fun i => (hval i).2.2⟩
  refine ⟨C, fun i => .inl ⟨u, (hval _).1, (hval _).2.1, (hval _).2.1⟩, ?_, (hval 2).2.1⟩
  have hwall : ∀ i, C.wall i = none := fun i => by
    simp [C, CyclicOrder.wall, (hval i).1]
  simp [CyclicOrder.word, CyclicOrder.wallsBefore, hwall]

/-- The circle around a point of a surface is coloured, meeting it in both directions. -/
theorem exists_cyclicOrder_surface (src tgt : L 2 → L 3) (y : L 2) :
    ∃ C : CyclicOrder
        (StratifiedComplex.joinSphere 2 ⟨2, y⟩ 1 (twoPointSphere (src y) (tgt y))),
      C.IsColoured src tgt ∧ C.word = [(y, -1), (y, 1)] := by
  set T := StratifiedComplex.joinSphere 2 ⟨2, y⟩ 1 (twoPointSphere (src y) (tgt y)) with hT
  have hval : T.label {0} = some ⟨2, y⟩ ∧ T.label {1} = some ⟨3, src y⟩ ∧
      T.label {2} = some ⟨2, y⟩ ∧ T.label {3} = some ⟨3, tgt y⟩ ∧
      T.label {0, 1} = some ⟨3, src y⟩ ∧ T.label {1, 2} = some ⟨3, src y⟩ ∧
      T.label {2, 3} = some ⟨3, tgt y⟩ ∧ T.label {3, 0} = some ⟨3, tgt y⟩ ∧
      T.orient {0} = -1 ∧ T.orient {2} = 1 ∧ T.orient {0, 1} = 1 ∧ T.orient {1, 2} = 1 ∧
      T.orient {2, 3} = 1 ∧ T.orient {3, 0} = -1 := by
    simp [hT, StratifiedComplex.joinSphere, joinLabel, topOrient, evenPart, oddPart,
      twoPointSphere, shuffleSign, Finset.filter_insert, Finset.filter_singleton,
      Finset.ssubset_iff_subset_ne]
    decide
  obtain ⟨l0, l1, l2, l3, l01, l12, l23, l30, o0, o2, o01, o12, o23, o30⟩ := hval
  set f : ℕ → ℕ := fun i => i % 4 with hf
  have hmod : ∀ i, i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := fun i => by omega
  have hsucc : ∀ i, (i + 1) % 4 = (i % 4 + 1) % 4 := fun i => (Nat.mod_add_mod i 4 1).symm
  have hsome : ∀ s, (T.label s).isSome ↔ ∃ i < 4, s = {f i} ∨ s = {f i, f (i + 1)} := by
    intro s
    constructor
    · intro h
      simp only [hT, StratifiedComplex.joinSphere, joinLabel] at h
      have hu := eq_union_parts s
      have key : ∀ E ∈ (Finset.range 2).powerset, ∀ O ∈ (Finset.range 2).powerset,
          E ≠ Finset.range 2 → O ≠ Finset.range 2 → (E ≠ ∅ ∨ O ≠ ∅) →
          ∃ i < 4, E.image (2 * ·) ∪ O.image (2 * · + 1) = {i % 4} ∨
            E.image (2 * ·) ∪ O.image (2 * · + 1) = {i % 4, (i + 1) % 4} := by decide
      split_ifs at h with h1 h2
      · simp at h
      · simp only [not_or, not_not] at h1
        have hne : evenPart s ≠ ∅ := fun h0 => h1.1 (by rw [hu, h0, h2]; rfl)
        rw [hu]
        exact key _ (Finset.mem_powerset.2 h1.2.1.1) _ (by rw [h2]; decide) h1.2.1.ne
          (by rw [h2]; decide) (.inl hne)
      · simp only [not_or, not_not] at h1
        simp only [twoPointSphere] at h
        have hO : oddPart s = {0} ∨ oddPart s = {1} := by
          by_contra hO
          push Not at hO
          simp [hO.1, hO.2] at h
        rw [hu]
        rcases hO with hO | hO <;>
          exact key _ (Finset.mem_powerset.2 h1.2.1.1) _ (by rw [hO]; decide) h1.2.1.ne
            (by rw [hO]; decide) (.inr h2)
    · rintro ⟨i, -, rfl | rfl⟩ <;> rcases hmod i with h | h | h | h <;>
        simp [hf, h, hsucc i, l0, l1, l2, l3, l01, l12, l23, l30]
  let C : CyclicOrder T := ⟨4, f, by norm_num, fun i => by simp [hf], fun i hi j hj h => by
    simp only [Set.mem_Iio] at hi hj
    simp only [hf] at h
    omega, hsome, fun i => by
      rcases hmod i with h | h | h | h <;> simp [hf, h, hsucc i, o01, o12, o23, o30]⟩
  refine ⟨C, fun i => ?_, ?_⟩
  · have h2 : (i + 2) % 4 = (i % 4 + 2) % 4 := (Nat.mod_add_mod i 4 2).symm
    rcases hmod i with h | h | h | h
    · refine .inl ⟨src y, ?_⟩
      simp [C, hf, h, hsucc i, h2, l1, l01, l12]
    · refine .inr ⟨y, ?_⟩
      simp [C, hf, h, hsucc i, h2, l2, l12, l23, o2]
    · refine .inl ⟨tgt y, ?_⟩
      simp [C, hf, h, hsucc i, h2, l3, l23, l30]
    · refine .inr ⟨y, ?_⟩
      simp [C, hf, h, hsucc i, h2, l0, l30, l01, o0]
  · simp [C, CyclicOrder.word, CyclicOrder.wallsBefore, CyclicOrder.wall, List.range_succ,
      hf, l0, l1, l2, l3, o0, o2]

/-- The join of a point of a line with the circle around it is this circle renamed. -/
theorem joinSphere_line_eq_map (X : L 1) (S : StratifiedComplex L 2) :
    StratifiedComplex.joinSphere 2 ⟨1, X⟩ (-1) S = S.map (2 * · + 1) := by
  have hinj : Set.InjOn (2 * · + 1) S.vertices := fun a _ b _ h => by simpa using h
  have hodd : ∀ O : Finset ℕ, evenPart (O.image (2 * · + 1)) = ∅ ∧
      oddPart (O.image (2 * · + 1)) = O := fun O => by
    constructor
    · simp [evenPart, Finset.filter_image]
    · simp [oddPart, Finset.filter_image, Finset.image_image, Function.comp_def,
        show ∀ a, (2 * a + 1) / 2 = a from fun a => by omega]
  have hlab : ∀ u, (StratifiedComplex.joinSphere 2 ⟨1, X⟩ (-1) S).label u =
      (S.map (2 * · + 1)).label u := by
    intro u
    rcases hmap : (S.map (2 * · + 1)).label u with _ | z
    · rcases hjoin : (StratifiedComplex.joinSphere 2 ⟨1, X⟩ (-1) S).label u with _ | z
      · rfl
      simp only [StratifiedComplex.joinSphere, joinLabel] at hjoin
      split_ifs at hjoin with h1 h2
      · simp only [not_or, not_not] at h1
        have hE : evenPart u = ∅ := Finset.ssubset_singleton_iff.1 h1.2.1
        have hu := eq_union_parts u
        rw [hE, h2] at hu
        exact absurd hu h1.1
      · simp only [not_or, not_not] at h1
        have hE : evenPart u = ∅ := Finset.ssubset_singleton_iff.1 h1.2.1
        have hu : u = (oddPart u).image (2 * · + 1) := by
          simpa [hE] using eq_union_parts u
        rw [hu, label_map_image hinj (subset_vertexFinset
          (mem_faces.2 (Option.isSome_iff_exists.2 ⟨z, hjoin⟩))), hjoin] at hmap
        cases hmap
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map (P := S) (f := (2 * · + 1))
        (mem_faces.2 (Option.isSome_iff_exists.2 ⟨z, hmap⟩))
      rw [label_map_image hinj (subset_vertexFinset ht)] at hmap
      have hne := (nonempty_of_mem_faces ht)
      simp [StratifiedComplex.joinSphere, joinLabel, (hodd t).1, (hodd t).2, hne.ne_empty,
        Finset.image_eq_empty, hmap]
  refine StratifiedComplex.ext (funext hlab) (funext fun u => ?_)
  by_cases htop : (StratifiedComplex.joinSphere 2 ⟨1, X⟩ (-1) S).IsTop u
  · obtain ⟨z, hz, hzc⟩ := htop
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map (P := S) (f := (2 * · + 1))
      (mem_faces.2 (Option.isSome_iff_exists.2 ⟨z, (hlab u).symm.trans hz⟩))
    have hfil : S.vertexFinset.filter (fun a => 2 * a + 1 ∈ t.image (2 * · + 1)) = t :=
      filter_image_of_injOn hinj (subset_vertexFinset ht)
    have hsign : relabelSign (2 * · + 1) t = 1 := by
      rw [relabelSign, Finset.filter_eq_empty_iff.2 fun p _ hp => by omega, Finset.card_empty,
        pow_zero]
    have hne := (nonempty_of_mem_faces ht).ne_empty
    refine (if_pos ⟨z, hz, hzc⟩ : _).trans
      (Eq.trans ?_ (if_pos ⟨z, (hlab _).symm.trans hz, hzc⟩).symm)
    simp only [(hodd t).1, (hodd t).2, hne, if_false, hfil, hsign, mul_one]
    simp [shuffleSign]
  · exact ((StratifiedComplex.joinSphere 2 ⟨1, X⟩ (-1) S).orient_eq_one u fun z hz hzc =>
      htop ⟨z, hz, hzc⟩).trans ((S.map (2 * · + 1)).orient_eq_one u fun z hz hzc =>
        htop ⟨z, (hlab u).trans hz, hzc⟩).symm

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {P : StratifiedComplex D.Label 1}
  {v : ℕ}

/-- A vertex in a region with a plain circle in this region as link is modelled. -/
theorem isModelledAt_of_region {u : D.Label 3} (hv : P.label {v} = some ⟨3, u⟩)
    {C : CyclicOrder (P.link v)} (h : C.IsColoured A.source A.target) (hw : C.word = [])
    (ha : (P.link v).label {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, u⟩) :
    IsModelledAt D.adjacency P v := by
  refine ⟨⟨3, u⟩, 1, hv, by simp, .inl ⟨rfl, fun h => by simp at h, ?_⟩⟩
  obtain ⟨C', hc', hw', ha'⟩ := exists_cyclicOrder_region A.source A.target u
  obtain ⟨a, ha'', -, ⟨ψ⟩⟩ := C'.exists_chart hc'
  obtain rfl : a = u := by
    rw [ha'] at ha''
    simpa using ha''.symm
  exact C.equivalent_of_chart h ψ (by rw [hw, hw']) fun _ => ha

/-- A vertex on a surface whose link meets the surface once in each direction is modelled. -/
theorem isModelledAt_of_surface {y : D.Label 2} {η : ℤˣ} (hv : P.label {v} = some ⟨2, y⟩)
    {C : CyclicOrder (P.link v)} (h : C.IsColoured A.source A.target)
    (hw : C.word ~r [(y, η), (y, -η)]) : IsModelledAt D.adjacency P v := by
  refine ⟨⟨2, y⟩, 1, hv, by simp, .inr ⟨2, y, 1, twoPointSphere (A.source y) (A.target y), rfl,
    (A.adjacency_surface y).symm, fun h => by simp at h, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  obtain ⟨C', hc', hw'⟩ := exists_cyclicOrder_surface A.source A.target y
  obtain ⟨a, -, -, ⟨ψ⟩⟩ := C'.exists_chart hc'
  refine C.equivalent_of_chart h ψ (hw.trans ?_) fun h0 => by simp [hw'] at h0
  rw [hw']
  rcases Int.units_eq_one_or η with rfl | rfl
  · exact ⟨1, rfl⟩
  · rw [neg_neg]

/-- A vertex on a line whose link, seen with the orientation of the line, meets the surfaces of
the folding word is modelled. -/
theorem isModelledAt_of_line {X : D.Label 1} (hv : P.label {v} = some ⟨1, X⟩) {a : D.Label 3}
    {C : CyclicOrder (P.link v)} (h : C.IsColoured A.source A.target)
    (ha : (P.link v).label {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, a⟩)
    (hfold : A.fold X = if C.word = [] then .inl a else .inr
      ↑(if P.orient {v} = 1 then (C.word.map fun p => (p.1, -p.2)).reverse else C.word)) :
    IsModelledAt D.adjacency P v := by
  obtain ⟨S, hS, a', l, hl, ⟨ψ⟩⟩ := A.line_sphere X
  refine ⟨⟨1, X⟩, P.orient {v}, hv, le_rfl, .inr ⟨1, X, 1, S, rfl, hS, fun _ => mul_one _,
    fun _ => rfl, fun h => by simp at h, ?_⟩⟩
  rw [hl] at hfold
  obtain ⟨em, -⟩ := exists_iso_map S (f := (2 * · + 1)) fun a _ b _ h => by simpa using h
  have hmap : Equivalent S (StratifiedComplex.joinSphere 2 ⟨1, X⟩ (-1) S) :=
    (joinSphere_line_eq_map X S).symm ▸ ⟨em⟩
  have key : ∀ {w : List (D.Label 2 × ℤˣ)}, (w = [] ↔ C.word = []) →
      (if l = [] then Sum.inl a' else Sum.inr ↑l : D.Label 3 ⊕ Cycle (D.Label 2 × ℤˣ)) =
        (if C.word = [] then .inl a else .inr ↑w) → w ~r l ∧ (l = [] → a = a') := by
    intro w hw e
    by_cases h1 : l = [] <;> by_cases h2 : C.word = [] <;> simp [h1, h2] at e
    · subst h1
      rw [hw.2 h2]
      exact ⟨List.IsRotated.refl _, fun _ => e.symm⟩
    · exact ⟨e.symm, fun h0 => absurd h0 h1⟩
  rcases Int.units_eq_one_or (P.orient {v}) with ho | ho
  · -- the loop is run through against the orientation of the link
    rw [ho, if_pos rfl] at hfold
    obtain ⟨hr, hal⟩ := key (by simp) hfold
    have he : Equivalent (P.link v).reverse S := by
      refine C.reverse.equivalent_of_chart (C.isColoured_reverse h) ψ
        (by rwa [C.word_reverse]) fun hl0 => ?_
      rw [← hal hl0]
      have hN := C.size_pos
      change (P.link v).label {C.vertex (C.backwards (C.size - 1)),
        C.vertex (C.backwards C.size)} = _
      rw [C.vertex_backwards (show C.size - 1 < C.size by omega), Nat.sub_self,
        C.vertex_eq_iff.2 (show C.backwards C.size % C.size = (C.size - 1) % C.size by
          simp [CyclicOrder.backwards, Nat.mul_succ, Nat.mul_comm (C.size - 1) C.size]),
            Finset.pair_comm,
        show C.vertex 0 = C.vertex C.size by rw [← C.periodic 0, Nat.zero_add]]
      exact ha
    obtain ⟨e⟩ := equivalence_equivalent.trans he hmap
    have e' := e.reverse
    rw [involutive_reverse] at e'
    have hrev := reverse_joinSphere 2 (⟨1, X⟩ : Σ i, D.Label i) (-1) S
    rw [neg_neg] at hrev
    rw [ho]
    exact hrev ▸ ⟨e'⟩
  · rw [ho] at hfold
    simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false] at hfold
    obtain ⟨hr, hal⟩ := key Iff.rfl hfold
    rw [ho]
    exact equivalence_equivalent.trans
      (C.equivalent_of_chart h ψ hr fun hl0 => by rw [← hal hl0]; exact ha) hmap

end DefectTQFT.StratifiedComplex

end
