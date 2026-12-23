import Canon.DefectTQFT.Bord.DefectData
import Canon.Lemmas.DefectTQFT.Examples.Discrete

/-!
# One-dimensional defect data with two kinds of points

Lines and points carry one of two labels; either point separates two lines with the first.

* `DefectTQFT.pointData`: these defect data.
-/

noncomputable section

namespace DefectTQFT

open StratifiedComplex Finset

/-- Two labels for points and two for lines. -/
abbrev pointLabels : Fin 2 → Type := fun _ => Bool

/-- The label of the lines. -/
abbrev lineLabel : Σ i, pointLabels i := ⟨1, true⟩

/-- Two points on lines, the first with the sign `ε` and the second with the opposite one. -/
def twoPoints (ε : ℤˣ) : StratifiedComplex pointLabels 1 where
  label s := if s = {0} ∨ s = {1} then some lineLabel else none
  label_empty := by rw [if_neg]; simp
  finite_faces := by
    refine ({{0}, {1}} : Set (Finset ℕ)).toFinite.subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq] at hs
    split_ifs at hs with h
    · exact h
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · rcases h with rfl | rfl <;>
        (obtain rfl := (subset_singleton_iff.1 hts).resolve_left ht.ne_empty; simp)
    · simp at hs
  card_le s x hx := by
    split_ifs at hx with h
    obtain rfl := Option.some_inj.1 hx
    rcases h with rfl | rfl <;> simp
  orient := topOrient (fun s => if s = {0} ∨ s = {1} then some lineLabel else none) 1
    fun s => if s = {0} then ε else -ε
  orient_eq_one := topOrient_eq_one _ _ _

theorem mem_faces_twoPoints {ε : ℤˣ} {s : Finset ℕ} :
    s ∈ (twoPoints ε).faces ↔ s = {0} ∨ s = {1} := by
  simp only [mem_faces, twoPoints]
  split_ifs with h <;> simp [h]

theorem isDiscrete_twoPoints (ε : ℤˣ) : IsDiscrete (twoPoints ε) := fun s hs => by
  rcases mem_faces_twoPoints.1 hs with rfl | rfl <;> rfl

theorem vertices_twoPoints (ε : ℤˣ) : (twoPoints ε).vertices = {0, 1} := by
  ext v
  change {v} ∈ (twoPoints ε).faces ↔ _
  rw [mem_faces_twoPoints]
  simp

theorem label_twoPoints {ε : ℤˣ} {v : ℕ} (hv : v ∈ (twoPoints ε).vertices) :
    (twoPoints ε).label {v} = some lineLabel := by
  rw [vertices_twoPoints] at hv
  rcases hv with rfl | rfl <;> rfl

theorem isTop_twoPoints {ε : ℤˣ} {v : ℕ} (hv : v ∈ (twoPoints ε).vertices) :
    (twoPoints ε).IsTop {v} :=
  ⟨_, label_twoPoints hv, rfl⟩

theorem orient_twoPoints (ε : ℤˣ) :
    (twoPoints ε).orient {0} = ε ∧ (twoPoints ε).orient {1} = -ε := by
  have h : ∀ v ∈ (twoPoints ε).vertices,
      (twoPoints ε).orient {v} = if ({v} : Finset ℕ) = {0} then ε else -ε := fun v hv =>
    if_pos (isTop_twoPoints hv)
  exact ⟨(h 0 (by simp [vertices_twoPoints])).trans (by simp),
    (h 1 (by simp [vertices_twoPoints])).trans (by simp)⟩

theorem reverse_twoPoints (ε : ℤˣ) : (twoPoints ε).reverse = twoPoints (-ε) := by
  refine StratifiedComplex.ext rfl (funext fun s => ?_)
  unfold StratifiedComplex.reverse twoPoints topOrient
  simp only
  split_ifs <;> simp_all

/-- The adjacency: around a point there are two points of opposite sign on lines. -/
def pointAdjacency (i : Fin 1) (_ : pointLabels i.castSucc) (ε : ℤˣ) :
    Class pointLabels (i + 1) :=
  Fin.fin_one_eq_zero i ▸ Class.mk (twoPoints ε)

/-- The vertices and labels of a join of a plain sphere and a complex, for one vertex. -/
theorem label_joinSphere_singleton {n c : ℕ} {L : Fin (n + 1) → Type*} (x : Σ i, L i) (o : ℤˣ)
    (S : StratifiedComplex L (x.1 + 1)) (w : ℕ) :
    (joinSphere c x o S).label {w} =
      if (x.1 : ℕ) + 1 < c then none
      else if w % 2 = 0 then
        if w / 2 < x.1 + 1 - c + 1 ∧ c ≤ x.1 then some x else none
      else S.label {w / 2} := by
  change joinLabel c x S {w} = _
  unfold joinLabel
  rcases Nat.mod_two_eq_zero_or_one w with hw | hw
  · have he : evenPart ({w} : Finset ℕ) = {w / 2} := by simp [evenPart, filter_singleton, hw]
    have hodd : oddPart ({w} : Finset ℕ) = ∅ := by simp [oddPart, filter_singleton, hw]
    have hss : ({w / 2} : Finset ℕ) ⊂ range (x.1 + 1 - c + 1) ↔
        w / 2 < x.1 + 1 - c + 1 ∧ 1 < x.1 + 1 - c + 1 := by
      constructor
      · intro h
        exact ⟨mem_range.1 (h.1 (mem_singleton_self _)), by simpa using card_lt_card h⟩
      · rintro ⟨h, h1⟩
        refine (ssubset_iff_subset_ne).2 ⟨by simpa using h, fun e => ?_⟩
        have := congrArg Finset.card e
        simp at this
        omega
    simp only [he, hodd, hss, hw, singleton_ne_empty, if_pos, false_or]
    by_cases hc : (x.1 : ℕ) + 1 < c
    · simp [hc]
    · by_cases hb : w / 2 < x.1 + 1 - c + 1 ∧ c ≤ x.1
      · rw [if_neg hc, if_pos hb, if_neg]
        rintro (h | h)
        · exact h ⟨hb.1, by omega⟩
        · exact hc h
      · rw [if_neg hc, if_neg hb, if_pos]
        refine Or.inl fun h => hb ⟨h.1, ?_⟩
        omega
  · have he : evenPart ({w} : Finset ℕ) = ∅ := by simp [evenPart, filter_singleton, hw]
    have hodd : oddPart ({w} : Finset ℕ) = {w / 2} := by simp [oddPart, filter_singleton, hw]
    have hss : (∅ : Finset ℕ) ⊂ range (x.1 + 1 - c + 1) :=
      empty_ssubset.2 (nonempty_range_iff.2 (by omega))
    simp [he, hodd, hss, hw]

/-- The signs of a join of a plain sphere and a complex, for one vertex. -/
theorem orient_joinSphere_singleton {n c : ℕ} {L : Fin (n + 1) → Type*} (x : Σ i, L i) (o : ℤˣ)
    (S : StratifiedComplex L (x.1 + 1)) (w : ℕ) (ht : (joinSphere c x o S).IsTop {w}) :
    (joinSphere c x o S).orient {w} =
      if w % 2 = 0 then o * (-1) ^ ((range (x.1 + 1 - c + 1) \ {w / 2}).sum id)
      else o * (-1) ^ ((range (x.1 + 1 - c + 1)).sum id) * -S.orient {w / 2} := by
  refine (if_pos ht).trans ?_
  rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;>
    simp [evenPart, oddPart, filter_singleton, hw, shuffleSign]

/-- The two points are a decorated sphere. -/
theorem isDefectSphere_twoPoints (ε : ℤˣ) :
    IsDefectSphere pointAdjacency (i := 0) (twoPoints ε) := by
  refine ⟨fun v hv => ?_, 1, ?_⟩
  · exact ⟨lineLabel, (twoPoints ε).orient {v}, label_twoPoints hv, le_rfl,
      Or.inl ⟨rfl, fun _ => rfl, equivalent_of_vertices_eq_empty
        (vertices_eq_empty_of_lt _ (by simp)) (vertices_eq_empty_of_lt _ (by simp))⟩⟩
  · let X : Σ i, bulkLabels.{0} 1 i := ⟨Fin.last 1, ⟨⟨⟩, rfl⟩⟩
    let Q := joinSphere (n := 1) 1 X 1 (empty (bulkLabels.{0} 1) 2)
    have hl : ∀ w, Q.label {w} = if w = 0 ∨ w = 2 then some X else none := fun w => by
      refine (label_joinSphere_singleton X 1 _ w).trans ?_
      simp only [X, Fin.val_last, StratifiedComplex.empty]
      split_ifs <;> first | rfl | omega
    have hv : ((twoPoints ε).underlying).vertices = {0, 1} := by
      rw [← vertices_twoPoints ε]
      ext w
      simp [StratifiedComplex.vertices, mem_faces, underlying]
    have hQ : Q.vertices = {0, 2} := by
      ext w
      change (Q.label {w}).isSome = true ↔ _
      rw [hl]
      split_ifs with h <;> simp [h]
    have hPt : ∀ w ∈ (twoPoints ε).vertices,
        (twoPoints ε).underlying.label {w} = some X := fun w hw => by
      show Option.map _ _ = _
      rw [label_twoPoints hw]
      rfl
    have hPo : ∀ w ∈ (twoPoints ε).vertices,
        (twoPoints ε).underlying.orient {w} = (twoPoints ε).orient {w} := fun w hw =>
      if_pos ⟨X, hPt w hw, rfl⟩
    have h0 : (0 : ℕ) ∈ (twoPoints ε).vertices := by simp [vertices_twoPoints]
    have h1 : (1 : ℕ) ∈ (twoPoints ε).vertices := by simp [vertices_twoPoints]
    refine equivalent_pair (isDiscrete_of_le _ (by simp)) (isDiscrete_of_le _ (by simp))
      (a := 0) (b := 1) (a' := 0) (b' := 2) (x := some X) hv hQ zero_ne_one (by decide)
      (hPt 0 h0) (hPt 1 h1) ((hl 0).trans (by simp)) ((hl 2).trans (by simp)) ?_ ?_
    · rw [hPo 0 h0, hPo 1 h1, (orient_twoPoints ε).1, (orient_twoPoints ε).2]
    · show Q.orient {2} = -Q.orient {0}
      rw [orient_joinSphere_singleton X 1 _ 0 ⟨X, (hl 0).trans (by simp), rfl⟩,
        orient_joinSphere_singleton X 1 _ 2 ⟨X, (hl 2).trans (by simp), rfl⟩]
      decide

/-- The defect data of points on lines. -/
def pointData : DefectData 1 where
  Label := pointLabels
  adjacency := pointAdjacency
  adjacency_neg i x := by
    obtain rfl := Fin.fin_one_eq_zero i
    exact congrArg Class.mk (reverse_twoPoints 1).symm
  exists_isDefectSphere i x ε := by
    obtain rfl := Fin.fin_one_eq_zero i
    exact ⟨twoPoints ε, rfl, isDefectSphere_twoPoints ε⟩

end DefectTQFT
