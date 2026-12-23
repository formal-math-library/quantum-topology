/-
Half turns of the sphere around a point in a wall.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.DefectTQFT.RTDefect.TwoPunctures
import Canon.Lemmas.FurtherTheory.RTDefect.CupDrawing
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Halves

/-!
# Half turns of a wall

If both punctures of the sphere around a point in a wall are drawn in one row, the wall consists of
a piece behind the equator and one in front of it.  A half turn around the axis through the
punctures exchanges the two pieces.

## Main results

* `DefectTQFT.RTDefect.isSymmetry_cup_iff`: the turns of this sphere around its axis.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
open Published3.closedBraidLongitude (strand)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The two punctures are the vertices `0` and `2`. -/
theorem cupMarks_of_ne : ∀ {row : Bool} {q q' : Σ r, Fin (cupMarks row r).length}, q ≠ q' →
    (cupMarks row q.1)[q.2] = 0 ∧ (cupMarks row q'.1)[q'.2] = 2 ∨
      (cupMarks row q.1)[q.2] = 2 ∧ (cupMarks row q'.1)[q'.2] = 0 := by
  decide

/-- The ends of a list without duplicates. -/
theorem head_or_getLast_iff {l : List ℕ} (hn : l.Nodup) {i : ℕ} (h : i < l.length) :
    (l.head? = some l[i] ∨ l.getLast? = some l[i]) ↔ i = 0 ∨ i + 1 = l.length := by
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_eq_some_iff,
    List.getElem?_eq_some_iff]
  constructor
  · rintro (⟨_, e⟩ | ⟨_, e⟩)
    · have := hn.getElem_inj_iff.1 e
      omega
    · have := hn.getElem_inj_iff.1 e
      omega
  · rintro (e | e)
    · exact .inl ⟨by omega, hn.getElem_inj_iff.2 (by omega)⟩
    · exact .inr ⟨by omega, hn.getElem_inj_iff.2 (by omega)⟩

/-- The wall runs from the vertices `4` and `6` to the punctures. -/
theorem eq_of_isWallEdge_cupSphere {w : WallLabel P} {b : Bool} {u v : ℕ}
    (h : IsWallEdge (cupSphere E w b) u v) (hu : u = 4 ∨ u = 6) : v = 0 ∨ v = 2 := by
  obtain ⟨hn, z, hz⟩ := h
  obtain ⟨⟨i, t⟩, hx, e⟩ := Option.map_eq_some_iff.1 hz
  have hi : i = 2 := by
    have := congrArg Sigma.fst e
    exact this
  subst hi
  have hx' := congrArg (Option.map Sigma.fst) hx
  change (cupShade b {u, v}).map Sigma.fst = some 2 at hx'
  have hV := liesIn_octahedron b
  have hm : v ∈ ({u, v} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hv := hV {u, v} (Option.isSome_iff_exists.2 ⟨_, hx⟩) hm
  clear * - hn hx' hv hu
  rcases hu with rfl | rfl
  · revert hn
    revert hx'
    revert hv
    revert v
    revert b
    decide +kernel
  · revert hn
    revert hx'
    revert hv
    revert v
    revert b
    decide +kernel

/-- The pieces of the wall are arcs. -/
theorem isArc_of_isPiece_cupDrawing (w : WallLabel P) (b row : Bool) {l : List ℕ} {p u : ℕ}
    (hl : IsPiece (cupDrawing E w b row).sphere
      {v | ∃ c, v ∈ (cupDrawing E w b row).marks c} l)
    (h : [p, u] <+: l) (hu : u = 4 ∨ u = 6) :
    IsArc (cupDrawing E w b row).sphere {v | ∃ c, v ∈ (cupDrawing E w b row).marks c} l := by
  have k₁ : ∀ row c : Bool, 4 ∉ cupMarks row c ∧ 6 ∉ cupMarks row c := by decide
  have k₂ : ∀ row : Bool, 0 ∈ cupMarks row row ∧ 2 ∈ cupMarks row row := by decide
  have huM : ¬ ∃ c, u ∈ (cupDrawing E w b row).marks c := by
    rintro ⟨c, hc⟩
    rcases hu with rfl | rfl
    · exact (k₁ row c).1 hc
    · exact (k₁ row c).2 hc
  obtain ⟨r, rfl⟩ := h
  replace hl : IsPiece _ _ (p :: u :: r) := hl
  change IsArc _ _ (p :: u :: r)
  obtain ⟨hc, hb, hi⟩ := hl
  obtain _ | ⟨y, r⟩ := r
  · exact (huM ((hi 1 (by simp)).2 (.inr rfl))).elim
  have hy := eq_of_isWallEdge_cupSphere E
    (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hc).2).1 hu
  have hyM : ∃ c, y ∈ (cupDrawing E w b row).marks c := by
    refine ⟨row, ?_⟩
    rcases hy with rfl | rfl
    · exact (k₂ row).1
    · exact (k₂ row).2
  obtain _ | ⟨z, r⟩ := r
  · have hpM : ∃ c, p ∈ (cupDrawing E w b row).marks c := (hi 0 (by simp)).2 (.inl rfl)
    have h₁ : p ≠ u := by
      rintro rfl
      exact huM hpM
    have h₂ : p ≠ y := by
      rintro rfl
      exact hb _ _ (List.infix_refl _)
    have h₃ : u ≠ y := by
      rintro rfl
      exact huM hyM
    have hn : [p, u, y].Nodup := by simp [h₁, h₂, h₃]
    refine ⟨hn, hc, fun v hv => ?_⟩
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hv
    exact (hi i h).trans (head_or_getLast_iff hn h).symm
  · have h₀ : 2 = 0 ∨ 2 + 1 = r.length + 1 + 1 + 1 + 1 :=
      (hi 2 (show 2 < r.length + 1 + 1 + 1 + 1 by omega)).1 hyM
    omega

open FurtherNotions.RTDefect in
/-- The two punctures are joined behind the equator and in front of it. -/
theorem isJoined_cupDrawing (w : WallLabel P) (b row : Bool)
    {q q' : Puncture (cupDrawing E w b row).marks} {m m' : ℤ} :
    IsJoined (cupDrawing E w b row).around (cupDrawing E w b row).sphere q q' m m' ↔
      q ≠ q' ∧ m % 2 = m' % 2 := by
  have hm (m : ℤ) : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hw (q : Puncture (cupDrawing E w b row).marks) (m : ℤ) :
      ((cupDrawing E w b row).around q.1 q.2)[(m % ((cupDrawing E w b row).around q.1
        q.2).length).toNat]? = some (if decide (m % 2 = 0) = row then 4 else 6) := by
    change [if true = row then 4 else 6, if false = row then 4 else 6][(m % 2).toNat]? = _
    obtain h | h := hm m <;> rw [h] <;> rfl
  constructor
  · rintro ⟨l, u, u', hu, hu', hl, h, h'⟩
    obtain rfl := Option.some.inj ((hw q m).symm.trans hu)
    obtain rfl := Option.some.inj ((hw q' m').symm.trans hu')
    have hl := isArc_of_isPiece_cupDrawing E w b row hl h (by split_ifs <;> simp)
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ne_of_ends hl.1 h h' rfl
    · have e := behind_eq_of_isPiece (cupDrawing E w b row) (isArc_iff.1 hl).2 h h'
        (behind := decide (m % 2 = 0)) (behind' := decide (m' % 2 = 0)) (List.mem_singleton.2 rfl)
        (List.mem_singleton.2 rfl)
      have e := decide_eq_decide.1 e
      have := hm m
      have := hm m'
      omega
  · rintro ⟨hq, e⟩
    have hp {l : List ℕ} (hl : IsArc (cupDrawing E w b row).sphere
        {v | ∃ c, v ∈ (cupDrawing E w b row).marks c} l) :
        IsPiece (cupDrawing E w b row).sphere
          {v | ∃ c, v ∈ (cupDrawing E w b row).marks c} l := by
      obtain ⟨hn, hc, hi⟩ := hl
      refine ⟨hc, fun u w h => ?_, fun i h =>
        (hi _ (List.getElem_mem h)).trans (head_or_getLast_iff hn h)⟩
      have := hn.sublist h.sublist
      simp at this
    have hl := isArc_cupSphere E w b row (decide (m % 2 = 0))
    have hw' := hw q' m'
    rw [← e] at hw'
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := cupMarks_of_ne hq
    · exact ⟨_, _, _, hw q m, hw', hp hl, ⟨[2], congrArg (fun v => [v, _, 2]) h⟩,
        ⟨[0], congrArg (fun v => [v, _, 0]) h'⟩⟩
    · exact ⟨_, _, _, hw q m, hw', hp (isArc_reverse hl), ⟨[0], congrArg (fun v => [v, _, 0]) h⟩,
        ⟨[2], congrArg (fun v => [v, _, 2]) h'⟩⟩

/-- The two punctures. -/
theorem cupMarks_cases : ∀ {row : Bool} {q q' : Σ r, Fin (cupMarks row r).length}, q ≠ q' →
    (q.2 : ℕ) = 0 ∧ (q'.2 : ℕ) = 1 ∨ (q.2 : ℕ) = 1 ∧ (q'.2 : ℕ) = 0 := by
  decide

/-- How often the ways to the walls go around the two punctures. -/
theorem ways_eq_iff {row : Bool} {a : (Σ r, Fin (cupMarks row r).length) → ℤ → Multiplicative ℤ}
    (ha : ∀ q m, a q m = Multiplicative.ofAdd (if (q.2 : ℕ) = 0 then -(m / 2) else
      (if m % 2 < 1 then 0 else 1) + m / 2)) {q q' : Σ r, Fin (cupMarks row r).length}
    (hq : q ≠ q') {m m' s s' : ℤ} (h : m % 2 = m' % 2) (h' : (m + s) % 2 = (m' + s') % 2) :
    a q m * a q' (m' + s') = a q' m' * a q (m + s) ↔ s + s' = 0 := by
  rw [ha, ha, ha, ha, ← ofAdd_add, ← ofAdd_add, Multiplicative.ofAdd.injective.eq_iff]
  obtain ⟨e, e'⟩ | ⟨e, e'⟩ := cupMarks_cases hq
  · have e' : (q'.2 : ℕ) ≠ 0 := e' ▸ one_ne_zero
    rw [if_pos e, if_pos e, if_neg e', if_neg e']
    split_ifs <;> omega
  · have e : (q.2 : ℕ) ≠ 0 := e ▸ one_ne_zero
    rw [if_pos e', if_pos e', if_neg e, if_neg e]
    split_ifs <;> omega

/-- **Half turns.**  Where both punctures of a wall are in one row, the sphere can be turned around
the axis through them, by the same number of walls in opposite directions. -/
theorem isSymmetry_cup_iff (w : WallLabel P) (b row : Bool)
    (r : Puncture (cupDrawing E w b row).marks → ℤ) :
    IsSymmetry (cupDrawing E w b row).around (cupDrawing E w b row).back
      (cupDrawing E w b row).sphere (cupDrawing E w b row).strand 1 1 r ↔
      ∀ q q', q ≠ q' → r q + r q' = 0 := by
  let way := way (cupDrawing E w b row).around (cupDrawing E w b row).back
  obtain ⟨a, ha, key⟩ : ∃ a : Puncture (cupDrawing E w b row).marks → ℤ → Multiplicative ℤ,
      (∀ q m, a q m = Multiplicative.ofAdd (if (q.2 : ℕ) = 0 then -(m / 2) else
        (if m % 2 < 1 then 0 else 1) + m / 2)) ∧ ∀ q q' m m',
      (artinRepresentation _ 1 ((way q m)⁻¹ * way q' m'))⁻¹ *
        (strand 1 (place q) * (way q (m + r q))⁻¹ *
          way q' (m' + r q') * (strand 1 (place q'))⁻¹) ∈
        Subgroup.normalClosure {((List.finRange _).map FreeGroup.of).prod} ↔
      a q m * a q' (m' + r q') = a q' m' * a q (m + r q) := by
    cases row
    · refine ⟨fun q m => winding (way q m), fun q m => ?_, fun q q' m m' =>
        mem_normalClosure_one_iff _ _⟩
      obtain ⟨_ | _, i⟩ := q
      · change Fin 2 at i
        match i with
        | 0 => exact (winding_ite (m % 2 < 1) 2 1 (m / 2)).trans (congrArg _ (by simp))
        | 1 => exact (winding_ite (m % 2 < 1) 1 0 (m / 2)).trans (congrArg _ (by simp))
      · exact i.elim0
    · refine ⟨fun q m => winding (way q m), fun q m => ?_, fun q q' m m' =>
        mem_normalClosure_one_iff _ _⟩
      obtain ⟨_ | _, i⟩ := q
      · exact i.elim0
      · change Fin 2 at i
        match i with
        | 0 => exact (winding_ite (m % 2 < 1) 0 0 (-(m / 2))).trans (congrArg _ (by simp))
        | 1 => exact (winding_ite (m % 2 < 1) 1 1 (-(m / 2))).trans (congrArg _ (by simp))
  constructor
  · intro h q q' hq
    obtain ⟨h₁, h₂⟩ := h.2 q q' 0 0 ((isJoined_cupDrawing E w b row).2 ⟨hq, rfl⟩)
    exact (ways_eq_iff ha hq rfl ((isJoined_cupDrawing E w b row).1 h₁).2).1 ((key _ _ _ _).1 h₂)
  · refine fun h => ⟨fun q => ⟨rfl, rfl, ?_⟩, fun q q' m m' hj => ?_⟩
    · exact (congrArg (· (place q)) (map_one (BraidGroup.toPerm _))).symm
    · obtain ⟨hq, e⟩ := (isJoined_cupDrawing E w b row).1 hj
      have e' : (m + r q) % 2 = (m' + r q') % 2 := by
        have := h q q' hq
        omega
      exact ⟨(isJoined_cupDrawing E w b row).2 ⟨hq, e'⟩,
        (key _ _ _ _).2 ((ways_eq_iff ha hq e e').2 (h q q' hq))⟩

end DefectTQFT.RTDefect
