/-
The parts round the first part of a tiling.
-/
import Canon.Lemmas.Diagram.TilingUnions

/-!
# The ring of parts round the first part of a tiling

The rim of the part `0` of a tiling may be read from each of its ends on.  We choose the end for
which the numbers of the arcs that lead out of neighbouring parts are largest, read as digits.  So
cases of a search are pictures of other ones if these numbers are larger from another end on.

## Main definition

* `RefinedNotions.ring`: the numbers.

## Main results

* `RefinedNotions.exists_rim_max`: the choice.
* `RefinedNotions.IsKnown.turnLeaf_eq_false`: a case that does not occur then.
-/

open Diagram

namespace RefinedNotions

open TilingSearch

variable {D : PD} {t : D.Crossing → ℕ} {i : ℕ} {u : List D.Dart} {w : D.Dart → ℕ}
  {V : List (ℕ × List D.Dart)}

/-- The part at the end of a dart. -/
def partAt (t : D.Crossing → ℕ) (d : D.Dart) : Set D.Crossing := t ⁻¹' {t (D.edge d).1}

/-- The numbers of arcs that lead out of two parts that follow each other round the part `0`. -/
noncomputable def ring (t : D.Crossing → ℕ) (u : List D.Dart) : List ℕ :=
  List.zipWith (fun d e => D.numOut (symmDiff (partAt t d) (partAt t e))) u (u.rotate 1)

theorem ring_rotate (r : ℕ) : ring t (u.rotate r) = (ring t u).rotate r := by
  rw [ring, ring, List.zipWith_rotate_distrib _ _ _ _ (List.length_rotate _ _).symm,
    List.rotate_rotate, List.rotate_rotate, Nat.add_comm]

/-- The rim may be read from a dart for which the ring is largest. -/
theorem exists_rim_max {X : Set D.Crossing} (hu : D.IsRim X u) :
    ∃ u', D.IsRim X u' ∧ u'.length = u.length ∧
      ∀ r, weigh ((ring t u').rotate r) ≤ weigh (ring t u') := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ s, weigh ((ring t u).rotate s) ≤ weigh ((ring t u).rotate r) := by
    rcases eq_or_ne (ring t u) [] with h | h
    · exact ⟨0, by simp [h]⟩
    obtain ⟨r, -, hr⟩ := Finset.exists_max_image (Finset.range (ring t u).length)
      (fun r => weigh ((ring t u).rotate r)) ⟨0, by simpa [List.length_pos_iff] using h⟩
    refine ⟨r, fun s => ?_⟩
    rw [← List.rotate_mod]
    exact hr _ (Finset.mem_range.2 (Nat.mod_lt _ (List.length_pos_iff.2 h)))
  refine ⟨u.rotate r, hu.of_isRotated ⟨r, rfl⟩, List.length_rotate _ _, fun s => ?_⟩
  rw [ring_rotate, List.rotate_rotate]
  exact hr _

theorem IsKnown.codeAt_eq (hk : IsKnown D t u w V) (hu : D.IsRim (t ⁻¹' {0}) u)
    (hi : i < u.length) (h : codeAt (V.map fun v => image w v.2) i ≠ 0) :
    t (D.edge u[i]).1 ∈ numbers V ∧
      codeAt (V.map fun v => image w v.2) i = code D w (partAt t u[i]) := by
  obtain ⟨v, hv, hv', hv''⟩ : ∃ v ∈ V, (weights w v.2).sum.testBit (7 * i) = true ∧
      codeAt (V.map fun v => image w v.2) i = (weights w v.2).sum := by
    have h1 : ∀ U : List (ℕ × List D.Dart), codeAt (U.map fun v => image w v.2) i ≠ 0 →
        ∃ v ∈ U, (weights w v.2).sum.testBit (7 * i) = true ∧
          codeAt (U.map fun v => image w v.2) i = (weights w v.2).sum := by
      intro U
      induction U with
      | nil => exact fun h => absurd rfl h
      | cons v U ih =>
        intro h1
        have h2 : codeAt ((v :: U).map fun v => image w v.2) i = (Nat.beq (Nat.land
          (Nat.shiftRight (weights w v.2).sum (Nat.mul 7 i)) 1) 0).rec (weights w v.2).sum
            (codeAt (U.map fun v => image w v.2) i) := rfl
        rw [h2] at h1 ⊢
        cases h3 : Nat.beq (Nat.land (Nat.shiftRight (weights w v.2).sum (Nat.mul 7 i)) 1) 0 <;>
          rw [h3] at h1
        · refine ⟨v, List.mem_cons_self, ?_, rfl⟩
          rw [Nat.testBit, Nat.and_comm]
          exact bne_iff_ne.2 (Nat.ne_of_beq_eq_false h3)
        · obtain ⟨v', h4, h5⟩ := ih h1
          exact ⟨v', List.mem_cons_of_mem _ h4, h5⟩
    exact h1 V h
  have h1 : v.1 ∈ numbers V := List.mem_cons_of_mem _ (List.mem_map_of_mem hv)
  have h2 := outer_subset_seen (D := D) (t := t) (Set.singleton_subset_iff.2 h1)
  have h3 := hk.isNumbering.code_eq_sum h2 (hk.isRim v hv).1.nodup (hk.isRim v hv).1.mem_iff
  rw [← h3, code, testBit_spread] at hv'
  obtain ⟨j, hj, hji⟩ := hv'
  obtain rfl : j = i := by omega
  obtain ⟨d, hd, hdj⟩ := (Set.Finite.mem_toFinset _).1 hj
  have h4 : w u[j] = j := by
    have h5 := List.getElem_map w (l := u) (i := j) (h := by simpa)
    rw [← h5]
    simp [hk.map_eq]
  have h5 := (hu.mem_iff u[j]).1 (List.getElem_mem hi)
  have h5' : t u[j].1 = 0 := h5.1
  have h6 : u[j] ∈ seen D t (numbers V) := ⟨fun h => h5.2 (h.symm.trans h5.1),
    Or.inl (h5'.symm ▸ List.mem_cons_self)⟩
  rcases hk.isNumbering.eq_or_eq _ h6 d (h2 hd) (hdj.trans h4.symm) with rfl | rfl
  · have h7 : t u[j].1 = v.1 := hd.1
    exact absurd (List.mem_map_of_mem hv) (h7 ▸ h5' ▸ (List.nodup_cons.1 hk.nodup).1)
  · have h7 : t (D.edge u[j]).1 = v.1 := hd.1
    rw [hv'', partAt, h7]
    exact ⟨h1, h3.symm⟩

/-- The ring, when all parts round the part `0` are known. -/
theorem IsKnown.ringCode_eq (hk : IsKnown D t u w V) (hV : u.length + 3 * V.length ≤ 126)
    (hu : D.IsRim (t ⁻¹' {0}) u)
    (h : ∀ i < u.length, codeAt (V.map fun v => image w v.2) i ≠ 0) :
    ringCode u.length (V.map fun v => image w v.2) = ring t u := by
  have h1 : (List.range u.length).map (codeAt (V.map fun v => image w v.2)) =
      u.map fun d => code D w (partAt t d) :=
    List.ext_getElem (by simp) fun i hi hi' => by
      rw [List.length_map] at hi'
      simpa using (hk.codeAt_eq hu hi' (h i hi')).2
  have h2 : ∀ d ∈ u, outer D (partAt t d) ⊆ seen D t (numbers V) := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    exact outer_subset_seen (Set.singleton_subset_iff.2 (hk.codeAt_eq hu hi (h i hi)).1)
  rw [ringCode, h1, ← List.map_rotate, List.zipWith_map, ring]
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  rw [List.getElem_zipWith, List.getElem_zipWith]
  rw [List.length_zipWith] at hi
  obtain ⟨hd, he⟩ := lt_min_iff.1 hi
  have hd := h2 _ (List.getElem_mem hd)
  have he := h2 _ (List.mem_rotate.1 (List.getElem_mem he))
  generalize u[i] = d at hd ⊢
  generalize (u.rotate 1)[i] = e at he ⊢
  change (code D w (partAt t d) ^^^ code D w (partAt t e)) % 127 = _
  rcases eq_or_ne (t (D.edge d).1) (t (D.edge e).1) with h4 | h4
  · rw [partAt, partAt, h4, Nat.xor_self, symmDiff_self, Set.bot_eq_empty]
    simp [PD.numOut]
  · have h5 : Disjoint (partAt t d) (partAt t e) :=
      Disjoint.preimage t (Set.disjoint_singleton.2 h4)
    rw [← hk.isNumbering.code_union hd he h5, hk.code_mod_eq hV, h5.symmDiff_eq_sup]
    · rfl
    · exact fun x hx => hx.1.elim (fun h => hd ⟨h, fun h' => hx.2 (Or.inl h')⟩)
        fun h => he ⟨h, fun h' => hx.2 (Or.inr h')⟩

theorem IsKnown.turnLeaf_eq_false (hk : IsKnown D t u w V) (hV : u.length + 3 * V.length ≤ 126)
    (hu : D.IsRim (t ⁻¹' {0}) u) (hu6 : u.length = 6)
    (hr : ∀ r, weigh ((ring t u).rotate r) ≤ weigh (ring t u)) (r : ℕ) :
    turnLeaf (V.map fun v => image w v.2) r = false := by
  by_contra h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (Bool.eq_true_of_not_eq_false h)
  have h3 := hk.ringCode_eq hV hu fun i hi h3 => by
    have h4 := List.all_eq_true.1 h1 i (List.mem_range.2 (hu6 ▸ hi))
    rw [h3] at h4
    exact Bool.false_ne_true h4
  rw [hu6] at h3
  rw [h3] at h2
  exact (Nat.le_of_ble_eq_true h2).not_gt (Nat.lt_succ_of_le (hr r))

end RefinedNotions
