/-
Every Gauss code on one circle is the Gauss word of a list of contacts.
-/
import Canon.Lemmas.Braid.MarkedWord.GaussCode

/-!
# Contacts for a Gauss code

Give every place of a Gauss code on one circle a slot, let the slots follow each other in a
cycle, and join the two slots of every chord by a contact: the Gauss word of this list of
contacts is the code.
-/

namespace Braid

namespace MarkedWord

/-- A letter that occurs exactly twice in a list occurs at exactly two places. -/
theorem exists_places_of_count_eq_two {L : List ℕ} {x : ℕ} (hx : L.count x = 2) :
    ∃ a b : Fin L.length, a ≠ b ∧ ∀ t : Fin L.length, L[t] = x ↔ t = a ∨ t = b := by
  have hlen : ((List.finRange L.length).filter fun t => L[t] = x).length = 2 := by
    rw [← List.countP_eq_length_filter]
    have h1 : L.count x = ((List.finRange L.length).map L.get).count x := by
      rw [List.map_get_finRange]
    rw [← hx, h1, List.count, List.countP_map]
    refine List.countP_congr fun t _ => ?_
    simp
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hlen
  have hnd : ([a, b] : List (Fin L.length)).Nodup :=
    hab ▸ (List.nodup_finRange _).filter _
  refine ⟨a, b, by simpa using hnd, fun t => ?_⟩
  have h2 : t ∈ ((List.finRange L.length).filter fun t => L[t] = x) ↔ L[t] = x := by simp
  rw [← h2, hab]
  simp

/-- The powers of the cyclic rotation move the slot `0` to the slot `τ`. -/
theorem finRotate_succ_pow_apply_zero (N τ : ℕ) (hτ : τ < N + 1) :
    ((finRotate (N + 1)) ^ τ) 0 = ⟨τ, hτ⟩ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), finRotate_of_lt (by omega)]

/-- **Contacts for a Gauss code.** Every Gauss code `L` of order `d` on one circle is, up to the
names of the chords, the Gauss word of a valid list of contacts. -/
theorem exists_data_of_code {d : ℕ} (L : List ℕ)
    (h : ChordDiagram.IsCode fun _ : Fin 1 => L) (hd : L.length / 2 = d) :
    ∃ (n : ℕ) (cs : List (Fin d × Fin n × Fin n)) (p : Equiv.Perm (Fin n)) (x₀ : Fin n)
      (ν : Fin d → ℕ), Function.Injective ν ∧ (⟨cs, p⟩ : Data n d).Valid x₀ ∧
        ((⟨cs, p⟩ : Data n d).gauss x₀).map ν = L := by
  -- every letter occurs twice, so there are `d` letters
  have hcount : ∀ x ∈ L, L.count x = 2 := by
    intro x hx
    simpa using h 0 x hx
  have hlen : L.length = 2 * L.dedup.length := by
    rw [← List.sum_map_count_dedup_eq_length L]
    have e : L.dedup.map (fun x => L.count x) = L.dedup.map fun _ => 2 :=
      List.map_congr_left fun x hx => hcount x (List.mem_dedup.1 hx)
    rw [e]
    simp [mul_comm]
  have hD : L.dedup.length = d := by omega
  subst hD
  -- the names of the chords, their two places, and the chord of a place
  let ν : Fin L.dedup.length → ℕ := L.dedup.get
  have hν : Function.Injective ν := List.nodup_iff_injective_get.1 (List.nodup_dedup L)
  have hplaces : ∀ j : Fin L.dedup.length, ∃ a b : Fin L.length,
      a ≠ b ∧ ∀ t : Fin L.length, L[t] = ν j ↔ t = a ∨ t = b := fun j =>
    exists_places_of_count_eq_two (hcount _ (List.mem_dedup.1 (List.get_mem _ j)))
  choose a b hab hpl using hplaces
  have hmark : ∀ t : Fin L.length, ∃ j : Fin L.dedup.length, ν j = L[t] := fun t =>
    List.mem_iff_get.1 (List.mem_dedup.2 (List.getElem_mem t.isLt))
  choose J hJ using hmark
  -- the contacts
  let F : Fin L.dedup.length → Fin L.dedup.length × Fin (L.length + 1) × Fin (L.length + 1) :=
    fun j => (j, (a j).castSucc, (b j).castSucc)
  refine ⟨L.length + 1, (List.finRange L.dedup.length).map F, finRotate (L.length + 1), 0, ν, hν,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    exact fun e => hab j (Fin.castSucc_injective _ e)
  · intro j
    show (((List.finRange L.dedup.length).map F).map Prod.fst).count j = 1
    rw [List.map_map]
    have e : (Prod.fst ∘ F) = id := rfl
    rw [e, List.map_id]
    exact List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange j)
  · intro s
    refine ⟨(s.val : ℤ), ?_⟩
    rw [zpow_natCast, finRotate_succ_pow_apply_zero _ _ s.isLt]
  · show ((List.range (L.length + 1)).flatMap fun τ =>
      Data.turnMarks ((List.finRange L.dedup.length).map F)
        ((finRotate (L.length + 1) ^ τ) 0)).map ν = L
    -- the turn of a place meets the chord of the place only
    have hturn : ∀ t : Fin L.length,
        Data.turnMarks ((List.finRange L.dedup.length).map F) t.castSucc = [J t] := by
      intro t
      unfold Data.turnMarks
      rw [List.filter_map, List.map_map]
      have hfil : (List.finRange L.dedup.length).filter
          ((fun c : Fin L.dedup.length × Fin (L.length + 1) × Fin (L.length + 1) =>
            decide (c.2.1 = t.castSucc ∨ c.2.2 = t.castSucc)) ∘ F) = [J t] := by
        have e : ∀ j ∈ List.finRange L.dedup.length,
            ((fun c : Fin L.dedup.length × Fin (L.length + 1) × Fin (L.length + 1) =>
              decide (c.2.1 = t.castSucc ∨ c.2.2 = t.castSucc)) ∘ F) j = decide (j = J t) := by
          intro j _
          have h1 : ((a j).castSucc = t.castSucc ∨ (b j).castSucc = t.castSucc) ↔ j = J t := by
            rw [Fin.castSucc_inj, Fin.castSucc_inj]
            constructor
            · intro h2
              have h3 : L[t] = ν j := (hpl j t).2 (h2.imp Eq.symm Eq.symm)
              exact hν (h3.symm.trans (hJ t).symm)
            · rintro rfl
              exact ((hpl (J t) t).1 (hJ t).symm).imp Eq.symm Eq.symm
          simp only [Function.comp_apply, F]
          exact decide_eq_decide.2 h1
        rw [List.filter_congr e, List.filter_eq,
          List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)]
        rfl
      rw [hfil]
      rfl
    -- the last slot has no contact
    have hlast : Data.turnMarks ((List.finRange L.dedup.length).map F) (Fin.last L.length) =
        [] := by
      unfold Data.turnMarks
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro c hc
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
      simp [F, Fin.castSucc_ne_last]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      finRotate_succ_pow_apply_zero _ _ (Nat.lt_succ_self _)]
    have e1 : (⟨L.length, Nat.lt_succ_self _⟩ : Fin (L.length + 1)) = Fin.last L.length := rfl
    rw [e1, hlast, List.append_nil, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    have e2 : (List.finRange L.length).flatMap (fun t : Fin L.length =>
        Data.turnMarks ((List.finRange L.dedup.length).map F)
          ((finRotate (L.length + 1) ^ (t : ℕ)) 0)) =
        (List.finRange L.length).flatMap fun t => [J t] := by
      refine List.flatMap_congr fun t _ => ?_
      rw [finRotate_succ_pow_apply_zero _ _ (by omega)]
      exact hturn t
    rw [e2, List.map_flatMap]
    have e3 : (List.finRange L.length).flatMap (fun t => List.map ν [J t]) =
        (List.finRange L.length).map L.get := by
      rw [← List.flatMap_singleton' ((List.finRange L.length).map L.get), List.flatMap_map]
      refine List.flatMap_congr fun t _ => ?_
      simp [hJ t]
    rw [e3, List.map_get_finRange]

end MarkedWord

end Braid
