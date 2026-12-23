/-
A cycle of middle gaps among noncrossing chords at blocks of numbered points.
-/
import Canon.Lemmas.Combinatorics.NoncrossingMatching
import Mathlib.Data.Fin.Basic

/-!
# Noncrossing chords between numbered blocks

Points on a circle are joined by noncrossing chords.  Some of them come in blocks, each numbered
`1, …, q` along the circle and with a colour; no chord joins two points of one number and colour.
If every chord between neighbours runs from the end of a block to the beginning of another of the
same colour, then a region beside the chords has on the circle only gaps between two numbers
`i`, `i + 1`, all of one colour.

For the arcs in which a disc meets a punctured disc with `q` holes on parallel copies of one
curve, this is the combinatorial half of the outermost fork proof of the handle addition theorem:
either an outermost arc reduces the holes or there is a Scharlemann cycle.

## Main results

* `NoncrossingMatching.IsNoncrossing.exists_cycle_of_blocks`
-/

open Function

namespace NoncrossingMatching.IsNoncrossing

variable {N : ℕ} [NeZero N] {g : Fin N → Fin N}

/-- Neighbours below the last point have neighbouring values. -/
private theorem val_succ {x y : Fin N} (h : (x : ℕ) < y) :
    ((x + 1 : Fin N) : ℕ) = x + 1 := by
  have hy := y.isLt
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

omit [NeZero N] in
/-- The points inside a chord are matched among themselves. -/
private theorem inside (hg : IsNoncrossing g) {a z : Fin N} (h₁ : a < z) (h₂ : z < g a) :
    a < g z ∧ g z < g a := by
  obtain ⟨hinv, -, hcross⟩ := hg
  have hne₁ : g z ≠ a := fun e => h₂.ne' (by rw [← e, hinv])
  have hne₂ : g z ≠ g a := fun e => h₁.ne' (by rw [← hinv z, e, hinv])
  constructor
  · refine lt_of_le_of_ne (not_lt.1 fun h => hcross (g z) a h ?_ ?_) hne₁.symm <;>
      rw [hinv] <;> assumption
  · exact lt_of_le_of_ne (not_lt.1 fun h => hcross a z h₁ h₂ h) hne₂

variable {D : Type*} {q : ℕ} {pos : Fin N → ℕ} {dir : Fin N → D}

/-- Either there is a cycle of gaps between two consecutive numbers, or the chords over an
interval that they match within itself run between blocks of one colour, and the right ends of
the outer ones are at the number of the last point, the middle one unless there is one chord. -/
private theorem cycle_or_run (hg : IsNoncrossing g) (hq : 2 ≤ q)
    (hnext : ∀ x, 1 ≤ pos x → pos x < q → pos (x + 1) = pos x + 1 ∧ dir (x + 1) = dir x)
    (hprev : ∀ x, 1 < pos (x + 1) → pos (x + 1) ≤ q →
      pos x + 1 = pos (x + 1) ∧ dir x = dir (x + 1))
    (hshort : ∀ x, g x = x + 1 → pos x = q ∧ pos (x + 1) = 1 ∧ dir x = dir (x + 1))
    (hparity : ∀ x, 1 ≤ pos x → pos x ≤ q → pos (g x) = pos x → dir (g x) ≠ dir x) :
    ∀ (k : ℕ) (a b : Fin N), (b : ℕ) = a + k → (∀ z, a ≤ z → z ≤ b → a ≤ g z ∧ g z ≤ b) →
      (∃ (i : ℕ) (d : D) (S : Finset (Fin N)), S.Nonempty ∧ 1 ≤ i ∧ i < q ∧ ∀ z ∈ S,
        pos z = i ∧ pos (z + 1) = i + 1 ∧ dir z = d ∧ g (z + 1) ∈ S) ∨
      ∃ (j : ℕ) (d : D) (S : Finset (Fin N)), 1 ≤ j ∧ 2 * j ≤ q ∧ pos a + j = q + 1 ∧
        pos b = j ∧ dir a = d ∧ dir b = d ∧ g a ∈ S ∧ b ∈ S ∧ ∀ z ∈ S, z ≠ b →
          2 * j = q ∧ pos z = j ∧ pos (z + 1) = j + 1 ∧ dir z = d ∧ g (z + 1) ∈ S := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a b hk hclosed
  obtain ⟨hac, hcb⟩ := hclosed a le_rfl (Fin.le_def.2 (by omega))
  have hac : a < g a := lt_of_le_of_ne hac (hg.2.1 a).symm
  have hacv : (a : ℕ) < g a := hac
  have hcbv : (g a : ℕ) ≤ b := hcb
  set c := g a with hc
  have hga : g c = a := hg.1 a
  have hchord : (∃ (i : ℕ) (d : D) (S : Finset (Fin N)), S.Nonempty ∧ 1 ≤ i ∧ i < q ∧ ∀ z ∈ S,
        pos z = i ∧ pos (z + 1) = i + 1 ∧ dir z = d ∧ g (z + 1) ∈ S) ∨
      ∃ j, 1 ≤ j ∧ 2 * j ≤ q ∧ pos a + j = q + 1 ∧ pos c = j ∧ dir c = dir a := by
    rcases Nat.lt_or_ge (a + 1) c with hlt | hge
    · have ha₁ := val_succ hacv
      obtain ⟨c', hc'⟩ : ∃ c' : Fin N, (c' : ℕ) + 1 = c :=
        ⟨⟨c - 1, by omega⟩, by simp only; omega⟩
      have hcc : c' + 1 = c := Fin.ext (by rw [val_succ (y := c) (by omega), hc'])
      rcases ih (c' - (a + 1 : ℕ)) (by omega) (a + 1) c' (by omega) (fun z h₁ h₂ => by
        have h₁' : ((a + 1 : Fin N) : ℕ) ≤ z := h₁
        have h₂' : (z : ℕ) ≤ c' := h₂
        obtain ⟨i₁, i₂⟩ := hg.inside (a := a) (z := z) (Fin.lt_def.2 (by omega))
          (Fin.lt_def.2 (show (z : ℕ) < c by omega))
        have i₁' : (a : ℕ) < g z := i₁
        have i₂' : (g z : ℕ) < c := i₂
        exact ⟨Fin.le_def.2 (by omega), Fin.le_def.2 (by omega)⟩) with
        hcyc | ⟨j, d, S, hj, hjq, hpa, hpb, hda, hdb, hgS, hbS, hS⟩
      · exact .inl hcyc
      obtain ⟨ea, da⟩ := hprev a (by omega) (by omega)
      obtain ⟨ec, dc⟩ := hnext c' (by omega) (by omega)
      rw [hcc] at ec dc
      have hd : dir c = dir a := by rw [dc, hdb, da, hda]
      by_cases hj' : 2 * (j + 1) ≤ q
      · exact .inr ⟨j + 1, by omega, hj', by omega, by omega, hd⟩
      rcases Nat.lt_or_ge (2 * j) q with hjl | hjg
      · exact absurd hd (hparity a (by omega) (by omega) (by show pos c = pos a; omega))
      refine .inl ⟨j, d, insert a S, Finset.insert_nonempty _ _, hj, by omega, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨by omega, by omega, da.trans hda, Finset.mem_insert_of_mem hgS⟩
      rcases eq_or_ne z c' with rfl | hne
      · exact ⟨hpb, by rw [hcc]; omega, hdb, by rw [hcc, hga]; exact Finset.mem_insert_self _ _⟩
      obtain ⟨-, h₁, h₂, h₃, h₄⟩ := hS z hz hne
      exact ⟨h₁, h₂, h₃, Finset.mem_insert_of_mem h₄⟩
    · have hc₁ : c = a + 1 := Fin.ext (by rw [val_succ hacv]; omega)
      obtain ⟨h₁, h₂, h₃⟩ := hshort a hc₁
      exact .inr ⟨1, le_rfl, hq, by omega, by rw [hc₁]; exact h₂, by rw [hc₁]; exact h₃.symm⟩
  rcases hchord with hcyc | ⟨j, hj, hjq, hpa, hpc, hdc⟩
  · exact .inl hcyc
  rcases eq_or_lt_of_le hcb with hcb' | hcb'
  · refine .inr ⟨j, dir a, {c}, hj, hjq, hpa, ?_, rfl, ?_, ?_, ?_, fun z hz hne => ?_⟩
    · rw [← hcb']; exact hpc
    · rw [← hcb']; exact hdc
    · exact Finset.mem_singleton_self _
    · exact Finset.mem_singleton.2 hcb'.symm
    · exact absurd ((Finset.mem_singleton.1 hz).trans hcb') hne
  have hcbv' : (c : ℕ) < b := hcb'
  have hc₁ := val_succ hcbv'
  rcases ih (b - (c + 1 : ℕ)) (by omega) (c + 1) b (by omega) (fun z h₁ h₂ => by
    have h₁' : ((c + 1 : Fin N) : ℕ) ≤ z := h₁
    obtain ⟨i₁, i₂⟩ := hclosed z (Fin.le_def.2 (by omega)) h₂
    refine ⟨Fin.le_def.2 ?_, i₂⟩
    have i₁' : (a : ℕ) ≤ g z := i₁
    have n₁ : g z ≠ a := fun e => by
      have : z = c := by rw [← hg.1 z, e]
      rw [this] at h₁'; omega
    have n₂ : g z ≠ c := fun e => by
      have : z = a := by rw [← hg.1 z, e, hga]
      rw [this] at h₁'; omega
    by_contra hlt
    have l₁ : a < g z := lt_of_le_of_ne i₁ n₁.symm
    have n₂' := Fin.val_ne_of_ne n₂
    have := (hg.inside l₁ (Fin.lt_def.2 (show (g z : ℕ) < c by omega))).2
    rw [hg.1] at this
    exact absurd (show (z : ℕ) < c from this) (by omega)) with
    hcyc | ⟨j', d, S, hj'', hj'q, hpa', hpb, hda, hdb, hgS, hbS, hS⟩
  · exact .inl hcyc
  obtain ⟨ec, dc⟩ := hnext c (by omega) (by omega)
  obtain rfl : j = j' := by omega
  have hd : dir a = d := by rw [← hdc, ← dc, hda]
  refine .inr ⟨j, d, insert c S, hj, hjq, hpa, hpb, hd, hdb, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem hbS, fun z hz hne => ?_⟩
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact ⟨by omega, hpc, by omega, hdc.trans hd, Finset.mem_insert_of_mem hgS⟩
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hS z hz hne
  exact ⟨h₀, h₁, h₂, h₃, Finset.mem_insert_of_mem h₄⟩

/-- **A cycle of gaps between two consecutive numbers.** Let noncrossing chords join points on a
circle, some of which are numbered `1, …, q` along the circle in blocks of one colour each, so
that a chord never joins points of the same number and colour.  If each chord between neighbours
goes from a number `q` to a number `1` of the same colour, then some orbit of “next point, then
along its chord” runs through gaps from one number to the next, all with one colour. -/
theorem exists_cycle_of_blocks (hg : IsNoncrossing g) (hq : 2 ≤ q)
    (hnext : ∀ x, 1 ≤ pos x → pos x < q → pos (x + 1) = pos x + 1 ∧ dir (x + 1) = dir x)
    (hprev : ∀ x, 1 < pos (x + 1) → pos (x + 1) ≤ q →
      pos x + 1 = pos (x + 1) ∧ dir x = dir (x + 1))
    (hshort : ∀ x, g x = x + 1 → pos x = q ∧ pos (x + 1) = 1 ∧ dir x = dir (x + 1))
    (hparity : ∀ x, 1 ≤ pos x → pos x ≤ q → pos (g x) = pos x → dir (g x) ≠ dir x) :
    ∃ (i : ℕ) (d : D) (z : Fin N), 1 ≤ i ∧ i < q ∧ ∀ n : ℕ,
      pos ((fun x => g (x + 1))^[n] z) = i ∧ pos ((fun x => g (x + 1))^[n] z + 1) = i + 1 ∧
        dir ((fun x => g (x + 1))^[n] z) = d := by
  classical
  have hN : 0 < N := NeZero.pos N
  obtain ⟨b, hb⟩ : ∃ b : Fin N, (b : ℕ) + 1 = N := ⟨⟨N - 1, by omega⟩, by simp only; omega⟩
  obtain ⟨i, d, S, ⟨z, hz⟩, hi, hiq, hS⟩ : ∃ (i : ℕ) (d : D) (S : Finset (Fin N)), S.Nonempty ∧
      1 ≤ i ∧ i < q ∧ ∀ z ∈ S, pos z = i ∧ pos (z + 1) = i + 1 ∧ dir z = d ∧ g (z + 1) ∈ S := by
    rcases cycle_or_run hg hq hnext hprev hshort hparity b 0 b (by simp)
      (fun z _ _ => ⟨Fin.le_def.2 (by simp),
        Fin.le_def.2 (by have := (g z).isLt; omega)⟩) with
      hcyc | ⟨j, d, S, hj, hjq, hpa, hpb, hda, hdb, hgS, hbS, hS⟩
    · exact hcyc
    have hb₁ : b + 1 = 0 := Fin.ext (by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hb, Nat.mod_self]; simp)
    obtain ⟨eb, db⟩ := hnext b (by omega) (by omega)
    rw [hb₁] at eb db
    refine ⟨j, d, S, ⟨b, hbS⟩, hj, by omega, fun z hz => ?_⟩
    rcases eq_or_ne z b with rfl | hne
    · exact ⟨hpb, by rw [hb₁]; exact eb.trans (by omega), hdb, by rw [hb₁]; exact hgS⟩
    · exact (hS z hz hne).2
  refine ⟨i, d, z, hi, hiq, fun n => ?_⟩
  have hmem : (fun x => g (x + 1))^[n] z ∈ S := by
    induction n with
    | zero => exact hz
    | succ n ihn => rw [iterate_succ_apply']; exact (hS _ ihn).2.2.2
  obtain ⟨h₁, h₂, h₃, -⟩ := hS _ hmem
  exact ⟨h₁, h₂, h₃⟩

end NoncrossingMatching.IsNoncrossing
