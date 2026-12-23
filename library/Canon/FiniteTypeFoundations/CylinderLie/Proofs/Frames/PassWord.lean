/-
A word passes the clasps round it.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.ClaspWords

/-!
# A word among clasps

A word on some strands passes every clasp of strands outside them: a clasp on one side lies apart,
and a clasp across them carries its first strand over them.

## Main definitions

* `FiniteTypeFoundations.raisePair`: the numbers of strands after `d` more at the position `N`.

## Main results

* `FiniteTypeFoundations.wordEq_claspsWord_pass`.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open Kontsevich.Plat (WordEq)

noncomputable section

namespace FiniteTypeFoundations

/-- A pair of strands with those from `N` on moved `d` places to the right. -/
def raisePair (N d : ℕ) (pq : ℕ × ℕ) : ℕ × ℕ :=
  (if pq.1 < N then pq.1 else pq.1 + d, if pq.2 < N then pq.2 else pq.2 + d)

theorem lt_of_mem_map_raisePair {N d n : ℕ} {ps : List (ℕ × ℕ)}
    (h : ∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < n) :
    ∀ pq ∈ ps.map (raisePair N d), pq.1 < pq.2 ∧ pq.2 < n + d := by
  intro x hx
  obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hx
  have := h pq hpq
  simp only [raisePair]
  split_ifs <;> omega

variable {w w' : List Bool} {W : List (Slab RibbonCat.sig)}

/-- One clasp passes a word. -/
private theorem wordEq_clasp_pass_one (hW : IsPath w W w') (l m : List Bool) {p q : ℕ}
    (hpq : p < q) (hq : q < l.length + m.length) :
    WordEq (l ++ w ++ m) (l ++ w' ++ m)
      (crossingSlabs (claspsWord [raisePair l.length w.length (p, q)]) (l ++ w ++ m) ++
        (W.map (Slab.addRight m)).map (Slab.addLeft l))
      ((W.map (Slab.addRight m)).map (Slab.addLeft l) ++
        crossingSlabs (claspsWord [raisePair l.length w'.length (p, q)]) (l ++ w' ++ m)) := by
  have hW' : IsPath (l ++ w) (W.map (Slab.addLeft l)) (l ++ w') :=
    hW.addLeft (S := RibbonCat.sig) l
  have hc : ∀ r : ℕ × ℕ, claspsWord [r] = claspAt r.1 r.2 := fun r => by simp [claspsWord]
  rcases lt_or_ge q l.length with h₁ | h₁
  · -- on the left
    have hb : ∀ r ∈ [(p, q)], r.1 < r.2 ∧ r.2 < l.length := by simp; omega
    have e : ∀ u : List Bool, raisePair l.length u.length (p, q) = (p, q) ∧
        crossingSlabs (claspsWord [(p, q)]) (l ++ u ++ m) =
          (crossingSlabs (claspsWord [(p, q)]) l).map (Slab.addRight (u ++ m)) := fun u => by
      refine ⟨by simp [raisePair, h₁, show p < l.length by omega], ?_⟩
      rw [List.append_assoc, (crossingSlabs_append_right (u ++ m) _ _
        (claspsWord_pure l _ hb).2).1]
    rw [(e w).1, (e w').1, (e w).2, (e w').2]
    simpa [List.append_assoc] using
      WordEq.exchange (isPath_claspsWord hb) (hW.addRight (S := RibbonCat.sig) m)
  rcases lt_or_ge p l.length with h₂ | h₂
  · -- across
    obtain ⟨L, b, a, rfl, hL⟩ : ∃ L b a, l = L ++ b :: a ∧ L.length = p :=
      ⟨l.take p, l[p], l.drop (p + 1),
        by rw [List.getElem_cons_drop, List.take_append_drop], by simp; omega⟩
    set k := q - (L ++ b :: a).length with hk
    have hkm : k < m.length := by omega
    obtain ⟨m₁, c, R, rfl, hm⟩ : ∃ m₁ c R, m = m₁ ++ c :: R ∧ m₁.length = k :=
      ⟨m.take k, m[k], m.drop (k + 1),
        by rw [List.getElem_cons_drop, List.take_append_drop], by simp; omega⟩
    have hmid : IsPath (a ++ w ++ m₁) ((W.map (Slab.addLeft a)).map (Slab.addRight m₁))
        (a ++ w' ++ m₁) :=
      (hW.addLeft (S := RibbonCat.sig) a).addRight (S := RibbonCat.sig) m₁
    have e : ∀ u : List Bool, raisePair (L ++ b :: a).length u.length (p, q) =
        (p, q + u.length) := fun u => by
      simp only [raisePair]
      rw [if_pos h₂, if_neg (not_lt.2 h₁)]
    have h := wordEq_claspAt_pass b c hmid L R (p := p) (q := q + w.length)
      (q' := q + w'.length) hL.symm (by simp at hk h₁ ⊢; omega) (by simp at hk h₁ ⊢; omega)
    rw [e w, e w', hc, hc]
    simpa [List.append_assoc, List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]
      using h
  · -- on the right
    have hb : ∀ r ∈ [(p - l.length, q - l.length)], r.1 < r.2 ∧ r.2 < m.length := by
      simp; omega
    have e : ∀ u : List Bool,
        crossingSlabs (claspsWord [raisePair l.length u.length (p, q)]) (l ++ u ++ m) =
          (crossingSlabs (claspsWord [(p - l.length, q - l.length)]) m).map
            (Slab.addLeft (l ++ u)) := fun u => by
      rw [← crossingSlabs_append_left (l ++ u) _ _ (claspsWord_pure m _ hb).2,
        shiftBy_claspsWord _ _ fun x hx => (hb x hx).1]
      simp only [raisePair, List.map_cons, List.map_nil, List.length_append]
      rw [if_neg (not_lt.2 h₂), if_neg (not_lt.2 h₁)]
      congr 3
      ext <;> simp <;> omega
    rw [e w, e w']
    have h := (WordEq.exchange hW' (isPath_claspsWord hb)).symm
    have comm : (W.map (Slab.addRight m)).map (Slab.addLeft l) =
        (W.map (Slab.addLeft l)).map (Slab.addRight m) := by
      simp [List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]
    rw [comm]
    exact h

/-- **A word passes clasps of strands outside it.** -/
theorem wordEq_claspsWord_pass (hW : IsPath w W w') (l m : List Bool) :
    ∀ ps : List (ℕ × ℕ), (∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < l.length + m.length) →
      WordEq (l ++ w ++ m) (l ++ w' ++ m)
        (crossingSlabs (claspsWord (ps.map (raisePair l.length w.length))) (l ++ w ++ m) ++
          (W.map (Slab.addRight m)).map (Slab.addLeft l))
        ((W.map (Slab.addRight m)).map (Slab.addLeft l) ++
          crossingSlabs (claspsWord (ps.map (raisePair l.length w'.length))) (l ++ w' ++ m))
  | [], _ => by
    have p : IsPath (l ++ w ++ m) ((W.map (Slab.addRight m)).map (Slab.addLeft l))
        (l ++ w' ++ m) := by
      simpa using (hW.addRight (S := RibbonCat.sig) m).addLeft (S := RibbonCat.sig) l
    simpa [claspsWord, crossingSlabs] using WordEq.refl p
  | (p, q) :: ps, h => by
    obtain ⟨hpq, hq⟩ := h (p, q) List.mem_cons_self
    have h₁ := wordEq_clasp_pass_one hW l m hpq hq
    have h₂ := wordEq_claspsWord_pass hW l m ps fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb : ∀ u : List Bool, ∀ r ∈ [raisePair l.length u.length (p, q)],
        r.1 < r.2 ∧ r.2 < (l ++ u ++ m).length := fun u r hr => by
      have := lt_of_mem_map_raisePair (N := l.length) (d := u.length) (ps := [(p, q)])
        (n := l.length + m.length) (by simpa using ⟨hpq, hq⟩) r (by simpa using hr)
      simp; omega
    have hs : ∀ u : List Bool,
        crossingSlabs (claspsWord (((p, q) :: ps).map (raisePair l.length u.length)))
          (l ++ u ++ m) = crossingSlabs (claspsWord [raisePair l.length u.length (p, q)])
            (l ++ u ++ m) ++ crossingSlabs (claspsWord (ps.map (raisePair l.length u.length)))
              (l ++ u ++ m) := fun u => by
      rw [← crossingSlabs_claspsWord_append (hb u)]
      rfl
    have hu : ∀ u : List Bool, ∀ r ∈ ps.map (raisePair l.length u.length),
        r.1 < r.2 ∧ r.2 < (l ++ u ++ m).length := fun u r hr => by
      have := lt_of_mem_map_raisePair (N := l.length) (d := u.length)
        (n := l.length + m.length) (fun x hx => h x (List.mem_cons_of_mem _ hx)) r hr
      simp; omega
    rw [hs, hs, List.append_assoc (crossingSlabs _ _)]
    refine (WordEq.append_left (isPath_claspsWord (hb w)) h₂).trans ?_
    rw [← List.append_assoc (crossingSlabs _ _),
      ← List.append_assoc ((W.map (Slab.addRight m)).map (Slab.addLeft l))]
    exact h₁.append_right (isPath_claspsWord (hu w'))

end FiniteTypeFoundations

end
