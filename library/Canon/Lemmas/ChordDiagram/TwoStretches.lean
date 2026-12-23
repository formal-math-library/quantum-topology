/-
Moving a foot of a chord across two stretches of a circle that are closed together.
-/
import Canon.Lemmas.ChordDiagram.Kirchhoff

/-!
# The generalised four-term relation for two stretches

Take a chord diagram on circles and one foot of a chord `b`, and two stretches of the word of a
circle, one after the other, such that every chord with a foot in one of them has both feet in
them. Then the sum of the classes of the two diagrams with the foot of `b` just before a stretch
is the sum of the classes of the two diagrams with the foot just after a stretch, modulo the
four-term relations (`ChordDiagram.Space.ofWords_insertAt_two_stretches`). Each step of the foot
across a foot of a chord `a` changes the class by a term, and the terms of the two feet of `a`
cancel by a four-term relation.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

/-- The letter at a place of a stretch of a word is the letter of the word at that place. -/
theorem getElem?_drop_take (l : List ℕ) {i j t : ℕ} (ht : i + t < j) :
    ((l.take j).drop i)[t]? = l[i + t]? := by
  rw [List.getElem?_drop, List.getElem?_take_of_lt ht]

/-- The length of a stretch of a word. -/
theorem length_drop_take (l : List ℕ) {i j : ℕ} (hj : j ≤ l.length) :
    ((l.take j).drop i).length = j - i := by
  rw [List.length_drop, List.length_take, Nat.min_eq_left hj]

variable (R : Type*) [CommRing R]

/-- The generalised four-term relation for two stretches. In a Gauss code with one foot of `b`
missing, let `i₁ ≤ j₁ ≤ i₂ ≤ j₂` be places of the word of a circle such that every letter of the
two stretches from `i₁` to `j₁` and from `i₂` to `j₂` occurs twice in them. Then the alternating
sum of the classes of the four codes with the missing foot put just before and just after each
stretch is zero modulo the four-term relations. -/
theorem Space.ofWords_insertAt_two_stretches {w : Fin k → List ℕ} {b : ℕ}
    (h : IsCodeMissing w b) (c : Fin k) {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ ≤ j₁) (h₂ : j₁ ≤ i₂)
    (h₃ : i₂ ≤ j₂) (h₄ : j₂ ≤ (w c).length)
    (hs : ∀ a ∈ ((w c).take j₁).drop i₁ ++ ((w c).take j₂).drop i₂,
      (((w c).take j₁).drop i₁ ++ ((w c).take j₂).drop i₂).count a = 2) :
    Space.ofWords R (insertAt w c i₁ b) - Space.ofWords R (insertAt w c j₁ b)
      + Space.ofWords R (insertAt w c i₂ b) - Space.ofWords R (insertAt w c j₂ b) = 0 := by
  set G : ℕ → Space R k := fun p => Space.ofWords R (insertAt w c p b) with hG
  set pos : ℕ → ℕ := fun t => if t < j₁ - i₁ then i₁ + t else i₂ + (t - (j₁ - i₁)) with hpos
  have hlen₁ : (((w c).take j₁).drop i₁).length = j₁ - i₁ :=
    length_drop_take (w c) (h₂.trans (h₃.trans h₄))
  have hlen₂ : (((w c).take j₂).drop i₂).length = j₂ - i₂ := length_drop_take (w c) h₄
  have hgetN : ∀ t : ℕ, t < (j₁ - i₁) + (j₂ - i₂) →
      (w c)[pos t]? = (((w c).take j₁).drop i₁ ++ ((w c).take j₂).drop i₂)[t]? := by
    intro t ht
    by_cases hlt : t < j₁ - i₁
    · simp only [hpos, hlt, if_true]
      rw [List.getElem?_append_left (by rw [hlen₁]; exact hlt),
        getElem?_drop_take (w c) (by omega)]
    · simp only [hpos, hlt, if_false]
      rw [List.getElem?_append_right (by rw [hlen₁]; omega), hlen₁,
        getElem?_drop_take (w c) (by omega)]
  have hlen : (((w c).take j₁).drop i₁ ++ ((w c).take j₂).drop i₂).length
      = (j₁ - i₁) + (j₂ - i₂) := by
    rw [List.length_append, hlen₁, hlen₂]
  generalize ((w c).take j₁).drop i₁ ++ ((w c).take j₂).drop i₂ = s at hs hgetN hlen
  have hget : ∀ t : Fin s.length, (w c)[pos t]? = some s[t] := by
    intro t
    rw [hgetN t (hlen ▸ t.2), List.getElem?_eq_getElem t.2]
    rfl
  have hinj : ∀ x y : Fin s.length, pos x = pos y → x = y := by
    intro x y hxy
    have hx := x.2
    have hy := y.2
    apply Fin.ext
    simp only [hpos] at hxy
    split_ifs at hxy <;> omega
  -- the sum over all places of the two stretches vanishes, chord by chord
  have key : ∑ t : Fin s.length, (G (pos t) - G (pos t + 1)) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin s.length => s[t]) (t := s.toFinset)
      (fun t _ => List.mem_toFinset.mpr (List.getElem_mem t.2))]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hcount : s.count a = 2 := hs a (List.mem_toFinset.mp ha)
    have hcard : (Finset.univ.filter fun t : Fin s.length => s[t] = a).card = 2 := by
      rw [card_filter_getElem_eq_count, hcount]
    obtain ⟨x, y, hxy, hfib⟩ := Finset.card_eq_two.mp hcard
    rw [hfib, Finset.sum_pair hxy]
    have hx : s[x] = a := by
      have : x ∈ (Finset.univ.filter fun t : Fin s.length => s[t] = a) := by
        rw [hfib]; simp
      exact (Finset.mem_filter.mp this).2
    have hy : s[y] = a := by
      have : y ∈ (Finset.univ.filter fun t : Fin s.length => s[t] = a) := by
        rw [hfib]; simp
      exact (Finset.mem_filter.mp this).2
    have k1 : (w c)[pos x]? = some a := by rw [hget x, hx]
    have k2 : (w c)[pos y]? = some a := by rw [hget y, hy]
    have hne : (c, pos x) ≠ (c, pos y) := by
      intro hcon
      exact hxy (hinj x y (Prod.mk.injEq _ _ _ _ ▸ hcon).2)
    have rel := Space.fourTerm_relation R h k1 k2 hne
    show Space.ofWords R (insertAt w c (pos x) b) - Space.ofWords R (insertAt w c (pos x + 1) b)
      + (Space.ofWords R (insertAt w c (pos y) b)
        - Space.ofWords R (insertAt w c (pos y + 1) b)) = 0
    rw [← rel]
    abel
  -- the same sum telescopes along each stretch
  have split : ∑ t : Fin s.length, (G (pos t) - G (pos t + 1))
      = ∑ t ∈ Finset.range (j₁ - i₁), (G (i₁ + t) - G (i₁ + t + 1))
        + ∑ t ∈ Finset.range (j₂ - i₂), (G (i₂ + t) - G (i₂ + t + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => G (pos t) - G (pos t + 1)) s.length, hlen,
      Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < j₁ - i₁ := Finset.mem_range.mp ht
      simp only [hpos, ht', if_true]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : ¬ (j₁ - i₁ + t < j₁ - i₁) := by omega
      have h2 : j₁ - i₁ + t - (j₁ - i₁) = t := by omega
      simp only [hpos, h1, if_false, h2]
  have tel₁ := Finset.sum_range_sub' (fun t => G (i₁ + t)) (j₁ - i₁)
  have tel₂ := Finset.sum_range_sub' (fun t => G (i₂ + t)) (j₂ - i₂)
  simp only [Nat.add_zero] at tel₁ tel₂
  have e₁ : i₁ + (j₁ - i₁) = j₁ := by omega
  have e₂ : i₂ + (j₂ - i₂) = j₂ := by omega
  rw [e₁] at tel₁
  rw [e₂] at tel₂
  rw [split] at key
  have tel₁' : ∑ t ∈ Finset.range (j₁ - i₁), (G (i₁ + t) - G (i₁ + t + 1)) = G i₁ - G j₁ := by
    rw [← tel₁]
    exact Finset.sum_congr rfl fun t _ => by rw [Nat.add_assoc]
  have tel₂' : ∑ t ∈ Finset.range (j₂ - i₂), (G (i₂ + t) - G (i₂ + t + 1)) = G i₂ - G j₂ := by
    rw [← tel₂]
    exact Finset.sum_congr rfl fun t _ => by rw [Nat.add_assoc]
  rw [tel₁', tel₂'] at key
  show G i₁ - G j₁ + G i₂ - G j₂ = 0
  rw [← key]
  abel

end ChordDiagram

end
