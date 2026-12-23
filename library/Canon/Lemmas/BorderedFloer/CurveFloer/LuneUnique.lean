/-
A lune on a meander has only one tree.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneGoodStep
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneReduce

/-!
# Uniqueness of lune trees

On a meander walk a lune has only one root face, and so, applying this to the children, only one
tree.  The proof is by induction on the length: some interior step has an empty gap, the root
face of the walk without it is unique, and this face determines the role of the removed step.
Indeed the place of that step is in the chord of at most one child, or of the lune.

## Main results

* `BorderedFloer.CurveFloer.IsFace.eq`: two root faces of one lune are equal.
* `BorderedFloer.CurveFloer.IsLune.existsUnique_isFace`
-/

namespace BorderedFloer.CurveFloer

variable {w : ℕ → ℝ} {i j t : ℕ} {R : Finset ℕ}

/-- Above the axis a point lies in the chord of at most one child. -/
theorem IsFace.eq_of_mem_chord (hR : IsFace w true i j R) {a b a' b' : ℕ} (ha : a ∈ R)
    (hb : b ∈ R) (hab : a + 1 < b) (hbetween : ∀ c ∈ R, c ≤ a ∨ b ≤ c) (ha' : a' ∈ R)
    (hb' : b' ∈ R) (hab' : a' + 1 < b') (hbetween' : ∀ c ∈ R, c ≤ a' ∨ b' ≤ c) {v : ℝ}
    (hv : w b < v ∧ v < w (a + 1)) (hv' : w b' < v ∧ v < w (a' + 1)) : a = a' ∧ b = b' := by
  rcases lt_trichotomy a a' with h | rfl | h
  · rcases hR.child_disjoint ha hb ha' hb' hbetween hab hab' h with h' | h' <;> linarith
  · exact ⟨rfl, by have := hbetween b' hb'; have := hbetween' b hb; omega⟩
  · rcases hR.child_disjoint ha' hb' ha hb hbetween' hab' hab h with h' | h' <;> linarith

/-- A role of a child by itself or at an end of a child excludes that the removed step is in the
chord. -/
theorem StepRole.not_mem_chord {S : Finset ℕ} (hrole : StepRole w t S R)
    (hS : IsFace w true i j S) (hw : IsMeanderWalk w i j) (ht : i < t) (ht' : t + 1 < j)
    (hfree : GapFree w i j t) (htR : t - 1 ∈ R) : ¬(w i < w t ∧ w t < w j) := by
  have key : t - 1 ∈ S ∨ t + 1 ∈ S := by
    rcases hrole with ⟨a, b, _, _, _, _, _, _, h, _⟩ |
      ⟨a, b, K, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h, _, _⟩ |
      ⟨a, b, _, _, _, _, _, _, _, _, h, _, _⟩ | ⟨a, b, _, _, _, _, _, _, _, _, h, _, _⟩
    · exact absurd htR h
    · exact absurd htR h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  rintro ⟨h₁, h₂⟩
  rcases key with h | h
  · rcases hS.outside_chord h (v := t) (Or.inr (by omega)) with h' | h' <;> linarith
  · have ne : ∀ k, i ≤ k → k ≤ j → k ≠ t → k ≠ t + 1 →
        w k ≠ w t ∧ w k ≠ w (t + 1) ∧ ¬InGap w t (w k) := fun k hk hk' g g' =>
      ⟨hw.ne hk hk' ht.le (by omega) g, hw.ne hk hk' (by omega) ht'.le g', hfree k hk hk'⟩
    have e := GapFree.lt_iff (ne i le_rfl (by omega) (by omega) (by omega))
    have e' := GapFree.lt_iff (ne j (by omega) le_rfl (by omega) (by omega))
    rcases hS.outside_chord h (v := t + 1) (Or.inl rfl) with h' | h'
    · rcases h'.eq_or_lt with g | g
      · exact hw.ne (by omega) ht'.le le_rfl (by omega) (by omega) g
      · exact lt_asymm h₁ (e.2 g)
    · exact h'.not_gt (e'.1 h₂)

/-- Two root faces of one lune on a meander walk are equal. -/
theorem IsFace.eq {up : Bool} {S S' : Finset ℕ} (hS : IsFace w up i j S)
    (hS' : IsFace w up i j S') (hw : IsMeanderWalk w i j) : S = S' := by
  induction hn : j - i using Nat.strong_induction_on generalizing w up i j S S' with
  | _ n ih =>
  subst hn
  wlog hup : up = true generalizing w up
  · exact this hS.neg hS'.neg hw.neg (by simpa using hup)
  subst hup
  rcases Nat.lt_or_ge (i + 1) j with hij | hij
  swap
  · ext a
    exact ⟨fun h => by rw [show a = i by have := hS.bounds a h; omega]; exact hS'.first_mem,
      fun h => by rw [show a = i by have := hS'.bounds a h; omega]; exact hS.first_mem⟩
  obtain ⟨t, ht, ht', hfree⟩ := hS.isLune.exists_gapFree hw hij
  obtain ⟨R, hR, r⟩ := hS.exists_stepRole hw ht ht' hfree
  obtain ⟨R', hR', r'⟩ := hS'.exists_stepRole hw ht ht' hfree
  obtain rfl : R = R' := ih _ (by omega) hR hR' (hw.removeStep_of_gapFree ht ht' hfree) rfl
  have noMiddle : ∀ a b K, a ∈ R → b ∈ R → a + 1 < t → t ≤ b →
      IsFace (removeStep w t) false (a + 1) b K → t - 1 ∈ K → w (b + 2) < w t → w t < w (a + 1) →
      ¬IsLune w false (a + 1) (b + 2) := by
    intro a b K ha hb hat htb hK htK h₁ h₂ hl
    have := hR.bounds a ha
    have := hR.bounds b hb
    obtain ⟨M, hM⟩ := exists_childFace (up := true) hl
    have hw₀ : IsMeanderWalk (-w) (a + 1) (b + 2) := hw.neg.mono (by omega) (by omega)
    have hfree₀ : GapFree (-w) (a + 1) (b + 2) t := hfree.neg.mono (by omega) (by omega)
    obtain ⟨R₀, hR₀, r₀⟩ := hM.exists_stepRole hw₀ hat (by omega) hfree₀
    have hK' : IsFace (removeStep (-w) t) true (a + 1) b K := by
      simpa [removeStep_neg] using hK.neg
    rw [show b + 2 - 2 = b by omega] at hR₀
    have hw₁ : IsMeanderWalk (removeStep (-w) t) (a + 1) b := by
      simpa using hw₀.removeStep_of_gapFree hat (by omega) hfree₀
    obtain rfl : R₀ = K := ih _ (by omega) hR₀ hK' hw₁ rfl
    exact r₀.not_mem_chord hM hw₀ hat (by omega) hfree₀ htK
      ⟨by simpa using h₂, by simpa using h₁⟩
  ext k
  rcases r with ⟨a, b, ha, hb, hat, htb, hbet, hl, htR, hk⟩ |
      ⟨a, b, K, ha, hb, hat, htb, hbet, hK, htK, h₁, h₂, htR, hk⟩ | ⟨hpq, hl, htR, hk⟩ |
      ⟨a, b, ha, hb, hta, hab, hbet, h₁, h₂, hpq, hl, htR, hk⟩ |
      ⟨a, b, ha, hb, hbt, hab, hbet, h₁, h₂, hpq, hl, htR, hk⟩ <;>
    rcases r' with ⟨a', b', ha', hb', hat', htb', hbet', hl', htR', hk'⟩ |
      ⟨a', b', K', ha', hb', hat', htb', hbet', hK', htK', h₁', h₂', htR', hk'⟩ |
      ⟨hpq', hl', htR', hk'⟩ |
      ⟨a', b', ha', hb', hta', hab', hbet', h₁', h₂', hpq', hl', htR', hk'⟩ |
      ⟨a', b', ha', hb', hbt', hab', hbet', h₁', h₂', hpq', hl', htR', hk'⟩ <;>
    first
    | exact absurd htR htR'
    | exact absurd htR' htR
    | exact absurd hpq hpq'.not_gt
    | exact (hk k).trans (hk' k).symm
    | skip
  · obtain rfl : a' = a := by have := hbet a' ha'; have := hbet' a ha; omega
    obtain rfl : b' = b := by have := hbet b' hb'; have := hbet' b hb; omega
    exact absurd hl (noMiddle _ _ _ ha' hb' hat' htb' hK' htK' h₁' h₂')
  · obtain rfl : a' = a := by have := hbet a' ha'; have := hbet' a ha; omega
    obtain rfl : b' = b := by have := hbet b' hb'; have := hbet' b hb; omega
    exact absurd hl' (noMiddle _ _ _ ha hb hat htb hK htK h₁ h₂)
  all_goals
    obtain ⟨rfl, rfl⟩ := hR.eq_of_mem_chord ha hb hab hbet ha' hb' hab' hbet' ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
    first
    | exact (hk k).trans (hk' k).symm
    | exfalso; omega

/-- A lune on a meander walk has exactly one root face. -/
theorem IsLune.existsUnique_isFace {up : Bool} (h : IsLune w up i j) (hw : IsMeanderWalk w i j) :
    ∃! S, IsFace w up i j S := by
  obtain ⟨S, hS⟩ := isLune_iff_exists_isFace.1 h
  exact ⟨S, hS, fun S' hS' => hS'.eq hS hw⟩

end BorderedFloer.CurveFloer
