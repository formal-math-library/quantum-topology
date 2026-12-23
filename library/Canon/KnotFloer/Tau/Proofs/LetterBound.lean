/-
Cluster families of the closures of two words of which one is a subword of the other.
-/
import Canon.KnotFloer.Tau.Proofs.WordDiagram
import Canon.Lemmas.Grid.Concordance.BraidSaddle
import Canon.Lemmas.Grid.Concordance.Endpoints
import Canon.Lemmas.Grid.Concordance.Invariance

/-!
# The genus bound by letters

A letter inserted in a braid word is a saddle of the closures.  With all components in one
cluster it raises the level of cluster families by one if it splits a component and keeps it if
it joins two.  So the levels of the classes of `Ĉ` of the closures of two knotted words, one
obtained from the other by inserting `k` letters, differ by at most `k / 2`.

## Main results

* `Grid.HasWordFamily.of_sublist`: the levels along a sublist.
* `Grid.Diagram.hasHatCycle_of_sublist`: the bound for knots.
-/

namespace Grid

variable {s : ℕ}

/-- The number of components of the closure of a word. -/
noncomputable def closureCard (u : List (Fin (s - 1) × Bool)) : ℤ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Braid.strandPerm u)))

/-- Every diagram of the word has cluster families of level `L` with one cluster. -/
def HasWordFamily (u : List (Fin (s - 1) × Bool)) (L : ℤ) : Prop :=
  ∀ ⦃n l : ℕ⦄ (G : Diagram n) (lab : Fin n → Fin l) (f : Fin s → Fin l) (m : Fin l → Fin n),
    IsCycleLabelling (Braid.strandPerm u) f → G.DrawsWord lab u f → (∀ t, lab (m t) = t) →
      G.HasClusterFamily m (fun _ => 0) L

/-- The labels of a word count the components of its closure. -/
theorem IsCycleLabelling.closureCard_eq {l : ℕ} {u : List (Fin (s - 1) × Bool)} {f : Fin s → Fin l}
    (h : IsCycleLabelling (Braid.strandPerm u) f) : closureCard u = l :=
  congrArg Nat.cast h.card_eq

/-- Rotations of a word have the same levels. -/
theorem HasWordFamily.rotate {a c : List (Fin (s - 1) × Bool)} {L : ℤ}
    (h : HasWordFamily (c ++ a) L) : HasWordFamily (a ++ c) L :=
  fun _ _ G lab _ m hf hG hm => h G lab _ m hf.rotate hG.rotate hm

/-- Rotations of a word have the same number of components. -/
theorem closureCard_rotate (a c : List (Fin (s - 1) × Bool)) :
    closureCard (a ++ c) = closureCard (c ++ a) := by
  obtain ⟨l, f, hf⟩ := exists_isCycleLabelling (Braid.strandPerm (a ++ c))
  rw [hf.closureCard_eq, hf.rotate.closureCard_eq]

/-- **A letter in front.**  Of the two words one has one component more, `u`; families pass from
it to the other at the same level and back at a level one higher. -/
theorem HasWordFamily.saddle {u v : List (Fin (s - 1) × Bool)} {i : Fin (s - 1)} {b : Bool}
    (huv : v = (i, b) :: u ∨ u = (i, b) :: v)
    (hxy : ¬ (Braid.strandPerm u).SameCycle ⟨i, by omega⟩ ⟨i + 1, by omega⟩) :
    closureCard u = closureCard v + 1 ∧ (∀ L, HasWordFamily u L → HasWordFamily v L) ∧
      ∀ L, HasWordFamily v L → HasWordFamily u (L + 1) := by
  have hv : Braid.strandPerm v =
      Braid.strandPerm u * Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
    rcases huv with rfl | rfl
    · rfl
    · simp [Braid.BraidGroup.adjSwap, mul_assoc]
  have key : ∀ {l l' : ℕ} {f : Fin s → Fin l} {g : Fin s → Fin l'},
      IsCycleLabelling (Braid.strandPerm u) f → IsCycleLabelling (Braid.strandPerm v) g →
        l = l' + 1 ∧ ∃ π, π ∘ f = g := fun hf hg => hf.exists_merge hxy (hv ▸ hg)
  have hsad : ∀ {n n' l : ℕ} {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin (l + 1)}
      {lab' : Fin n' → Fin l} {f : Fin s → Fin (l + 1)} {π : Fin (l + 1) → Fin l},
      IsCycleLabelling (Braid.strandPerm u) f → IsCycleLabelling (Braid.strandPerm v) (π ∘ f) →
      G.DrawsWord lab u f → G'.DrawsWord lab' v (π ∘ f) →
        G.IsBraidSaddle lab G' lab' π := by
    intro n n' l G G' lab lab' f π hf hg hG hG'
    exact ⟨s, u, v, i, b, f, huv, hf.apply_apply, hg.apply_apply, hG.2, hG'.2⟩
  refine ⟨?_, fun L hL n' l G' lab' g m' hg hG' hm' => ?_,
    fun L hL n l G lab f m hf hG hm => ?_⟩
  · obtain ⟨l, f, hf⟩ := exists_isCycleLabelling (Braid.strandPerm u)
    obtain ⟨l', g, hg⟩ := exists_isCycleLabelling (Braid.strandPerm v)
    rw [hf.closureCard_eq, hg.closureCard_eq, (key hf hg).1]
    push_cast
    rfl
  · obtain ⟨l₁, f, hf⟩ := exists_isCycleLabelling (Braid.strandPerm u)
    obtain ⟨rfl, π, rfl⟩ := key hf hg
    obtain ⟨n, G, lab, hG⟩ := Diagram.exists_drawsWord u hf l.succ_pos
    obtain ⟨m, hm⟩ := hG.exists_mark
    obtain ⟨e, he⟩ := hG.1
    obtain ⟨e', he'⟩ := hG'.1
    obtain ⟨N, H, H', μ, ε, ε', hε, hε', hsw, hGH, hGH'⟩ :=
      (hsad hf hg hG hG').exists_isSwitch e he e' he'
    obtain ⟨mH, hmH⟩ : ∃ mH : Fin (l + 1) → Fin N, ∀ t, μ (mH t) = t :=
      ⟨_, fun t => (H.exists_label_eq ε hε t).choose_spec⟩
    obtain ⟨m₁, hm₁, hF⟩ := hsw.merge_within_label ε' hε' isFamilyKind_hasClusterFamily hmH
      (cl := fun _ => 0)
      ((Diagram.hasClusterFamily_iff_of_lMoveEquiv hGH e he hm hmH _ L).1 (hL G lab f m hf hG hm))
    exact (Diagram.hasClusterFamily_iff_of_lMoveEquiv hGH' e' he' hm' hm₁ _ L).2 hF
  · obtain ⟨l', g, hg⟩ := exists_isCycleLabelling (Braid.strandPerm v)
    obtain ⟨rfl, π, rfl⟩ := key hf hg
    have hl : 1 ≤ l' := Fin.pos (π (f ⟨i, by omega⟩))
    obtain ⟨n', G', lab', hG'⟩ := Diagram.exists_drawsWord v hg hl
    obtain ⟨e, he⟩ := hG.1
    obtain ⟨e', he'⟩ := hG'.1
    obtain ⟨m', hm'⟩ := hG'.exists_mark
    obtain ⟨N, H, H', μ, ε, ε', hε, hε', hsw, hGH, hGH'⟩ :=
      (hsad hf hg hG hG').exists_isSwitch e he e' he'
    obtain ⟨mH, hmH⟩ : ∃ mH : Fin (l' + 1) → Fin N, ∀ t, μ (mH t) = t :=
      ⟨_, fun t => (H.exists_label_eq ε hε t).choose_spec⟩
    have hF := hsw.split_label ε' hε' isFamilyKind_hasClusterFamily hmH (cl := fun _ => 0)
      (L := L) fun m₁ hm₁ =>
      (Diagram.hasClusterFamily_iff_of_lMoveEquiv hGH' e' he' hm' hm₁ _ L).1
        (hL G' lab' _ m' hg hG' hm')
    exact (Diagram.hasClusterFamily_iff_of_lMoveEquiv hGH e he hm hmH _ (L + 1)).2 hF

/-- **One inserted letter**: the increments in the two directions add up to one, and twice the
increment forward is one more than the change of the number of components. -/
theorem HasWordFamily.insert (a c : List (Fin (s - 1) × Bool)) (x : Fin (s - 1) × Bool) :
    ∃ d : ℤ, 2 * d = 1 + closureCard (a ++ x :: c) - closureCard (a ++ c) ∧
      (∀ L, HasWordFamily (a ++ c) L → HasWordFamily (a ++ x :: c) (L + d)) ∧
      ∀ L, HasWordFamily (a ++ x :: c) L → HasWordFamily (a ++ c) (L + (1 - d)) := by
  obtain ⟨i, b⟩ := x
  rw [closureCard_rotate a c, closureCard_rotate a ((i, b) :: c), List.cons_append]
  by_cases h : (Braid.strandPerm (c ++ a)).SameCycle ⟨i, by omega⟩ ⟨i + 1, by omega⟩
  · have hne : (⟨i, by omega⟩ : Fin s) ≠ ⟨i + 1, by omega⟩ := by
      simp only [Ne, Fin.ext_iff]
      omega
    obtain ⟨hc, hdown, hup⟩ := HasWordFamily.saddle (u := (i, b) :: (c ++ a)) (Or.inr rfl)
      (by simpa [Braid.BraidGroup.adjSwap] using not_sameCycle_mul_swap hne h)
    refine ⟨1, by omega, fun L hL => (hup L hL.rotate).rotate, fun L hL => ?_⟩
    simpa using (hdown L hL.rotate).rotate
  · obtain ⟨hc, hdown, hup⟩ := HasWordFamily.saddle (v := (i, b) :: (c ++ a)) (Or.inl rfl) h
    refine ⟨0, by omega, fun L hL => ?_, fun L hL => (hup L hL.rotate).rotate⟩
    simpa using (hdown L hL.rotate).rotate

/-- **Inserted letters.**  If `k` letters are inserted, the increments in the two directions add
up to `k`, and twice the increment forward is `k` more than the change of the number of
components. -/
theorem HasWordFamily.of_sublist {w v : List (Fin (s - 1) × Bool)} (h : w.Sublist v) :
    ∀ p : List (Fin (s - 1) × Bool),
      ∃ d : ℤ, 2 * d = (v.length : ℤ) - w.length + closureCard (p ++ v) - closureCard (p ++ w) ∧
        (∀ L, HasWordFamily (p ++ w) L → HasWordFamily (p ++ v) (L + d)) ∧
        ∀ L, HasWordFamily (p ++ v) L →
          HasWordFamily (p ++ w) (L + ((v.length : ℤ) - w.length - d)) := by
  induction h with
  | slnil => exact fun p => ⟨0, by simp, fun L hL => by simpa using hL,
      fun L hL => by simpa using hL⟩
  | @cons w v x _ ih =>
    intro p
    obtain ⟨d₁, hd₁, hf₁, hb₁⟩ := HasWordFamily.insert p w x
    obtain ⟨d₂, hd₂, hf₂, hb₂⟩ := ih (p ++ [x])
    simp only [List.append_assoc, List.singleton_append] at hd₂ hf₂ hb₂
    refine ⟨d₁ + d₂, by push_cast [List.length_cons]; omega,
      fun L hL => by simpa [add_assoc] using hf₂ _ (hf₁ L hL), fun L hL => ?_⟩
    rw [show L + (((x :: v).length : ℤ) - w.length - (d₁ + d₂)) =
      L + ((v.length : ℤ) - w.length - d₂) + (1 - d₁) by push_cast [List.length_cons]; ring]
    exact hb₁ _ (hb₂ L hL)
  | @cons_cons w v x _ ih =>
    intro p
    obtain ⟨d, hd, hf, hb⟩ := ih (p ++ [x])
    simp only [List.append_assoc, List.singleton_append] at hd hf hb
    refine ⟨d, by push_cast [List.length_cons]; omega, hf, fun L hL => ?_⟩
    rw [show L + (((x :: v).length : ℤ) - (x :: w).length - d) =
      L + ((v.length : ℤ) - w.length - d) by push_cast [List.length_cons]; ring]
    exact hb L hL

namespace Diagram

variable {n : ℕ}

/-- The classes of a diagram of a knot give the families of every word that it draws. -/
theorem DrawsWord.hasWordFamily {m : ℕ} {G : Diagram (m + 2)} (hG : ∀ i j, G.comp i = G.comp j)
    {u : List (Fin (s - 1) × Bool)}
    (hu : IsCycleLabelling (Braid.strandPerm u) (fun _ => (0 : Fin 1)))
    (hd : G.DrawsWord (fun _ => (0 : Fin 1)) u (fun _ => 0)) {i : Fin (m + 2)} {a : ℤ}
    (h : G.HasHatCycle i a) : HasWordFamily u (a + 1) := by
  intro n l G' lab' g m' hg hG' hm'
  obtain rfl : l = 1 := hg.eq_card hu
  obtain rfl : g = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  obtain ⟨e, he⟩ := hd.1
  exact (hasClusterFamily_iff_of_lMoveEquiv (hd.lMoveEquiv hG') e he
    (fun t => Subsingleton.elim _ t) hm' _ _).1 ((G.hasHatCycle_iff_hasClusterFamily hG i a).1 h)

/-- **The genus bound by letters.**  If the closures of `w` and `v` are knots and `v` is `w` with
`k` letters inserted, diagrams of the two have classes at levels at most `k / 2` apart. -/
theorem hasHatCycle_of_sublist {m m' : ℕ} {G : Diagram (m + 2)} {G' : Diagram (m' + 2)}
    (hG : ∀ i j, G.comp i = G.comp j) (hG' : ∀ i j, G'.comp i = G'.comp j)
    {w v : List (Fin (s - 1) × Bool)} (hwv : w.Sublist v) {k : ℤ}
    (hk : (v.length : ℤ) = w.length + 2 * k)
    (hw : IsCycleLabelling (Braid.strandPerm w) (fun _ => (0 : Fin 1)))
    (hv : IsCycleLabelling (Braid.strandPerm v) (fun _ => (0 : Fin 1)))
    (hGw : G.DrawsWord (fun _ => (0 : Fin 1)) w (fun _ => 0))
    (hGv : G'.DrawsWord (fun _ => (0 : Fin 1)) v (fun _ => 0)) (i : Fin (m + 2))
    (i' : Fin (m' + 2)) (a : ℤ) :
    (G.HasHatCycle i a → G'.HasHatCycle i' (a + k)) ∧
      (G'.HasHatCycle i' a → G.HasHatCycle i (a + k)) := by
  obtain ⟨d, hd, hfw, hbw⟩ := HasWordFamily.of_sublist hwv []
  simp only [List.nil_append] at hd hfw hbw
  rw [hw.closureCard_eq, hv.closureCard_eq] at hd
  obtain rfl : d = k := by omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [G'.hasHatCycle_iff_hasClusterFamily hG' i', add_right_comm]
    exact hfw _ (hGw.hasWordFamily hG hw h) G' _ _ _ hv hGv fun t => Subsingleton.elim _ t
  · rw [G.hasHatCycle_iff_hasClusterFamily hG i]
    have h2 := hbw _ (hGv.hasWordFamily hG' hv h) G _ _ (fun _ => i) hw hGw
      fun t => Subsingleton.elim _ t
    rw [show a + d + 1 = a + 1 + ((v.length : ℤ) - w.length - d) by omega]
    exact h2

end Diagram

end Grid
