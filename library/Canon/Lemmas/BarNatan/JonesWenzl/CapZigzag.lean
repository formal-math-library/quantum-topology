/-
A cap on a generator of a neighbouring place.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.TemperleyLieb.CapAt
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# A cap on top of a generator

* `BarNatan.cupCap_comp_capDiagram`: the cap at `i` on the generator at `i` is the cap with one
  circle.
* `BarNatan.cupCap_comp_capDiagram_of_adjacent`: the cap at `i` on the generator at a neighbouring
  place `j` is the cap at `j`, without circle, by the straightening of a zigzag.
-/

namespace BarNatan

open TemperleyLiebB (Diagram skipTwo capAtPartner splice flipPartner)

variable {n i j : ℕ}

/-- The straightened zigzag: a cap on a cup at a neighbouring place. -/
theorem cupAt_comp_capAt (hi : i ≤ n) (hj : j ≤ n) (hij : j + 1 = i ∨ i + 1 = j) :
    (Diagram.cupAt j hj).comp (Diagram.capAt i hi) = Diagram.id n ∧
      (Diagram.cupAt j hj).loops (Diagram.capAt i hi) = 0 := by
  set f := flipPartner (capAtPartner j hj) with hf
  set J : Fin (n + 2) := ⟨j, by omega⟩
  set J' : Fin (n + 2) := ⟨j + 1, by omega⟩
  have f0 : ∀ a, f (Sum.inl a) = Sum.inr (skipTwo j a) := fun a => rfl
  have f1 : f (Sum.inr J) = Sum.inr J' :=
    congrArg Sum.swap (TemperleyLiebB.capAtPartner_inl_left hj)
  have f2 : f (Sum.inr J') = Sum.inr J :=
    congrArg Sum.swap (TemperleyLiebB.capAtPartner_inl_right hj)
  have f3 : ∀ a, f (Sum.inr (skipTwo j a)) = Sum.inl a := fun a =>
    congrArg Sum.swap (TemperleyLiebB.capAtPartner_inl_skipTwo hj a)
  set I : Fin (n + 2) := ⟨i, by omega⟩
  set I' : Fin (n + 2) := ⟨i + 1, by omega⟩
  have hI : (I : ℕ) = i := rfl
  have hI' : (I' : ℕ) = i + 1 := rfl
  -- the lower end `I'` or `I` that is not an end of the arc of the cup
  have hend : ∀ a : Fin n, (skipTwo j a = I → f (Sum.inr I') = Sum.inr (skipTwo i a)) ∧
      (skipTwo j a = I' → f (Sum.inr I) = Sum.inr (skipTwo i a)) ∧
      (skipTwo j a ≠ I → skipTwo j a ≠ I' → skipTwo j a = skipTwo i a) := by
    intro a
    have h₁ := TemperleyLiebB.skipTwo_val j a
    have h₂ := TemperleyLiebB.skipTwo_val i a
    refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
    · rw [Fin.ext_iff, h₁, hI] at h
      rw [show I' = J by apply Fin.ext; simp [hI', J]; split_ifs at h <;> omega, f1,
        show J' = skipTwo i a by apply Fin.ext; simp [J', h₂]; split_ifs at h ⊢ <;> omega]
    · rw [Fin.ext_iff, h₁, hI'] at h
      rw [show I = J' by apply Fin.ext; simp [hI, J']; split_ifs at h <;> omega, f2,
        show J = skipTwo i a by apply Fin.ext; simp [J, h₂]; split_ifs at h ⊢ <;> omega]
    · rw [ne_eq, Fin.ext_iff, h₁, hI] at h
      rw [ne_eq, Fin.ext_iff, h₁, hI'] at h'
      apply Fin.ext
      rw [h₁, h₂]
      split_ifs at h h' ⊢ <;> omega
  have key := TemperleyLiebB.stack_capAtPartner_eq hi (f := f) (g := TemperleyLiebB.idPartner n)
    (TemperleyLiebB.isPairing_flipPartner (TemperleyLiebB.isPairing_capAtPartner hj))
    (Diagram.id n).isPairing (fun x => by
      have hk : ∀ a : Fin n, skipTwo i a ≠ I ∧ skipTwo i a ≠ I' := fun a =>
        ⟨fun e => TemperleyLiebB.skipTwo_ne_left i a (congrArg Fin.val e),
          fun e => TemperleyLiebB.skipTwo_ne_right i a (congrArg Fin.val e)⟩
      rcases x with a | a
      · show Sum.inr (skipTwo i a) = splice f (Sum.inr I) (Sum.inr I') (Sum.inl a)
        simp only [splice, f0, reduceCtorEq, or_self, if_false, Sum.inr.injEq]
        split_ifs with h h'
        · exact ((hend a).1 h).symm
        · exact ((hend a).2.1 h').symm
        · rw [(hend a).2.2 h h']
      · show Sum.inl a = splice f (Sum.inr I) (Sum.inr I') (Sum.inr (skipTwo i a))
        simp only [splice, Sum.inr.injEq, (hk a).1, (hk a).2, or_self, if_false]
        have h₂ := TemperleyLiebB.skipTwo_val i a
        rcases TemperleyLiebB.eq_or_eq_or_exists_skipTwo hj (skipTwo i a) with e | e | ⟨b, e⟩
        · rw [Fin.ext_iff, h₂] at e
          rw [show skipTwo i a = J by apply Fin.ext; simpa [J, h₂] using e, f1,
            if_pos (by simp [hI, J', Fin.ext_iff]; split_ifs at e <;> simp at e <;> omega),
            show I' = skipTwo j a by
              apply Fin.ext
              rw [TemperleyLiebB.skipTwo_val, hI']
              split_ifs at e ⊢ <;> simp at e ⊢ <;> omega, f3]
        · rw [Fin.ext_iff, h₂] at e
          rw [show skipTwo i a = J' by apply Fin.ext; simpa [J', h₂] using e, f2,
            if_neg (by simp [hI, J, Fin.ext_iff]; split_ifs at e <;> simp at e <;> omega),
            if_pos (by simp [hI', J, Fin.ext_iff]; split_ifs at e <;> simp at e <;> omega),
            show I = skipTwo j a by
              apply Fin.ext
              rw [TemperleyLiebB.skipTwo_val, hI]
              split_ifs at e ⊢ <;> simp at e ⊢ <;> omega, f3]
        · rw [e, f3, if_neg Sum.inl_ne_inr, if_neg Sum.inl_ne_inr]
          have h₁ := TemperleyLiebB.skipTwo_val j b
          rw [Fin.ext_iff, h₂, h₁] at e
          exact congrArg Sum.inl (Fin.ext (by split_ifs at e <;> omega)))
  have hne : f (Sum.inr I) ≠ Sum.inr I' := by
    rcases TemperleyLiebB.eq_or_eq_or_exists_skipTwo hj I with e | e | ⟨b, e⟩
    · rw [Fin.ext_iff] at e; simp [hI] at e; omega
    · rw [show I = J' from e, f2]
      simp [J, hI', hI, Fin.ext_iff] at e ⊢; omega
    · rw [e, f3]; exact Sum.inl_ne_inr
  rw [if_neg hne] at key
  exact ⟨Subtype.ext (congrArg Prod.fst key), congrArg Prod.snd key⟩

/-- The cap at `i` on the generator at `i` closes one circle and leaves the cap. -/
theorem cupCap_comp_capDiagram (hi : i + 1 < n) :
    (Diagram.cupCap i hi).comp (capDiagram n i hi) = capDiagram n i hi ∧
      (Diagram.cupCap i hi).loops (capDiagram n i hi) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  have h : (capDiagram (n + 2) i hi).1 (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, hi⟩ :=
    TemperleyLiebB.capAtPartner_inl_left (n := n) (j := i) (by omega)
  exact ⟨Diagram.cupCap_comp_of_bottom_arc i hi _ h, Diagram.cupCap_loops_of_bottom_arc i hi _ h⟩

/-- The cap at `i` on the generator at a neighbouring place `j` is the cap at `j`. -/
theorem cupCap_comp_capDiagram_of_adjacent (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j + 1 = i ∨ i + 1 = j) :
    (Diagram.cupCap j hj).comp (capDiagram n i hi) = capDiagram n j hj ∧
      (Diagram.cupCap j hj).loops (capDiagram n i hi) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  have hi' : i ≤ n := by omega
  have hj' : j ≤ n := by omega
  change (Diagram.cupCap j hj).comp (Diagram.capAt i hi') = Diagram.capAt j hj' ∧
    (Diagram.cupCap j hj).loops (Diagram.capAt i hi') = 0
  obtain ⟨h₁, h₂⟩ := cupAt_comp_capAt hi' hj' hij
  obtain ⟨h₃, h₄⟩ := Diagram.capAt_comp_cupAt j hj'
  rw [← h₃, Diagram.comp_assoc, h₁, Diagram.comp_id]
  refine ⟨rfl, ?_⟩
  have h := Diagram.loops_assoc (Diagram.capAt j hj') (Diagram.cupAt j hj') (Diagram.capAt i hi')
  rw [h₁, h₂, h₄, Diagram.loops_id_right] at h
  omega

end BarNatan
