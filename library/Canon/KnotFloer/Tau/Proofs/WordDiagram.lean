/-
Grid diagrams of the closures of braid words, labelled by the cycles of the permutation.
-/
import Canon.KnotFloer.Tau.Proofs.LevelBraid
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Grid.StrandLabel
import Canon.Lemmas.Grid.ValidLabelling
import Canon.Lemmas.Perm.CycleCount

/-!
# Labelled diagrams of braid words

A cycle labelling of a permutation numbers its cycles.  Two permutations that differ by a
transposition have labellings of which one is the other followed by a map onto one number fewer.
A labelled grid diagram draws a word with a labelling when its labelled braid is the word with
the labels up to labelled Markov moves; every word has one, and the labels of a word may be
carried along a rotation of the word.

## Main definitions

* `Grid.IsCycleLabelling`, `Grid.Diagram.DrawsWord`

## Main results

* `Grid.IsCycleLabelling.exists_merge`: a transposition that joins two cycles.
* `Grid.Diagram.exists_drawsWord`: every word is drawn.
* `Grid.Diagram.DrawsWord.rotate`: rotations of a word.
-/

open scoped Manifold

open Equiv

namespace Grid

/-- `f` numbers the cycles of `P`. -/
def IsCycleLabelling {s l : ℕ} (P : Perm (Fin s)) (f : Fin s → Fin l) : Prop :=
  Function.Surjective f ∧ ∀ a b, f a = f b ↔ P.SameCycle a b

namespace IsCycleLabelling

variable {s l l' : ℕ} {P : Perm (Fin s)} {f : Fin s → Fin l}

/-- A labelling is constant along the permutation. -/
theorem apply_apply (h : IsCycleLabelling P f) (k : Fin s) : f (P k) = f k :=
  (h.2 _ _).2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl P k))

/-- The labels count the cycles. -/
theorem card_eq (h : IsCycleLabelling P f) :
    Nat.card (Quotient (Perm.SameCycle.setoid P)) = l := by
  have hb : Function.Bijective (Quotient.lift (s := Perm.SameCycle.setoid P) f
      fun a b hab => (h.2 a b).2 hab) := by
    refine ⟨fun x y => ?_, fun t => ?_⟩
    · induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b => exact fun hab => Quotient.sound ((h.2 a b).1 hab)
    · obtain ⟨a, rfl⟩ := h.1 t
      exact ⟨Quotient.mk _ a, rfl⟩
  rw [Nat.card_eq_of_bijective _ hb, Nat.card_fin]

/-- Two labellings of one permutation have as many labels. -/
theorem eq_card (h : IsCycleLabelling P f) {g : Fin s → Fin l'} (hg : IsCycleLabelling P g) :
    l = l' :=
  h.card_eq.symm.trans hg.card_eq

/-- A function that is constant on the cycles factors through a labelling. -/
theorem exists_comp_eq (h : IsCycleLabelling P f) {g : Fin s → Fin l'}
    (hg : ∀ a b, P.SameCycle a b → g a = g b) : ∃ π : Fin l → Fin l', π ∘ f = g :=
  ⟨g ∘ Function.surjInv h.1,
    funext fun a => hg _ _ ((h.2 _ _).1 (Function.surjInv_eq h.1 (f a)))⟩

/-- A labelling gives base slots of the cycles. -/
theorem existsUnique_sameCycle (h : IsCycleLabelling P f) (k : Fin s) :
    ∃! c, P.SameCycle (Function.surjInv h.1 c) k := by
  refine ⟨f k, (h.2 _ _).1 (Function.surjInv_eq h.1 _), fun c hc => ?_⟩
  rw [← (h.2 _ _).2 hc, Function.surjInv_eq h.1]

/-- A labelling of a conjugate. -/
theorem conj (h : IsCycleLabelling P f) (Q : Perm (Fin s)) :
    IsCycleLabelling (Q * P * Q⁻¹) (f ∘ ⇑Q⁻¹) := by
  refine ⟨h.1.comp (Q⁻¹).surjective, fun a b => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, h.2, Perm.sameCycle_conj]

end IsCycleLabelling

/-- Every permutation has a labelling. -/
theorem exists_isCycleLabelling {s : ℕ} (P : Perm (Fin s)) :
    ∃ (l : ℕ) (f : Fin s → Fin l), IsCycleLabelling P f := by
  classical
  exact ⟨_, fun a => Fintype.equivFin _ (Quotient.mk (Perm.SameCycle.setoid P) a),
    (Equiv.surjective _).comp Quotient.mk_surjective,
    fun a b => (Equiv.apply_eq_iff_eq _).trans Quotient.eq⟩

/-- **A transposition of two cycles joins them**: the labels of the joined permutation are those
of the other followed by a map onto one number fewer. -/
theorem IsCycleLabelling.exists_merge {s l l' : ℕ} {P : Perm (Fin s)} {f : Fin s → Fin l}
    (h : IsCycleLabelling P f) {x y : Fin s} (hxy : ¬ P.SameCycle x y) {g : Fin s → Fin l'}
    (hg : IsCycleLabelling (P * swap x y) g) : l = l' + 1 ∧ ∃ π, π ∘ f = g := by
  refine ⟨?_, h.exists_comp_eq fun a b hab => (hg.2 a b).2 ?_⟩
  · rw [← h.card_eq, ← hg.card_eq, Perm.card_cycles_mul_swap_of_not_sameCycle P hxy]
  · have h' : ¬ P.SameCycle (P x) (P y) := fun h' =>
      hxy (Perm.sameCycle_apply_left.1 (Perm.sameCycle_apply_right.1 h'))
    rw [mul_swap_eq_swap_mul]
    exact Perm.sameCycle_setoid_le_swap_mul P (Perm.sameCycle_swap_mul_of_not_sameCycle P h') hab

/-- A transposition of two points of one cycle separates them. -/
theorem not_sameCycle_mul_swap {s : ℕ} {P : Perm (Fin s)} {x y : Fin s} (hxy : x ≠ y)
    (h : P.SameCycle x y) : ¬ (P * swap x y).SameCycle x y := fun h' => by
  have h₁ := Perm.card_cycles_mul_swap_of_sameCycle P h hxy
  have h₂ := Perm.card_cycles_mul_swap_of_sameCycle _ h' hxy
  rw [mul_assoc, swap_mul_self, mul_one] at h₂
  omega

namespace Diagram

variable {n l s : ℕ}

/-- The labelled braid of `G` is the word `u` with the labels `f`, up to labelled Markov moves. -/
def DrawsWord (G : Diagram n) (lab : Fin n → Fin l) (u : List (Fin (s - 1) × Bool))
    (f : Fin s → Fin l) : Prop :=
  (∃ e : G.Component ≃ Fin l, ∀ c, e (G.comp c) = lab c) ∧
    Braid.LMarkovEquiv
      (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord), G.strandLabel lab⟩ :
        (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l))
      ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk u), f⟩

variable {G : Diagram n} {lab : Fin n → Fin l} {u : List (Fin (s - 1) × Bool)}
  {f : Fin s → Fin l}

/-- The labels of the columns are constant on the components. -/
theorem DrawsWord.lab_next (h : G.DrawsWord lab u f) (c : Fin n) : lab (G.next c) = lab c := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  rw [← he, ← he, comp_next]

/-- Every label marks a column. -/
theorem DrawsWord.exists_mark (h : G.DrawsWord lab u f) :
    ∃ m : Fin l → Fin n, ∀ t, lab (m t) = t := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  exact ⟨_, fun t => (G.exists_label_eq e he t).choose_spec⟩

/-- Two diagrams of one word with one labelling are joined by labelled grid moves. -/
theorem DrawsWord.lMoveEquiv (h : G.DrawsWord lab u f) {n' : ℕ} {G' : Diagram n'}
    {lab' : Fin n' → Fin l} (h' : G'.DrawsWord lab' u f) : G.LMoveEquiv lab G' lab' :=
  G.lMoveEquiv_of_lMarkovEquiv G' lab lab' h.lab_next h'.lab_next (h.2.trans h'.2.symm)

/-- **Every labelled word is drawn by a grid diagram.** -/
theorem exists_drawsWord (u : List (Fin (s - 1) × Bool)) {f : Fin s → Fin l}
    (hf : IsCycleLabelling (Braid.strandPerm u) f) (hl : 1 ≤ l) :
    ∃ (n : ℕ) (G : Diagram n) (lab : Fin n → Fin l), G.DrawsWord lab u f := by
  have hC := Braid.ClosedBraid.isClosedBraidFrom_closedBraid u (Function.surjInv hf.1)
    hf.existsUnique_sameCycle
  obtain ⟨n, G, start, hG⟩ := exists_presentsAt_of_smooth hl
    (Braid.ClosedBraid.closedBraid u (Function.surjInv hf.1) hf.existsUnique_sameCycle).toSphere
  obtain ⟨e, he⟩ := hG.exists_labelling
  exact ⟨n, G, fun c => e (G.comp c), ⟨e, fun _ => rfl⟩,
    hG.lMarkovEquiv_closedBraid (fun c => by rw [comp_next]) he hC
      (Knot.Link.IsotopicB.refl _) hf.apply_apply (Function.surjInv_eq hf.1)⟩

/-- **The rotation of a word** carries the labels along its first part. -/
theorem DrawsWord.rotate {a c : List (Fin (s - 1) × Bool)} (h : G.DrawsWord lab (a ++ c) f) :
    G.DrawsWord lab (c ++ a) (f ∘ ⇑(Braid.strandPerm a)⁻¹) := by
  refine ⟨h.1, h.2.trans ?_⟩
  have h₁ := Braid.LMarkovEquiv.conj (Braid.BraidGroup.mk s (FreeGroup.mk a))
    (Braid.BraidGroup.mk s (FreeGroup.mk (a ++ c))) f
  rw [← FreeGroup.mul_mk, map_mul, inv_mul_cancel_left] at h₁
  rw [← FreeGroup.mul_mk, map_mul, ← FreeGroup.mul_mk, map_mul,
    Braid.strandPerm_eq_toPerm_inv, inv_inv]
  exact h₁

end Diagram

/-- Rotations of a word have conjugate permutations. -/
theorem IsCycleLabelling.rotate {s l : ℕ} {a c : List (Fin (s - 1) × Bool)} {f : Fin s → Fin l}
    (h : IsCycleLabelling (Braid.strandPerm (a ++ c)) f) :
    IsCycleLabelling (Braid.strandPerm (c ++ a)) (f ∘ ⇑(Braid.strandPerm a)⁻¹) := by
  have h₁ := h.conj (Braid.strandPerm a)
  rwa [Braid.strandPerm_append, mul_assoc, mul_inv_cancel_right,
    ← Braid.strandPerm_append] at h₁

end Grid
