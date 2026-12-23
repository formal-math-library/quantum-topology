/-
Deformations of horizontal chord diagrams and products of generators.
-/
import Canon.ChordDiagram.HorizontalChordDiagram
import Canon.Lemmas.ChordDiagram.Horizontal
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-!
# Deformations of horizontal chord diagrams and words in the chords

A product of a list changes neither when neighbours that commute change places nor, therefore,
under a permutation that keeps the order of every two entries that do not commute.  So equivalent
diagrams with one chord on each level have the same class in the algebra of horizontal chord
diagrams, and every diagram is equivalent to one with one chord on each level.

## Main results

* `ChordDiagram.HorizontalChordDiagram.isEquivalent_iff`: two diagrams are equivalent exactly
  when a bijection of their chords keeps the strands and, for chords with a common strand, the
  order of the heights; `ChordDiagram.HorizontalChordDiagram.setoid`.
* `ChordDiagram.prod_ofFn_eq_of_perm`: products along permutations that only exchange commuting
  entries.
* `ChordDiagram.HorizontalChordDiagram.ofWord_eq_of_isEquivalent`: equivalent words have one
  class.
* `ChordDiagram.HorizontalChordDiagram.exists_isEquivalent_ofWord`: every diagram is equivalent
  to the diagram of a word.
-/

open Set

namespace ChordDiagram

section Monoid

variable {M : Type*} [Monoid M]

/-- An entry that commutes with all entries before it can be moved to the front of a product. -/
theorem prod_ofFn_eq_mul_succAbove {m : ℕ} (f : Fin (m + 1) → M) (p : Fin (m + 1))
    (h : ∀ q < p, Commute (f p) (f q)) :
    (List.ofFn f).prod = f p * (List.ofFn (f ∘ p.succAbove)).prod := by
  induction m with
  | zero => simp [Fin.fin_one_eq_zero p]
  | succ m ih =>
    induction p using Fin.cases with
    | zero => simp [List.ofFn_succ, Function.comp_def]
    | succ p =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ) p fun q hq =>
        h q.succ (Fin.succ_lt_succ_iff.2 hq), List.ofFn_succ, List.prod_cons]
      simp only [Function.comp_def, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      rw [← mul_assoc, ← (h 0 (Fin.succ_pos p)).eq, mul_assoc]

/-- Two products are equal when one list of factors is a permutation of the other under which
every two entries that change their order commute. -/
theorem prod_ofFn_eq_of_perm {m : ℕ} (f g : Fin m → M) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ a, g (σ a) = f a) (hc : ∀ a b, a < b → σ b < σ a → Commute (f a) (f b)) :
    (List.ofFn f).prod = (List.ofFn g).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    set p := σ 0
    have hτ : ∀ a : Fin m, ∃ b, p.succAbove b = σ a.succ := fun a =>
      Fin.exists_succAbove_eq (σ.injective.ne (Fin.succ_ne_zero a))
    choose τ hτ' using hτ
    have hinj : Function.Injective τ := fun a b h =>
      Fin.succ_injective _ (σ.injective (by rw [← hτ', ← hτ', h]))
    set π : Equiv.Perm (Fin m) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
    have hfront : ∀ q < p, Commute (g p) (g q) := fun q hq => by
      obtain ⟨a, rfl⟩ := σ.surjective q
      have ha : 0 < a := Fin.pos_iff_ne_zero.2 fun h => by simp [p, h] at hq
      rw [hσ, hσ]
      exact hc 0 a ha hq
    rw [prod_ofFn_eq_mul_succAbove g p hfront, List.ofFn_succ, List.prod_cons, hσ 0,
      ih (fun i => f i.succ) (g ∘ p.succAbove) π (fun a => by simp [π, hτ', hσ]) fun a b hab hba =>
        hc _ _ (Fin.succ_lt_succ_iff.2 hab) (by
          rw [← hτ', ← hτ']
          exact Fin.succAbove_lt_succAbove_iff.2 hba)]

end Monoid

namespace HorizontalChordDiagram

variable {n : ℕ}

/-- Equivalence is a bijection of the chords that keeps the strands and, for chords with a common
strand, the order of the heights: such a bijection is realised by moving every height at constant
speed, and along a deformation the difference of two such heights keeps its sign. -/
theorem isEquivalent_iff {D E : HorizontalChordDiagram n} :
    D.IsEquivalent E ↔ ∃ e : Fin D.numChords ≃ Fin E.numChords,
      (∀ a, E.strands (e a) = D.strands a) ∧ ∀ a b, (D.strands a).Meets (D.strands b) →
        (D.height a < D.height b ↔ E.height (e a) < E.height (e b)) := by
  constructor
  · rintro ⟨e, H, hs, hc, h0, h1, hsep⟩
    refine ⟨e, hs, fun a b hab => ?_⟩
    rcases eq_or_ne a b with rfl | hne
    · simp
    have hf : ContinuousOn (fun s => H s b - H s a) (Icc (0 : ℝ) 1) :=
      ((continuousOn_pi.1 hc b).sub (continuousOn_pi.1 hc a))
    have hnz : ∀ s ∈ Icc (0 : ℝ) 1, H s b - H s a ≠ 0 := fun s hs' =>
      sub_ne_zero.2 ((hsep s hs').2 a b hne hab).symm
    have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [← h0, ← h1, ← h1]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hcon
      obtain ⟨s, hs', he⟩ := isPreconnected_Icc.intermediate_value hr hl hf
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [not_lt.1 hcon], by linarith⟩)
      exact hnz s hs' he
    · by_contra hcon
      obtain ⟨s, hs', he⟩ := isPreconnected_Icc.intermediate_value hl hr hf
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [not_lt.1 hcon], by linarith⟩)
      exact hnz s hs' he
  · rintro ⟨e, hs, ho⟩
    refine ⟨e, fun s a => (1 - s) * D.height a + s * E.height (e a), hs, ?_, funext fun a => ?_,
      fun a => by ring, fun s hs' => ⟨fun a => ?_, fun a b hne hab heq => ?_⟩⟩
    · exact (continuous_pi fun a => by fun_prop).continuousOn
    · ring
    · exact (convex_Ioo (0 : ℝ) 1) (D.isSeparated.1 a) (E.isSeparated.1 (e a))
        (by linarith [hs'.2]) hs'.1 (by ring)
    · have h1 := D.isSeparated.2 a b hne hab
      have h2 := E.isSeparated.2 (e a) (e b) (e.injective.ne hne) (by rwa [hs, hs])
      have hiff := ho a b hab
      have heq' : (1 - s) * D.height a + s * E.height (e a) =
          (1 - s) * D.height b + s * E.height (e b) := heq
      rcases eq_or_lt_of_le hs'.2 with rfl | hlt
      · exact h2 (by linarith)
      rcases lt_or_gt_of_ne h1 with h | h
      · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h),
          mul_nonneg hs'.1 (sub_nonneg.2 (hiff.1 h).le)]
      · have h' : E.height (e b) < E.height (e a) :=
          (lt_or_gt_of_ne h2).resolve_left fun hh => by linarith [hiff.2 hh]
        nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h), mul_nonneg hs'.1 (sub_nonneg.2 h'.le)]

/-- Equivalence is an equivalence relation. -/
theorem equivalence_isEquivalent : Equivalence (IsEquivalent (n := n)) where
  refl D := isEquivalent_iff.2 ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ => Iff.rfl⟩
  symm {D E} h := by
    obtain ⟨e, hs, ho⟩ := isEquivalent_iff.1 h
    have hs' : ∀ a, D.strands (e.symm a) = E.strands a := fun a => by
      rw [← hs, e.apply_symm_apply]
    refine isEquivalent_iff.2 ⟨e.symm, hs', fun a b hab => ?_⟩
    have := ho (e.symm a) (e.symm b) (by rwa [hs', hs'])
    simpa using this.symm
  trans {D E F} h h' := by
    obtain ⟨e, hs, ho⟩ := isEquivalent_iff.1 h
    obtain ⟨e', hs', ho'⟩ := isEquivalent_iff.1 h'
    refine isEquivalent_iff.2 ⟨e.trans e', fun a => by simp [hs', hs], fun a b hab => ?_⟩
    exact (ho a b hab).trans (ho' _ _ (by rwa [hs, hs]))

/-- The horizontal chord diagrams on `n` strands up to deformation through horizontal diagrams. -/
instance setoid (n : ℕ) : Setoid (HorizontalChordDiagram n) :=
  ⟨IsEquivalent, equivalence_isEquivalent⟩

/-- Chords without a common strand commute in the algebra. -/
theorem commute_ι_of_not_meets (k : Type*) [CommRing k] {c d : Chord n} (h : ¬c.Meets d) :
    Commute (HorizontalAlgebra.ι k c) (HorizontalAlgebra.ι k d) := by
  obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
  obtain ⟨l, m, hlm, rfl⟩ := Chord.exists_eq_mk d
  have h' : ∀ x, x = i ∨ x = j → x ≠ l ∧ x ≠ m := fun x hx =>
    ⟨fun e => h ⟨x, by simpa [Chord.mk] using hx, by simp [Chord.mk, e]⟩,
      fun e => h ⟨x, by simpa [Chord.mk] using hx, by simp [Chord.mk, e]⟩⟩
  exact HorizontalAlgebra.ι_mul_ι_of_disjoint i j l m hij hlm (h' i (Or.inl rfl)).1
    (h' i (Or.inl rfl)).2 (h' j (Or.inr rfl)).1 (h' j (Or.inr rfl)).2

/-- The heights of the diagram of a word decrease along the word. -/
theorem height_ofWord_lt_iff {w : List (Chord n)} {a b : Fin w.length} :
    (ofWord w).height a < (ofWord w).height b ↔ b < a := by
  simp only [ofWord]
  rw [div_lt_div_iff_of_pos_right (by positivity), sub_lt_sub_iff_left, Nat.cast_lt,
    Fin.val_fin_lt]

/-- Words of equivalent diagrams have the same class in the algebra of horizontal chord
diagrams. -/
theorem ofWord_eq_of_isEquivalent (k : Type*) [CommRing k] {w w' : List (Chord n)}
    (h : (ofWord w).IsEquivalent (ofWord w')) :
    HorizontalAlgebra.ofWord k w = HorizontalAlgebra.ofWord k w' := by
  obtain ⟨e, hs, ho⟩ := isEquivalent_iff.1 h
  change Fin w.length ≃ Fin w'.length at e
  have hlen : w.length = w'.length := by simpa using Fintype.card_congr e
  have key : ∀ v : List (Chord n), HorizontalAlgebra.ofWord k v =
      (List.ofFn fun a : Fin v.length => HorizontalAlgebra.ι k (v.get a)).prod := fun v => by
    rw [HorizontalAlgebra.ofWord, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [key, key, List.ofFn_congr hlen.symm]
  refine (prod_ofFn_eq_of_perm _ _ (e.trans (finCongr hlen.symm)) (fun a => ?_)
    fun a b hab hba => ?_).trans rfl
  · show HorizontalAlgebra.ι k _ = HorizontalAlgebra.ι k (w.get a)
    exact congrArg _ (hs a)
  · refine commute_ι_of_not_meets k fun hm => ?_
    have h' := (ho a b hm).not.1 (by rw [height_ofWord_lt_iff]; exact hab.not_gt)
    exact h' (height_ofWord_lt_iff.2 hba)

/-- Every diagram is equivalent to the diagram of a word, with one chord on each level. -/
theorem exists_isEquivalent_ofWord (D : HorizontalChordDiagram n) :
    ∃ w, D.IsEquivalent (ofWord w) := by
  set σ := Tuple.sort (fun a => -D.height a)
  refine ⟨List.ofFn (D.strands ∘ σ), isEquivalent_iff.2
    ⟨σ.symm.trans (finCongr (List.length_ofFn).symm), fun a => ?_, fun a b hab => ?_⟩⟩
  · show (List.ofFn (D.strands ∘ σ)).get (Fin.cast List.length_ofFn.symm (σ.symm a)) = D.strands a
    simp
  have hm : ∀ x y, σ.symm x ≤ σ.symm y → D.height y ≤ D.height x := fun x y hxy => by
    have := Tuple.monotone_sort (fun a => -D.height a) hxy
    simpa [σ] using this
  refine Iff.trans ?_ height_ofWord_lt_iff.symm
  change D.height a < D.height b ↔ σ.symm b < σ.symm a
  refine ⟨fun h => lt_of_not_ge fun hle => (hm a b hle).not_gt h, fun h => ?_⟩
  exact lt_of_le_of_ne (hm b a h.le) (D.isSeparated.2 a b
    (fun e => h.ne' (congrArg σ.symm e)) hab)

end HorizontalChordDiagram

end ChordDiagram
