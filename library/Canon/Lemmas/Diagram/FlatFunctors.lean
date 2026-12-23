/-
Dot systems from natural dots on a sequence of categories.
-/
import Canon.Lemmas.Diagram.FlatDots
import Canon.Lemmas.Diagram.StepFunctors

/-!
# Dot systems from natural dots

When the steps of `StepFunctors` are the maxima and minima of flat words, local relations between
the dots and the functors make the operators at the points a dot system, and a natural
transformation in the middle of a word that commutes with what lies above intertwines the
operators outside the middle.  The derived categories of the varieties of Cautis and Kamnitzer
with the transforms of caps and cups are of this kind.

## Main results

* `Diagram.FlatWord.FlatFunctors.isDotSystem`
* `Diagram.FlatWord.FlatFunctors.intertwines_liftNat`
-/

open CategoryTheory

namespace Diagram.FlatWord

/-- The number of strands over a step on `n` strands. -/
abbrev afterStep : Bool × ℕ → ℕ → ℕ
  | (true, _), n => n - 2
  | (false, _), n => n + 2

theorem isPath_cons {s : Bool × ℕ} {w : List (Bool × ℕ)} {k k' : ℕ} (h : IsPath k (s :: w) k') :
    IsPath (afterStep s k) w k' := by
  obtain ⟨_ | _, i⟩ := s <;> exact h.2

/-- A flat word leads to the row at its top. -/
theorem IsPath.lastRow_eq : ∀ {A : List (Bool × ℕ)} {n k : ℕ},
    IsPath n A k → lastRow afterStep A n = k
  | [], _, _, h => h
  | _ :: _, _, _, h => (isPath_cons h).lastRow_eq

universe w v v' u

/-- Functors and dots for the maxima and minima. -/
abbrev FlatFunctors (K : Type w) [CommRing K] (C : ℕ → Type u) [∀ n, Category.{v} (C n)] :=
  StepFunctors.{w, v, v'} K C afterStep

namespace FlatFunctors

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  (F : FlatFunctors.{w, v, v'} K C)

/-- The local relations of the dots. -/
structure IsLocal : Prop extends F.IsCompatible where
  /-- A strand on the left of a step. -/
  left {b i n a} : a < i → IsPath n [(b, i)] (afterStep (b, i) n) → F.StepCarries (b, i) n a a
  /-- A strand on the right of a maximum. -/
  right_max {i n a} : i ≤ a → a + 2 < n → F.StepCarries (true, i) n (a + 2) a
  /-- A strand on the right of a minimum. -/
  right_min {i n a} : i ≤ a → a < n → F.StepCarries (false, i) n a (a + 2)
  /-- The ends of a maximum. -/
  pair_max {i n} : i + 2 ≤ n → ∀ X, (F.step (true, i) n).map ((F.dot n i).app X) =
    (F.step (true, i) n).map ((F.dot n (i + 1)).app X)
  /-- The ends of a minimum. -/
  pair_min {i n} : i ≤ n → ∀ X, (F.dot (n + 2) i).app ((F.step (false, i) n).obj X) =
    (F.dot (n + 2) (i + 1)).app ((F.step (false, i) n).obj X)
  /-- Neighbours have equal squares. -/
  square {n a} : a + 1 < n → ∀ X, (F.dot n a).app X ≫ (F.shift n).map ((F.dot n a).app X) =
    (F.dot n (a + 1)).app X ≫ (F.shift n).map ((F.dot n (a + 1)).app X)

variable {F}

/-- Neighbours on a line of a word have one square. -/
theorem IsLocal.dotAt_square (hF : F.IsLocal) (B : List (Bool × ℕ)) {k a : ℕ} (ha : a + 1 < k) :
    ∀ (A : List (Bool × ℕ)) (n : ℕ), lastRow afterStep A n = k → ∀ X,
      (F.dotAt (A ++ B) n (B.length, a)).app X ≫ (F.dotAt (A ++ B) n (B.length, a)).app X =
        (F.dotAt (A ++ B) n (B.length, a + 1)).app X ≫
          (F.dotAt (A ++ B) n (B.length, a + 1)).app X
  | [], n, hA, X => by
    obtain rfl : n = k := hA
    rw [List.nil_append, StepFunctors.dotAt_comp_bottom, StepFunctors.dotAt_comp_bottom, hF.square ha X]
  | r :: A, n, hA, X => by
    rw [List.cons_append, F.dotAt_above r _ n a (by simp),
      F.dotAt_above r _ n (a + 1) (by simp)]
    exact dotAt_square hF B ha A _ hA _

variable (F) (O : C 0)

/-- The module of a word. -/
abbrev space (w : List (Bool × ℕ)) : Type v' := (F.along w 0).obj O

/-- The operator at a point of a word. -/
def operator (w : List (Bool × ℕ)) (p : ℕ × ℕ) : Module.End K (F.space O w) :=
  ((F.dotAt w 0 p).app O).hom

variable {F O}

/-- **Local relations make a dot system.** -/
theorem isDotSystem (hF : F.IsLocal) : IsDotSystem (F.operator O) where
  comm {w} _ {p q} hp hq := by
    obtain ⟨A, B, k, rfl, hl, -, -⟩ := hp
    obtain ⟨A', B', k', he, hl', -, -⟩ := hq
    exact congrArg ModuleCat.Hom.hom (hF.toIsCompatible.dotAt_comm (A ++ B) 0 q.1 p.1 q.2 p.2
      (by rw [← hl', he]; simp) (by rw [← hl]; simp) O)
  pair {w A B b i} hw he := by
    subst he
    obtain ⟨k, hA, hi, hB⟩ : ∃ k, IsPath 0 A k ∧ IsPath k [(b, i)] (afterStep (b, i) k) ∧
        IsPath (afterStep (b, i) k) B 0 := by
      obtain ⟨k, hA, hB⟩ := isPath_append.1 hw
      cases b <;> exact ⟨k, hA, ⟨hB.1, rfl⟩, hB.2⟩
    refine congrArg ModuleCat.Hom.hom ?_
    cases b
    · refine F.dotAt_eq_append ((false, i) :: B) (by simp) (by simp) (fun X => ?_) A 0 hA.lastRow_eq O
      simp only [Bool.false_eq_true, if_false]
      rw [F.dotAt_above _ B k i le_rfl, F.dotAt_above _ B k (i + 1) le_rfl, F.dotAt_bottom B,
        F.dotAt_bottom B]
      exact congrArg (fun f => (F.along B _).map f ≫ _) (hF.pair_min hi.1 X)
    · refine F.dotAt_eq_append ((true, i) :: B) (by simp) (by simp) (fun X => ?_) A 0 hA.lastRow_eq O
      refine (F.dotAt_bottom ((true, i) :: B) k i X).trans
        (Eq.trans ?_ (F.dotAt_bottom ((true, i) :: B) k (i + 1) X).symm)
      exact congrArg (fun f => (F.along B _).map f ≫ _) (hF.pair_max hi.1 X)
  left {w A B b i a} hw he ha := by
    subst he
    obtain ⟨k, hA, hi⟩ : ∃ k, IsPath 0 A k ∧ IsPath k [(b, i)] (afterStep (b, i) k) := by
      obtain ⟨k, hA, hB⟩ := isPath_append.1 hw
      cases b <;> exact ⟨k, hA, hB.1, rfl⟩
    exact congrArg ModuleCat.Hom.hom (F.dotAt_eq_append ((b, i) :: B) (by simp) (by simp)
      (fun X => F.dotAt_eq_of_carries (b, i) B (hF.left ha hi X)) A 0 hA.lastRow_eq O)
  right {w A B b i a} hw he ha hp := by
    subst he
    obtain ⟨k, hA, hB⟩ := isPath_append.1 hw
    cases b
    · have hak : a < k := by
        simp only [Bool.false_eq_true, if_false] at hp
        exact (isPoint_iff (C := (false, i) :: B) hB).1 hp
      simp only [Bool.false_eq_true, if_false]
      exact congrArg ModuleCat.Hom.hom (F.dotAt_eq_append ((false, i) :: B) (by simp) (by simp)
        (fun X => F.dotAt_eq_of_carries _ B (hF.right_min ha hak X)) A 0 hA.lastRow_eq O)
    · have hak : a + 2 < k := by
        simp only [if_true] at hp
        rw [show A ++ (true, i) :: B = (A ++ [(true, i)]) ++ B by simp] at hp
        have := (isPoint_iff hB.2).1 hp
        omega
      simp only [if_true]
      exact congrArg ModuleCat.Hom.hom (F.dotAt_eq_append ((true, i) :: B) (by simp) (by simp)
        (fun X => F.dotAt_eq_of_carries _ B (hF.right_max ha hak X)) A 0 hA.lastRow_eq O)
  neighbour {w t a} hw hp := by
    obtain ⟨A, B, k, rfl, rfl, hB, ha⟩ := hp
    obtain ⟨k', hA, hB'⟩ := isPath_append.1 hw
    obtain rfl := hB'.left_unique hB
    exact congrArg ModuleCat.Hom.hom (hF.dotAt_square B ha A 0 hA.lastRow_eq O)

/-- **A natural transformation of the middle that keeps the shift and commutes with the dots above
it intertwines the operators outside the middle.** -/
theorem intertwines_liftNat {A M M' B : List (Bool × ℕ)} {k : ℕ} (hA : IsPath 0 A k)
    (e : F.along (M ++ B) k ⟶ F.along (M' ++ B) k)
    (he : ∀ X, e.app ((F.shift k).obj X) ≫ (F.alongShift (M' ++ B) k).hom.app X =
      (F.alongShift (M ++ B) k).hom.app X ≫ e.app X)
    (habove : ∀ t a, t ≤ B.length → ∀ X, e.app X ≫ (F.dotAt (M' ++ B) k (t, a)).app X =
      (F.dotAt (M ++ B) k (t, a)).app X ≫ e.app X) :
    Intertwines (F.operator O) A M M' B ((F.liftNat e A 0 hA.lastRow_eq).app O).hom := by
  refine ⟨fun t a ht _ => congrArg ModuleCat.Hom.hom
    (StepFunctors.liftNat_above e habove A 0 hA.lastRow_eq O t a ht), fun u a hp => ?_⟩
  obtain ⟨A', B', k', he', hl, -, -⟩ := hp
  refine congrArg ModuleCat.Hom.hom (StepFunctors.liftNat_below e he A 0 hA.lastRow_eq O u a ?_)
  have := congrArg List.length he'
  simp only [List.length_append] at this hl
  omega

end FlatFunctors

end Diagram.FlatWord
