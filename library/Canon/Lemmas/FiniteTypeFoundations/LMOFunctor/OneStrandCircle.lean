import Canon.FiniteTypeFoundations.LMOFunctor.Invariant
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ClosedRotation
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.CloseInterval
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegral
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.LiftLinking
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ReversedValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Singles
import Canon.Lemmas.StrandChord.ZigzagDoubling

/-!
# A circle of framing `±1` linked with one strand

The circle is cut into the left and the right half of an unknot, the strand runs through the left
half and carries, with it, the twist. Closing everything gives the two parallel components of
the doubled unknot: by the doubling identity of the zigzag the series is `ν⁻¹` on the strand,
`ν` on the circle and the cable of `ν` times the twist. The same identity without twist splits
the cable of `ν`, also when one of its strands is turned.

## Main definitions and results

* `FiniteTypeFoundations.oneStrandCircle`: the series.
* `FiniteTypeFoundations.completedChordsToJacobi_oneStrandCircle`: its closing along the circle.
* `FiniteTypeFoundations.completedChordsToJacobi_turn_pull_nu`: the cable of `ν` on antiparallel
  strands.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue supportedOn_pull SupportedOn)

/-- The series of a circle with framing `ε` around one strand, with one further `ν` on the
circle: the strand and the left half of an unknot with `ε` full twists. -/
def oneStrandCircle (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) :
    CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1) :=
  glue ℚ (![(Sum.inl 0, 0), (Sum.inr 0, 0), (Sum.inr 0, 1)] : Fin 3 → (Fin 1 ⊕ Fin 1) × ℕ)
      ![false, false, true]
      (Φ * pull ℚ (![some 0, some 0, none] : Fin 3 → Option (Fin 1))
          (GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)) *
        Ring.inverse Φ) *
    pull ℚ (Sum.elim (fun _ => none) some) (nu Φ * nu Φ)

namespace OneStrandCircle

/-- The strand, turned if `b` is true, and the circle, which is never turned, as pieces of
themselves. -/
abbrev turn (b : Bool) : CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1) →ₗ[ℚ]
    CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1) :=
  glue ℚ (fun z => (z, 0)) (Sum.elim (fun _ => b) fun _ => false)

/-- A series cabled along both components. -/
abbrev both (a : CompletedChordAlgebra ℚ (Fin 1)) : CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1) :=
  pull ℚ (fun _ => some 0) a

/-- A series on the strand. -/
abbrev onStrand (a : CompletedChordAlgebra ℚ (Fin 1)) : CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1) :=
  pull ℚ (singleStrand (Sum.inl 0)) a

/-- A series on the circle. -/
abbrev onCircle (a : CompletedChordAlgebra ℚ (Fin 1)) : CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1) :=
  pull ℚ (singleStrand (Sum.inr 0)) a

/-- The strand, and the circle in two pieces of which the upper is turned. -/
def foldPieces : Fin 3 → (Fin 1 ⊕ Fin 1) × ℕ :=
  ![(Sum.inl 0, 0), (Sum.inr 0, 0), (Sum.inr 0, 1)]

/-- The strand, and the circle in two pieces of which the lower is turned. -/
def cupPieces : Fin 3 → (Fin 1 ⊕ Fin 1) × ℕ :=
  ![(Sum.inl 0, 0), (Sum.inr 0, 1), (Sum.inr 0, 0)]

/-- Which pieces are turned. -/
def foldTurns : Fin 3 → Bool := ![false, false, true]

/-- Eight pieces: those of `A`, of `F` on two strands and of `B`. -/
def eight (A B : CompletedChordAlgebra ℚ (Fin 3)) (F : CompletedChordAlgebra ℚ (Fin 1)) :
    CompletedChordAlgebra ℚ (Fin 8) :=
  pull ℚ ![some 0, some 1, some 2, none, none, none, none, none] A *
      pull ℚ ![none, none, none, some 0, some 0, none, none, none] F *
    pull ℚ ![none, none, none, none, none, some 0, some 1, some 2] B

/-- A gluing of the eight pieces in which the three groups come one above the other is a product
of three gluings. -/
theorem glue_eight {κ : Type} [DecidableEq κ] [Fintype κ] {p : Fin 8 → κ × ℕ}
    (hp : Function.Injective p) (r : Fin 8 → Bool)
    (h : ∀ a b, (![2, 2, 2, 1, 1, 0, 0, 0] : Fin 8 → ℕ) b < ![2, 2, 2, 1, 1, 0, 0, 0] a →
      (p a).1 = (p b).1 → (p b).2 < (p a).2)
    (A B : CompletedChordAlgebra ℚ (Fin 3)) (F : CompletedChordAlgebra ℚ (Fin 1)) :
    glue ℚ p r (eight A B F) =
      glue ℚ (fun s => p (![0, 1, 2] s)) (fun s => r (![0, 1, 2] s)) A *
          glue ℚ (fun s => p (![3, 4] s)) (fun s => r (![3, 4] s))
            (pull ℚ (![some 0, some 0] : Fin 2 → Option (Fin 1)) F) *
        glue ℚ (fun s => p (![5, 6, 7] s)) (fun s => r (![5, 6, 7] s)) B := by
  have e2 : pull ℚ (![none, none, none, some 0, some 0, none, none, none] :
        Fin 8 → Option (Fin 1)) F =
      pull ℚ ![none, none, none, some 0, some 1, none, none, none]
        (pull ℚ (![some 0, some 0] : Fin 2 → Option (Fin 1)) F) := by
    rw [CompletedChordAlgebra.pull_pull]
    exact congrArg (fun f => pull ℚ f F) (by decide)
  rw [eight, e2, glue_mul_of_below hp r (S := {a | 1 ≤ (![2, 2, 2, 1, 1, 0, 0, 0] : Fin 8 → ℕ) a})
      (T := {b | (![2, 2, 2, 1, 1, 0, 0, 0] : Fin 8 → ℕ) b = 0})
      (fun a ha b hb => h a b (lt_of_eq_of_lt hb ha))
      (SupportedOn.mul ((supportedOn_pull _ A).mono ?_) ((supportedOn_pull _ _).mono ?_))
      ((supportedOn_pull _ B).mono ?_),
    glue_mul_of_below hp r (S := {a | (![2, 2, 2, 1, 1, 0, 0, 0] : Fin 8 → ℕ) a = 2})
      (T := {b | (![2, 2, 2, 1, 1, 0, 0, 0] : Fin 8 → ℕ) b = 1})
      (fun a ha b hb => h a b (by rw [ha, hb]; exact Nat.one_lt_two))
      ((supportedOn_pull _ A).mono ?_) ((supportedOn_pull _ _).mono ?_),
    CompletedChordAlgebra.glue_pull_of_injective (e := ![0, 1, 2]) (by decide) hp,
    CompletedChordAlgebra.glue_pull_of_injective (e := ![3, 4]) (by decide) hp,
    CompletedChordAlgebra.glue_pull_of_injective (e := ![5, 6, 7]) (by decide) hp]
  all_goals
    intro a ha
    revert ha
    fin_cases a <;> simp

/-- The gluing of `A`, the twist and `B` in a row, cut into its eight pieces. -/
theorem glue_foldPieces_mul (A B : CompletedChordAlgebra ℚ (Fin 3))
    (F : CompletedChordAlgebra ℚ (Fin 1)) :
    glue ℚ foldPieces foldTurns (A * pull ℚ ![some 0, some 0, none] F * B) =
      glue ℚ ![(Sum.inl 0, 2), (Sum.inr 0, 2), (Sum.inr 0, 3), (Sum.inl 0, 1), (Sum.inr 0, 1),
          (Sum.inl 0, 0), (Sum.inr 0, 0), (Sum.inr 0, 4)]
        ![false, false, true, false, false, false, false, true] (eight A B F) := by
  have hs : Function.Injective (![(0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (0, 0), (1, 0),
      (2, 0)] : Fin 8 → Fin 3 × ℕ) := by decide
  have e : glue ℚ (![(0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (0, 0), (1, 0), (2, 0)] :
      Fin 8 → Fin 3 × ℕ) (fun _ => false) (eight A B F) =
      A * pull ℚ ![some 0, some 0, none] F * B := by
    rw [glue_eight hs _ (by decide)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · conv_lhs => rw [← CompletedChordAlgebra.pull_some ℚ A]
      exact glue_pull_eq_self ℚ
        (p := fun s => (![(0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (0, 0), (1, 0), (2, 0)] :
          Fin 8 → Fin 3 × ℕ) (![0, 1, 2] s))
        (by decide) (fun _ => false) (e := id) (f := some) (fun _ _ => by simp [eq_comm])
        (fun _ => rfl) (by decide) A
    · have h := congrArg (pull ℚ (![some 0, some 1, none] : Fin 3 → Option (Fin 2)))
        (glue_pull_eq_self ℚ (p := fun s : Fin 2 => (s, 1)) (by decide) (fun _ => false) (e := id)
          (f := some) (fun _ _ => by simp [eq_comm]) (fun _ => rfl) (fun _ => rfl)
          (pull ℚ (![some 0, some 0] : Fin 2 → Option (Fin 1)) F))
      rw [CompletedChordAlgebra.pull_some, CompletedChordAlgebra.pull_glue_of_injective
        (e := ![0, 1]) (by decide) (by decide), CompletedChordAlgebra.pull_pull] at h
      refine Eq.trans ?_ (h.trans (congrArg (fun f => pull ℚ f F) (by decide)))
      exact congrArg₂ (fun p r => glue ℚ p r _) (by decide) rfl
    · conv_lhs => rw [← CompletedChordAlgebra.pull_some ℚ B]
      exact glue_pull_eq_self ℚ
        (p := fun s => (![(0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (0, 0), (1, 0), (2, 0)] :
          Fin 8 → Fin 3 × ℕ) (![5, 6, 7] s))
        (by decide) (fun _ => false) (e := id) (f := some) (fun _ _ => by simp [eq_comm])
        (fun _ => rfl) (by decide) B
  rw [← e]
  exact CompletedChordAlgebra.glue_glue ℚ hs (by decide) _ _ (by decide) (by decide) (by decide)
    (by decide) _

/-- The product of the two folds and the twist on both components, in eight pieces. -/
theorem fold_mul_both_mul_cup (A B : CompletedChordAlgebra ℚ (Fin 3))
    (F : CompletedChordAlgebra ℚ (Fin 1)) :
    glue ℚ foldPieces foldTurns A * both F * glue ℚ cupPieces foldTurns B =
      glue ℚ ![(Sum.inl 0, 2), (Sum.inr 0, 3), (Sum.inr 0, 4), (Sum.inl 0, 1), (Sum.inr 0, 2),
          (Sum.inl 0, 0), (Sum.inr 0, 1), (Sum.inr 0, 0)]
        ![false, false, true, false, false, false, false, true] (eight A B F) := by
  rw [glue_eight (by decide) _ (by decide)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact CompletedChordAlgebra.glue_congr_of_supportedOn (S := Set.univ) (by decide) (by decide)
      (fun a _ => by revert a; decide) (fun a _ b _ => by revert a b; decide)
      (fun a _ => by revert a; decide) fun _ => ChordAlgebra.mem_supportedOn_univ _
  · have h := congrArg
      (pull ℚ (Sum.elim (fun _ => some 0) fun _ => some 1 : Fin 1 ⊕ Fin 1 → Option (Fin 2)))
      (glue_pull_eq_self ℚ (p := fun s : Fin 2 => (s, if s = 0 then 1 else 2)) (by decide)
        (fun _ => false) (e := id) (f := some) (fun _ _ => by simp [eq_comm]) (fun _ => rfl)
        (fun _ => rfl) (pull ℚ (![some 0, some 0] : Fin 2 → Option (Fin 1)) F))
    rw [CompletedChordAlgebra.pull_some, CompletedChordAlgebra.pull_glue_of_injective
      (e := ![Sum.inl 0, Sum.inr 0]) (by decide) (by decide), CompletedChordAlgebra.pull_pull] at h
    refine Eq.trans (congrArg (fun f => pull ℚ f F) (by decide)) (h.symm.trans ?_)
    exact congrArg₂ (fun p r => glue ℚ p r _) (by decide) (by decide)
  · exact CompletedChordAlgebra.glue_congr_of_supportedOn (S := Set.univ) (by decide) (by decide)
      (fun a _ => by revert a; decide) (fun a _ b _ => by revert a b; decide)
      (fun a _ => by revert a; decide) fun _ => ChordAlgebra.mem_supportedOn_univ _

/-- **On circles the row is the product of the folds and the twist**: the pieces come in the
same cyclic order, also when the strand is turned. -/
theorem completedChordsToJacobi_turn_fold (b : Bool) (A B : CompletedChordAlgebra ℚ (Fin 3))
    (F : CompletedChordAlgebra ℚ (Fin 1)) :
    completedChordsToJacobi ℚ (fun _ => true)
        (turn b (glue ℚ foldPieces foldTurns (A * pull ℚ ![some 0, some 0, none] F * B))) =
      completedChordsToJacobi ℚ (fun _ => true)
        (turn b (glue ℚ foldPieces foldTurns A * both F * glue ℚ cupPieces foldTurns B)) := by
  have hid : Function.Injective fun z : Fin 1 ⊕ Fin 1 => (z, 0) := fun a c h => (Prod.mk.inj h).1
  rw [glue_foldPieces_mul, fold_mul_both_mul_cup]
  cases b
  · rw [turn, CompletedChordAlgebra.glue_glue ℚ (by decide) hid _ _
        (q := ![(Sum.inl 0, 2), (Sum.inr 0, 2), (Sum.inr 0, 3), (Sum.inl 0, 1), (Sum.inr 0, 1),
          (Sum.inl 0, 0), (Sum.inr 0, 0), (Sum.inr 0, 4)])
        (t := ![false, false, true, false, false, false, false, true])
        (by decide) (by decide) (by decide) (by decide),
      CompletedChordAlgebra.glue_glue ℚ (by decide) hid _ _
        (q := ![(Sum.inl 0, 2), (Sum.inr 0, 3), (Sum.inr 0, 4), (Sum.inl 0, 1), (Sum.inr 0, 2),
          (Sum.inl 0, 0), (Sum.inr 0, 1), (Sum.inr 0, 0)])
        (t := ![false, false, true, false, false, false, false, true])
        (by decide) (by decide) (by decide) (by decide)]
    exact completedChordsToJacobi_glue_rotate (fun _ => rfl) (by decide) (by decide)
      (Sum.elim (fun _ => [5, 3, 0]) fun _ => [6, 4, 1, 2, 7])
      (Sum.elim (fun _ => [5, 3, 0]) fun _ => [7, 6, 4, 1, 2])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _
  · rw [turn, CompletedChordAlgebra.glue_glue ℚ (by decide) hid _ _
        (q := ![(Sum.inl 0, 0), (Sum.inr 0, 2), (Sum.inr 0, 3), (Sum.inl 0, 1), (Sum.inr 0, 1),
          (Sum.inl 0, 2), (Sum.inr 0, 0), (Sum.inr 0, 4)])
        (t := ![true, false, true, true, false, true, false, true])
        (by decide) (by decide) (by decide) (by decide),
      CompletedChordAlgebra.glue_glue ℚ (by decide) hid _ _
        (q := ![(Sum.inl 0, 0), (Sum.inr 0, 3), (Sum.inr 0, 4), (Sum.inl 0, 1), (Sum.inr 0, 2),
          (Sum.inl 0, 2), (Sum.inr 0, 1), (Sum.inr 0, 0)])
        (t := ![true, false, true, true, false, true, false, true])
        (by decide) (by decide) (by decide) (by decide)]
    exact completedChordsToJacobi_glue_rotate (fun _ => rfl) (by decide) (by decide)
      (Sum.elim (fun _ => [0, 3, 5]) fun _ => [6, 4, 1, 2, 7])
      (Sum.elim (fun _ => [0, 3, 5]) fun _ => [7, 6, 4, 1, 2])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _

/-- Series with one closing of both components have one closing of the circle. -/
theorem completedChordsToJacobi_isRight_of_all {u v : CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1)}
    (h : completedChordsToJacobi ℚ (fun _ => true) u =
      completedChordsToJacobi ℚ (fun _ => true) v) :
    completedChordsToJacobi ℚ Sum.isRight u = completedChordsToJacobi ℚ Sum.isRight v := by
  refine Subtype.ext (funext fun d => closeStrands_injective_of_circles (k := ℚ)
    (κ := skeletonKinds Sum.isRight) (κ' := skeletonKinds fun _ : Fin 1 ⊕ Fin 1 => true)
    (s := Sum.inl 0) rfl rfl ?_ (fun t => ?_) ?_)
  · rintro (t | t) ht
    · exact absurd (congrArg Sum.inl (Subsingleton.elim t 0)) ht
    · exact ⟨rfl, rfl⟩
  · rcases t with t | t
    exacts [Or.inr ⟨rfl, rfl⟩, Or.inl rfl]
  · rw [closeStrands_completedChordsToJacobi_of_closed,
      closeStrands_completedChordsToJacobi_of_closed, h]

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
include hΦ hG

/-- The zigzag inverts `ν`. -/
theorem zigzag_mul_nu : StrandChord.zigzag ℚ Φ * nu Φ = 1 := by
  rw [← (isUnit_zigzag hΦ).mul_left_inj, mul_assoc, Relations.nu_mul_zigzag_eq_one hΦ hG, mul_one,
    one_mul]

/-- The folds of the associator against `ν` on both components. -/
theorem nu_mul_folds :
    onStrand (nu Φ) * (onCircle (nu Φ) *
        (glue ℚ cupPieces foldTurns (Ring.inverse Φ) * glue ℚ foldPieces foldTurns Φ)) =
      both (nu Φ) := by
  let g : Fin 1 ⊕ Fin 1 → Option (Fin 2) := Sum.elim (fun _ => some 0) fun _ => some 1
  have hcap : glue ℚ foldPieces foldTurns Φ = pull ℚ g (capFold ℚ Φ) := by
    rw [capFold, CompletedChordAlgebra.pull_glue_of_injective (e := ![Sum.inl 0, Sum.inr 0])
      (by decide) (by decide)]
    exact congrArg₂ (fun p r => glue ℚ p r _) (by decide) (by decide)
  have hinv : Ring.inverse Φ = CompletedChordAlgebra.permute ℚ (Equiv.swap 0 2) Φ := by
    rw [← hΦ.val_unit, Ring.inverse_unit]
    rfl
  have hcup : glue ℚ cupPieces foldTurns (Ring.inverse Φ) = pull ℚ g (cupFold ℚ Φ) := by
    rw [cupFold, hinv, CompletedChordAlgebra.pull_glue_of_injective (e := ![Sum.inl 0, Sum.inr 0])
      (by decide) (by decide)]
    exact congrArg₂ (fun p r => glue ℚ p r _) (by decide) (by decide)
  have hnz := zigzag_mul_nu hΦ hG
  have hd := congrArg (fun u => pull ℚ g u * both (nu Φ)) (cupFold_mul_capFold hΦ)
  simp only [map_mul, CompletedChordAlgebra.pull_pull, mul_assoc] at hd
  rw [show (fun c => (g c).bind ![some (0 : Fin 1), some 0]) = fun _ => some 0 from by decide,
    show (fun c => (g c).bind ![some (0 : Fin 1), none]) = singleStrand (Sum.inl 0) from by
      funext c; rcases c with c | c <;> simp [g, singleStrand, Subsingleton.elim c 0],
    show (fun c => (g c).bind ![none, some (0 : Fin 1)]) = singleStrand (Sum.inr 0) from by
      funext c; rcases c with c | c <;> simp [g, singleStrand, Subsingleton.elim c 0],
    ← map_mul, hnz, map_one, mul_one] at hd
  rw [hcup, hcap, hd]
  simp only [← mul_assoc]
  rw [mul_assoc (onStrand _) (onCircle _),
    (QTangleDecomposition.commute_completed_pull_single (Sum.inr 0) (nu Φ) (pull ℚ _ _)).eq,
    ← mul_assoc, ← map_mul, Relations.nu_mul_zigzag_eq_one hΦ hG, map_one, one_mul, ← map_mul,
    Relations.nu_mul_zigzag_eq_one hΦ hG, map_one, one_mul]

/-- A series on single components passes the turning. -/
theorem turn_nu_mul (b : Bool) (u : CompletedChordAlgebra ℚ (Fin 1 ⊕ Fin 1)) :
    turn b (onStrand (nu Φ) * (onCircle (nu Φ) * u)) =
      onStrand (nu Φ) * (onCircle (nu Φ) * turn b u) := by
  have hnu : ∀ r, glue ℚ (fun i : Fin 1 => (i, 0)) (fun _ => r) (nu Φ) = nu Φ := by
    rintro (_ | _)
    exacts [CompletedChordAlgebra.glue_self ℚ _ _, FiniteTypeFoundations.turn_nu hΦ hG]
  rw [turn, QTangleDecomposition.glue_turn_pull_single_mul,
    QTangleDecomposition.glue_turn_pull_single_mul, hnu, hnu]

/-- **The row with `ν` on both components closes like the cable of `ν` times the twist.** -/
theorem completedChordsToJacobi_nu_row (b : Bool) (F : CompletedChordAlgebra ℚ (Fin 1)) :
    completedChordsToJacobi ℚ Sum.isRight (turn b (onStrand (nu Φ) * (onCircle (nu Φ) *
        glue ℚ foldPieces foldTurns (Φ * pull ℚ ![some 0, some 0, none] F * Ring.inverse Φ)))) =
      completedChordsToJacobi ℚ Sum.isRight (turn b (both (nu Φ * F))) := by
  refine completedChordsToJacobi_isRight_of_all ?_
  have hF : ∀ w, Commute (both F) w := fun w => by
    have h := CompletedChordAlgebra.commute_pull_pull_of_fibre ℚ
      (fun _ : Fin 1 ⊕ Fin 1 => some (0 : Fin 1)) some 0 (fun _ _ => rfl) F w
    rwa [CompletedChordAlgebra.pull_some] at h
  rw [turn_nu_mul hΦ hG, completedChordsToJacobi_single_congr _ _
    (completedChordsToJacobi_single_congr _ _ (completedChordsToJacobi_turn_fold b Φ _ F)),
    ← (hF _).eq, completedChordsToJacobi_single_congr _ _ (completedChordsToJacobi_single_congr _ _
      (completedChordsToJacobi_turn_mul_comm (fun _ => rfl) _ _ _)),
    ← turn_nu_mul hΦ hG, show both (nu Φ * F) = both (nu Φ) * both F from map_mul _ _ _,
    ← nu_mul_folds hΦ hG]
  simp only [mul_assoc, (hF (glue ℚ foldPieces foldTurns Φ)).eq]

end OneStrandCircle

open OneStrandCircle

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
include hΦ hG

/-- **The cable of `ν` on antiparallel strands splits on a circle.** -/
theorem completedChordsToJacobi_turn_pull_nu :
    completedChordsToJacobi ℚ Sum.isRight (turn true (both (nu Φ))) =
      completedChordsToJacobi ℚ Sum.isRight (onStrand (nu Φ) * onCircle (nu Φ)) := by
  have h := completedChordsToJacobi_nu_row hΦ hG true 1
  rw [map_one, mul_one, mul_one, Ring.mul_inverse_cancel Φ (hΦ.val_unit ▸ Units.isUnit _),
    CompletedChordAlgebra.glue_one (by decide), turn_nu_mul hΦ hG, turn,
    CompletedChordAlgebra.glue_one fun a b h => (Prod.mk.inj h).1, mul_one] at h
  exact h.symm

/-- **The closing of the series along the circle.** -/
theorem completedChordsToJacobi_oneStrandCircle (ε : ℤ) :
    completedChordsToJacobi ℚ Sum.isRight (oneStrandCircle Φ ε) =
      completedChordsToJacobi ℚ Sum.isRight (onStrand (StrandChord.zigzag ℚ Φ) *
        (onCircle (nu Φ) * both (nu Φ *
          GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)))) := by
  set F := GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)
  have hnz := zigzag_mul_nu hΦ hG
  have hid : ∀ u, turn false u = u := fun u => by
    conv_lhs => rw [← CompletedChordAlgebra.pull_some ℚ u]
    exact glue_pull_eq_self ℚ (fun a b h => (Prod.mk.inj h).1) _ (e := id)
      (fun _ _ => by simp [eq_comm]) (fun z => by cases z <;> rfl) (fun _ => rfl) u
  have hrow := completedChordsToJacobi_nu_row hΦ hG false F
  rw [hid, hid] at hrow
  rw [← completedChordsToJacobi_single_congr _ _ (completedChordsToJacobi_single_congr _ _ hrow)]
  refine congrArg _ ?_
  rw [oneStrandCircle, show (Sum.elim (fun _ => none) some : Fin 1 ⊕ Fin 1 → Option (Fin 1)) =
    singleStrand (Sum.inr 0) from funext fun c => by
      rcases c with c | c <;> simp [singleStrand, Subsingleton.elim c 0]]
  rw [← (QTangleDecomposition.commute_completed_pull_single _ _ (glue ℚ _ _ _)).eq, ← mul_assoc,
    ← mul_assoc, ← mul_assoc,
    mul_assoc (onStrand _) (onCircle _), (QTangleDecomposition.commute_completed_pull_single _ _
      (onStrand (nu Φ))).eq, ← mul_assoc, ← map_mul, hnz, map_one, one_mul, ← map_mul]
  rfl

end FiniteTypeFoundations

end
