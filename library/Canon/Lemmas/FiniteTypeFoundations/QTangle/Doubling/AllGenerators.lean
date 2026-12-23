/-
All generators with their marked strands doubled.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Induction

/-!
# All generators have doubles

A generator without marks is its own double. A crossing of two marked strands is doubled in two
steps, first one strand and then the other. So all diagrams of marked words of slabs have doubles.

## Main results

* `FiniteTypeFoundations.hasDouble`: every generator has a double.
* `FiniteTypeFoundations.isDouble_of_slabWord`: every diagram with the marked strands doubled is a
  double.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull fibreTwist fibreTwist_zero fibreTwist_add
  fibreTwist_single fibrePowers_of_not exponent_induction)
open Autonomous.WordCat (Slab Gen IsPath)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {R : Type*}
  [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

omit [Algebra ℚ R] in
/-- There is no twist when no strand has a copy. -/
theorem fibreTwist_id (χ : (CompletedChordAlgebra R (Fin 2))ˣ) (e : X → ℤ) :
    fibreTwist χ id e = 1 := by
  induction e using exponent_induction with
  | h0 => exact fibreTwist_zero
  | h1 x k e ih =>
    rw [fibreTwist_add, ih, mul_one, fibreTwist_single, fibrePowers_of_not]
    rintro ⟨a, b, h⟩
    exact h.ne (((h.iff a).2 (Or.inl rfl)).trans ((h.iff b).2 (Or.inr rfl)).symm)

/-- A diagram without marks is its own double. -/
theorem QTangleDecomposition.isDouble_self {D : QTangleDecomposition X}
    (hD : ∀ x, D.closed x = false) (χ : (CompletedChordAlgebra R (Fin 2))ˣ)
    {t b : NonAssocWord (Bool × Bool)} (ht : D.top = plainWord t) (hb : D.bottom = plainWord b)
    (ht' : D.top = doubleWord t) (hb' : D.bottom = doubleWord b)
    (h : ∀ x, D.entryPlace x = sourcePlace t b (D.entryPlace x))
    (h' : ∀ x, D.exitPlace x = sourcePlace t b (D.exitPlace x)) : D.IsDouble Φ χ t b D :=
  ⟨ht, hb, ht', hb', hD, hD, id, h, h', by
    rw [fibreTwist_id, Units.val_one, one_mul]
    exact (CompletedChordAlgebra.pull_some R _).symm⟩

/-- Two letters doubled one after the other. -/
theorem source_source (x y : Bool) (i : ℕ) :
    source [(x, true), (y, false)] (source [(x, false), (x, false), (y, true)] i) =
        source [(x, true), (y, true)] i ∧
      source [(x, false), (y, true)] (source [(x, true), (y, false), (y, false)] i) =
        source [(x, true), (y, true)] i := by
  simp only [source, copies, List.length_cons, List.length_nil, if_true, Bool.false_eq_true,
    if_false]
  constructor <;> split_ifs <;> omega

/-- **A crossing of two marked strands.** -/
theorem hasDouble_box_both (h : IsAssociator R Φ) (p s t : Bool) :
    HasDouble h (.box (p, (s, true), (t, true))) := by
  have d₁ : (oneCrossing p (!t) (!s)).IsDouble Φ (turnUnit h) (.of (!t, true) * .of (!s, false))
      (.of (!s, false) * .of (!t, true)) (crossPairLeft p (!s) (!t)) :=
    isDouble_of_slabWord_eq h (W := [⟨[], .box (p, (s, false), (t, true)), []⟩])
      (by simpa using hasDouble_box_right h p s t) (by cases s <;> cases t <;> exact ⟨rfl, rfl⟩)
      (fun _ => rfl) (by cases s <;> cases t <;> rfl) (by cases s <;> cases t <;> rfl) rfl rfl rfl
      rfl
  let t₂ : NonAssocWord (Bool × Bool) := .of (!t, false) * .of (!t, false) * .of (!s, true)
  let b₂ : NonAssocWord (Bool × Bool) := .of (!s, true) * (.of (!t, false) * .of (!t, false))
  obtain ⟨n, D, hw, ht, hb⟩ := exists_slabWord_eq (t := doubleWord t₂) (b := doubleWord b₂)
    (W := doubleGen (.box (p, (s, true), (t, true)))) (by
      cases s <;> cases t <;> exact isPath_doubleGen (.box (p, (_, true), (_, true))))
  have d₂ : (crossPairLeft p (!s) (!t)).IsDouble Φ (turnUnit h) t₂ b₂ D :=
    isDouble_of_slabWord_eq h (W := [⟨[], .box (p, (s, true), (t, false)), [(t, false)]⟩,
        ⟨[(t, false)], .box (p, (s, true), (t, false)), []⟩])
      (by simpa using hasDouble_box_left h p s t)
      (by cases s <;> cases t <;> exact ⟨rfl, rfl, rfl⟩) (fun _ => rfl)
      (by cases s <;> cases t <;> rfl) hw rfl rfl ht hb
  obtain ⟨f₁, e₁, x₁, v₁⟩ := d₁.exists_over
  obtain ⟨f₂, e₂, x₂, v₂⟩ := d₂.exists_over
  have hs : ∀ e, sourcePlace (.of (!t, true) * .of (!s, false)) (.of (!s, false) * .of (!t, true))
      (sourcePlace t₂ b₂ e) =
        sourcePlace (.of (!t, true) * .of (!s, true)) (.of (!s, true) * .of (!t, true)) e := by
    rintro ⟨_ | _, i⟩
    · exact congrArg (Prod.mk _) (source_source (!!s) (!!t) i).2
    · exact congrArg (Prod.mk _) (source_source (!!t) (!!s) i).1
  refine ⟨.of (!t, true) * .of (!s, true), .of (!s, true) * .of (!t, true), 2, n,
    oneCrossing p (!t) (!s), D, ?_, ?_, ?_, hw, rfl, rfl, ht, hb, fun _ => rfl, d₂.arc', f₁ ∘ f₂,
    fun y => ?_, fun y => ?_, ?_⟩
  · cases s <;> cases t <;> rfl
  · cases s <;> cases t <;> rfl
  · cases s <;> cases t <;> rfl
  · rw [Function.comp_apply, e₁, e₂, hs]
  · rw [Function.comp_apply, x₁, x₂, hs]
  · have h₁ : (oneCrossing p (!t) (!s)).halfTurns = 0 := by
      funext x
      cases p <;> cases s <;> cases t <;> revert x <;> decide
    have h₂ : (crossPairLeft p (!s) (!t)).halfTurns = 0 := by
      funext x
      cases p <;> cases s <;> cases t <;> revert x <;> decide
    rw [v₂, v₁, h₁, h₂]
    simp only [fibreTwist_zero, Units.val_one, one_mul, CompletedChordAlgebra.pull_pull]
    rfl

/-- **Every generator has a double.** -/
theorem hasDouble (h : IsAssociator R Φ) : ∀ g : Gen markedSig, HasDouble h g
  | .box (p, (s, false), (t, false)) => by
    refine ⟨.of (!t, false) * .of (!s, false), .of (!s, false) * .of (!t, false), 2, 2,
      oneCrossing p (!t) (!s), oneCrossing p (!t) (!s), ?_, ?_, ?_, ?_,
      QTangleDecomposition.isDouble_self (fun _ => rfl) _ rfl rfl rfl rfl ?_ ?_⟩
    · cases s <;> cases t <;> rfl
    · cases s <;> cases t <;> rfl
    · cases s <;> cases t <;> rfl
    · cases s <;> cases t <;> rfl
    · cases p <;> cases s <;> cases t <;> decide
    · cases p <;> cases s <;> cases t <;> decide
  | .box (p, (s, true), (t, false)) => hasDouble_box_left h p s t
  | .box (p, (s, false), (t, true)) => hasDouble_box_right h p s t
  | .box (p, (s, true), (t, true)) => hasDouble_box_both h p s t
  | .cup (s, true) => hasDouble_cup h s
  | .cap (s, true) => hasDouble_cap h s
  | .cup (s, false) => by
    refine ⟨.of (!s, false) * .of (s, false), 1, 1, 1, oneCup (!s), oneCup (!s), ?_, ?_, ?_, ?_,
      QTangleDecomposition.isDouble_self (fun _ => rfl) _ ?_ rfl ?_ rfl ?_ ?_⟩
    · cases s <;> rfl
    · rfl
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s <;> decide
    · cases s <;> decide
  | .cap (s, false) => by
    refine ⟨1, .of (s, false) * .of (!s, false), 1, 1, oneCap s, oneCap s, ?_, ?_, ?_, ?_,
      QTangleDecomposition.isDouble_self (fun _ => rfl) _ rfl rfl rfl rfl ?_ ?_⟩
    · rfl
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s <;> decide
    · cases s <;> decide

/-- **Every diagram of a marked word with the marked strands doubled is a double** of every diagram
of the word without the marks that has arcs only. -/
theorem isDouble_of_slabWord (h : IsAssociator R Φ) {W : List (Slab markedSig)}
    {t b : NonAssocWord (Bool × Bool)} (hp : IsPath (markedSigns b) W (markedSigns t))
    {D : QTangleDecomposition X} {D' : QTangleDecomposition Y} (hD : ∀ x, D.closed x = false)
    (hw : D.slabWord = W.map plainSlab) (hw' : D'.slabWord = W.flatMap doubleSlab)
    (ht : D.top = plainWord t) (hb : D.bottom = plainWord b) (ht' : D'.top = doubleWord t)
    (hb' : D'.bottom = doubleWord b) : D.IsDouble Φ (turnUnit h) t b D' :=
  isDouble_of_slabWord_eq h (fun s _ => hasDouble h s.gen) hp hD hw hw' ht hb ht' hb'

end FiniteTypeFoundations

end
