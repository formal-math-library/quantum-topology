/-
Annuli between circles, each with one closed seam.
-/
import Canon.ClarkMorrisonWalker.Surface

/-!
# Twisted annuli

Between two smoothings without marks whose circles correspond, the surface made of one annulus
over each circle, cut by a closed seam parallel to its ends, with the fringe towards the target.

## Main results

* `Export.TwistedAnnuli.surface`, `Export.TwistedAnnuli.degree_surface`.
-/

noncomputable section

open ClarkMorrisonWalker Sum

namespace Export.TwistedAnnuli

variable {A B : DisorientedSmoothing} [IsEmpty A.Mark] [IsEmpty B.Mark]

/-- The half annulus of a piece of boundary: the seam side `true` is with the target. -/
def piece (e : A.Circle ≃ B.Circle) : BoundaryPiece A B A.Circle → A.Circle × Bool :=
  Sum.elim (·, false) (Sum.elim (e.symm ·, true) id)

/-- There are no intervals. -/
theorem not_intervalStep {Z : Type} (f : EndMark A B → Z) (p q : BoundaryPiece A B Z) :
    ¬ IntervalStep f p q := by
  rintro (⟨x, -⟩ | ⟨x, -⟩)
  exacts [IsEmpty.false (α := A.Mark) (inl x.1), IsEmpty.false (α := B.Mark) (inl x.1)]

/-- Each half annulus has two boundary curves. -/
theorem natCard_curves (e : A.Circle ≃ B.Circle) (r : A.Circle × Bool) :
    Nat.card (BoundaryCurveOf (isEmptyElim : EndMark A B → A.Circle) (piece e) r) = 2 := by
  obtain ⟨l, b⟩ := r
  let q : {p // piece e p = (l, b)} → Bool := fun p => p.1.elim (fun _ => false)
    (Sum.elim (fun _ => false) fun _ => true)
  have hq : Function.Bijective q := by
    refine ⟨?_, fun i => ?_⟩
    · rintro ⟨x | x | ⟨x, i⟩, hx⟩ ⟨y | y | ⟨y, j⟩, hy⟩ h <;>
        cases b <;> simp [piece, q, Prod.ext_iff] at hx hy h ⊢
      all_goals aesop
    · cases i
      · cases b
        · exact ⟨⟨inl l, rfl⟩, rfl⟩
        · exact ⟨⟨inr (inl (e l)), by simp [piece]⟩, rfl⟩
      · exact ⟨⟨inr (inr (l, b)), rfl⟩, rfl⟩
  let c : BoundaryCurveOf (isEmptyElim : EndMark A B → A.Circle) (piece e) (l, b) → Bool :=
    Quot.lift q fun x y h => (not_intervalStep _ _ _ h).elim
  have hc : Function.Bijective c := ⟨fun x y h => by
    induction x using Quot.ind
    induction y using Quot.ind
    exact congrArg (Quot.mk _) (hq.1 h),
    fun i => let ⟨x, hx⟩ := hq.2 i; ⟨Quot.mk _ x, hx⟩⟩
  rw [Nat.card_eq_of_bijective c hc]
  simp

variable [Finite A.Circle]

/-- The annuli, each cut by one closed seam. -/
def surface (e : A.Circle ≃ B.Circle) : DisorientedSurface A B where
  Seam := A.Circle
  Region := A.Circle × Bool
  seamOf := isEmptyElim
  regionOf := piece e
  regionOf_step p q h := (not_intervalStep _ p q h).elim
  euler _ := 0
  dots _ := 0
  seam_ends _ := .inl fun m => isEmptyElim m
  exists_genus r := ⟨0, by rw [natCard_curves e r]; rfl⟩

/-- They have degree zero. -/
theorem degree_surface (e : A.Circle ≃ B.Circle) : (surface e).degree = 0 := by
  have : IsEmpty {m : EndMark A B // m.isEntry = true} := ⟨fun m => isEmptyElim m.1⟩
  simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, surface]

end Export.TwistedAnnuli
