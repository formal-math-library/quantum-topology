import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairing
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.LinkInvariance
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CanonicalLift
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks

/-!
# Integrating some strands of a chord series

A series of chord diagrams on the strands `C ⊕ S` is read on intervals and symmetrised back; it
integrates along `S` to a scalar series `u` times a chord series on `C` if this lift is Gaussian
along `S` and its integral is `u` times the lift of that series. The relation only depends on the
series with the strands in `S` closed, and it survives placing a further series beside.

## Main definitions and results

* `FiniteTypeFoundations.IntegratesTo`: the relation.
* `FiniteTypeFoundations.eq_canonicalLift`: the lift on intervals is unique.
* `FiniteTypeFoundations.ofOpenSeries_canonicalLift_beside`: the lift of two series side by side.
* `FiniteTypeFoundations.IntegratesTo.congr`: only the closing along `S` counts.
* `FiniteTypeFoundations.IntegratesTo.beside`: a series beside is carried through.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord
open StrandChord.CompletedChordAlgebra (pull)

variable {C S X : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X]

/-- The lift of a series on the strands `C ⊕ S` that cuts the strands at their base points is
Gaussian along `S` with the matrix `L`, and its integral along `S` is `u` times the lift of `y`. -/
structure IntegratesTo (L : Matrix S S ℚ) (Y : CompletedChordAlgebra ℚ (C ⊕ S))
    (u : JacobiSeries ℚ Empty) (y : CompletedChordAlgebra ℚ C) : Prop where
  /-- The lift is Gaussian. -/
  gaussian : IsGaussianAlong L (ofOpenSeries (C ⊕ S) (canonicalLift Y))
  /-- The integral of the lift. -/
  integral : gaussianIntegralAlong L (ofOpenSeries (C ⊕ S) (canonicalLift Y)) =
    JacobiSeries.recolour ℚ Empty.elim u * ofOpenSeries C (canonicalLift y)

omit [Fintype X] [DecidableEq X] in
/-- Closing no strand changes nothing. -/
theorem closeStrands_intervals
    (h : ∀ x : X, skeletonKinds (fun _ : X => false) x = skeletonKinds (fun _ : X => false) x ∨
      (skeletonKinds (fun _ : X => false) x = SiteKind.interval ∧
        skeletonKinds (fun _ : X => false) x = SiteKind.circle))
    (u : TangleSpace ℚ (skeletonKinds fun _ : X => false)) :
    TangleSpace.closeStrands ℚ (skeletonKinds fun _ : X => false)
      (skeletonKinds fun _ : X => false) h u = u := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D => rw [TangleSpace.closeStrands_of]

/-- **The lift on intervals is unique.** -/
theorem eq_canonicalLift {a : CompletedChordAlgebra ℚ X}
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk))}
    (h : IsSymmetrizedLift (fun _ : X => false)
      (completedChordsToJacobi ℚ (fun _ : X => false) a) G) :
    G = canonicalLift a := by
  refine Subtype.ext (funext fun d => intervalEquiv.injective ?_)
  change _ = intervalEquiv (intervalEquiv.symm _)
  rw [LinearEquiv.apply_symm_apply, ← h d]
  exact (closeStrands_intervals (fun _ => Or.inl rfl) _).symm

/-- **The lift of two series side by side is the product of the lifts.** -/
theorem ofOpenSeries_canonicalLift_beside {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (e : Y ⊕ Z ≃ X) (a : CompletedChordAlgebra ℚ Y)
    (b : CompletedChordAlgebra ℚ Z) :
    ofOpenSeries X (canonicalLift (pull ℚ (fun x => (e.symm x).getLeft?) a *
        pull ℚ (fun x => (e.symm x).getRight?) b)) =
      JacobiSeries.recolour ℚ (e ∘ Sum.inl) (ofOpenSeries Y (canonicalLift a)) *
        JacobiSeries.recolour ℚ (e ∘ Sum.inr) (ofOpenSeries Z (canonicalLift b)) := by
  rw [← eq_canonicalLift (isSymmetrizedLift_renamed_sideSeries e (closedX := fun _ => false)
      (fun w => by cases w <;> rfl) (isSymmetrizedLift_canonicalLift (fun _ => false) a)
      (isSymmetrizedLift_canonicalLift (fun _ => false) b)),
    ofOpenSeries_joinPlainSeries_embedPieces e.injective, ofOpenSeries_sideSeries, map_mul,
    JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply]

/-- The lift of the unit is the unit. -/
theorem ofOpenSeries_canonicalLift_one :
    ofOpenSeries X (canonicalLift (1 : CompletedChordAlgebra ℚ X)) = 1 := by
  rw [← eq_canonicalLift (LMOExamples.isSymmetrizedLift_emptySeries fun _ : X => false),
    LMOExamples.ofOpenSeries_emptySeries]

/-- The lift of a renamed series is the renamed lift. -/
theorem ofOpenSeries_canonicalLift_renamed {Y : Type} [Fintype Y] [DecidableEq Y] (e : Y ≃ X)
    (a : CompletedChordAlgebra ℚ Y) :
    ofOpenSeries X (canonicalLift (pull ℚ (fun x => some (e.symm x)) a)) =
      JacobiSeries.recolour ℚ e (ofOpenSeries Y (canonicalLift a)) := by
  have h := ofOpenSeries_canonicalLift_beside ((Equiv.sumEmpty Y Empty).trans e) a 1
  rw [map_one, mul_one, ofOpenSeries_canonicalLift_one, map_one, mul_one] at h
  exact (congrArg (fun f => ofOpenSeries X (canonicalLift (pull ℚ f a)))
    (funext fun x => by simp [Equiv.sumEmpty])).trans h

/-- A series whose coproduct is its square is Gaussian along `S` with the block of `S` of the
coefficients of its chords. -/
theorem isGaussianAlong_canonicalLift_right {a : CompletedChordAlgebra ℚ (C ⊕ S)}
    (hZ : CompletedChordAlgebra.IsComulSquare ℚ a) {Λ : Matrix (C ⊕ S) (C ⊕ S) ℚ} (hΛ : Λ.IsSymm)
    (closed : C ⊕ S → Bool)
    (h1 : ∀ x y, TangleSpace.chordCount ℚ (skeletonKinds closed) x y
      ((completedChordsToJacobi ℚ closed a).1 1) = (if x = y then (1 / 2 : ℚ) else 1) * Λ x y) :
    IsGaussianAlong Λ.toBlocks₂₂ (ofOpenSeries (C ⊕ S) (canonicalLift a)) := by
  have h := isGaussianAlong_canonicalLift_part hZ hΛ closed h1 (Equiv.refl _)
  rwa [Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id, JacobiSeries.recolour_id_apply] at h

variable {L : Matrix S S ℚ} {Y Y' : CompletedChordAlgebra ℚ (C ⊕ S)}
  {u : JacobiSeries ℚ Empty} {y : CompletedChordAlgebra ℚ C}

/-- **Only the closing along `S` counts**, for series Gaussian with one invertible matrix. -/
theorem IntegratesTo.congr (h : IntegratesTo L Y u y) (hdet : L.det ≠ 0)
    (hY' : IsGaussianAlong L (ofOpenSeries (C ⊕ S) (canonicalLift Y')))
    (he : completedChordsToJacobi ℚ (Sum.isRight : C ⊕ S → Bool) Y =
      completedChordsToJacobi ℚ (Sum.isRight : C ⊕ S → Bool) Y') :
    IntegratesTo L Y' u y := by
  refine ⟨hY', (gaussianIntegralAlong_eq_of_symmetrizeClose_eq hdet hY' h.gaussian fun d => ?_).trans
    h.integral⟩
  rw [isSymmetrizedLift_canonicalLift Sum.isRight Y' d,
    isSymmetrizedLift_canonicalLift Sum.isRight Y d, he]

variable {C' D : Type} [Fintype C'] [DecidableEq C'] [Fintype D] [DecidableEq D]

/-- **A series beside is carried through the integral.** -/
theorem IntegratesTo.beside (h : IntegratesTo L Y u y) (b : CompletedChordAlgebra ℚ C')
    (e : C ⊕ C' ≃ D) (e' : (C ⊕ S) ⊕ C' ≃ D ⊕ S)
    (hl : ∀ c, e' (.inl (.inl c)) = .inl (e (.inl c))) (hs : ∀ s, e' (.inl (.inr s)) = .inr s)
    (hr : ∀ x, e' (.inr x) = .inl (e (.inr x))) :
    IntegratesTo L
      (pull ℚ (fun z => (e'.symm z).getLeft?) Y * pull ℚ (fun z => (e'.symm z).getRight?) b) u
      (pull ℚ (fun z => (e.symm z).getLeft?) y * pull ℚ (fun z => (e.symm z).getRight?) b) := by
  have hY : e' ∘ Sum.inl = Sum.map (e ∘ Sum.inl) (Equiv.refl S) :=
    funext fun x => by rcases x with c | s <;> simp [hl, hs]
  have hb : e' ∘ Sum.inr = Sum.inl ∘ (e ∘ Sum.inr) := funext fun x => by simp [hr]
  have hL : L.submatrix (Equiv.refl S) (Equiv.refl S) = L := rfl
  have hg := IsGaussianAlong.recolour (L := L) (e ∘ Sum.inl : C → D) (Equiv.refl S)
    (by rw [hL]; exact h.gaussian)
  have hsplit := ofOpenSeries_canonicalLift_beside e' Y b
  rw [hY, hb, ← JacobiSeries.recolour_recolour_apply (e ∘ Sum.inr) (Sum.inl : D → D ⊕ S), mul_comm] at hsplit
  refine ⟨hsplit ▸ hg.recolour_inl_mul _, ?_⟩
  rw [hsplit, gaussianIntegralAlong_recolour_inl_mul _ hg,
    gaussianIntegralAlong_recolour _ _ (by rw [hL]; exact h.gaussian), hL, h.integral, map_mul,
    JacobiSeries.recolour_recolour_apply, ofOpenSeries_canonicalLift_beside,
    show (e ∘ Sum.inl) ∘ Empty.elim = (Empty.elim : Empty → D) from funext fun x => x.elim]
  ring

end FiniteTypeFoundations

end
