import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OpenSeriesGaussian

/-!
# The lift that cuts the circles at their base points

A series of chord diagrams read on intervals and symmetrised back lifts its reading on any
skeleton. If the coproduct of the series is its square, this lift is Gaussian along all the
colours, hence along any set of them, with the coefficients of the chords in degree one.

## Main definitions and results

* `FiniteTypeFoundations.canonicalLift`, `isSymmetrizedLift_canonicalLift`.
* `FiniteTypeFoundations.isGaussianAlong_canonicalLift`: Gaussian along all colours.
* `FiniteTypeFoundations.isGaussianAlong_canonicalLift_part`: Gaussian along some.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The series of open diagrams that symmetrises to a series of chord diagrams read on
intervals. -/
def canonicalLift (a : CompletedChordAlgebra ℚ X) :
    GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk)) :=
  ⟨fun d => intervalEquiv.symm ((completedChordsToJacobi ℚ (fun _ : X => false) a).1 d),
    fun d => intervalEquiv_symm_mem_degreePart ((completedChordsToJacobi ℚ _ a).2 d)⟩

/-- **It is a lift** on every skeleton. -/
theorem isSymmetrizedLift_canonicalLift (closed : X → Bool) (a : CompletedChordAlgebra ℚ X) :
    IsSymmetrizedLift closed (completedChordsToJacobi ℚ closed a) (canonicalLift a) := by
  intro d
  change TangleSpace.closeStrands ℚ (skeletonKinds fun _ : X => false) (skeletonKinds closed)
    (fun x => by cases h : closed x <;> simp [skeletonKinds, h])
    (intervalEquiv (intervalEquiv.symm _)) = _
  rw [LinearEquiv.apply_symm_apply, completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    closeStrands_chordsToJacobi]

/-- Closing strands keeps the coefficients of single chords. -/
theorem chordCount_closeStrands {κ κ' : X → SiteKind}
    (h : ∀ x, κ' x = κ x ∨ (κ x = SiteKind.interval ∧ κ' x = SiteKind.circle)) (a b : X)
    (u : TangleSpace ℚ κ) :
    TangleSpace.chordCount ℚ κ' a b (TangleSpace.closeStrands ℚ κ κ' h u) =
      TangleSpace.chordCount ℚ κ a b u := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D => rw [TangleSpace.closeStrands_of, TangleSpace.chordCount_of, TangleSpace.chordCount_of]

/-- Renaming the strands renames the chords. -/
theorem chordCount_joinSpace_embedPieces {Y : Type} [Fintype Y] [DecidableEq Y] (e : Y ≃ X)
    (a b : Y) (u : TangleSpace ℚ (skeletonKinds fun _ : Y => false)) :
    TangleSpace.chordCount ℚ (skeletonKinds fun _ : X => false) (e a) (e b)
        (joinSpace ℚ (isJoining_embedPieces e) u) =
      TangleSpace.chordCount ℚ (skeletonKinds fun _ : Y => false) a b u := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    rw [joinSpace_of, TangleSpace.chordCount_of, TangleSpace.chordCount_of]
    have hn : ∀ y, (D.join (embedPieces e) (isJoining_embedPieces e).toIsCutting).numLegs (e y) =
        D.numLegs y := fun y => by
      change ((embedPieces e (e y)).flatMap D.legs).length = (D.legs y).length
      rw [embedPieces_apply e.injective, List.flatMap_singleton]
    have hf : ∀ y, TangleSpace.chordFeet (e a) (e b) (e y) = TangleSpace.chordFeet a b y :=
      fun y => by simp [TangleSpace.chordFeet, e.injective.eq_iff]
    refine if_congr (and_congr Iff.rfl ⟨fun h => funext fun y => ?_, fun h => funext fun x => ?_⟩)
      rfl rfl
    · rw [← hn, h, hf]
    · obtain ⟨y, rfl⟩ := e.surjective x
      rw [hn, h, hf]

variable {a : CompletedChordAlgebra ℚ X} {Λ : Matrix X X ℚ}
  (hZ : CompletedChordAlgebra.IsComulSquare ℚ a) (hΛ : Λ.IsSymm) (closed : X → Bool)
  (h1 : ∀ x y, TangleSpace.chordCount ℚ (skeletonKinds closed) x y
    ((completedChordsToJacobi ℚ closed a).1 1) = (if x = y then (1 / 2 : ℚ) else 1) * Λ x y)
include hZ hΛ h1

/-- **The lift is Gaussian along all colours.** -/
theorem isGaussianAlong_canonicalLift {C : Type} :
    IsGaussianAlong Λ
      (JacobiSeries.recolour ℚ (Sum.inr : X → C ⊕ X) (ofOpenSeries X (canonicalLift a))) := by
  set e := Fintype.equivFin X with he
  set Z := CompletedChordAlgebra.pull ℚ (fun i => some (e.symm i)) a with hZdef
  have hchord : ∀ d, (completedChordsToJacobi ℚ (fun _ => false) Z).1 d =
      joinSpace ℚ (isJoining_embedPieces e)
        ((completedChordsToJacobi ℚ (fun _ => false) a).1 d) := fun d => by
    rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply, hZdef,
      CompletedChordAlgebra.component_pull,
      chordsToJacobi_pull_embed e.injective fun x y => by
        rw [Option.some.injEq, Equiv.symm_apply_eq, eq_comm]]
  have hΛ' : (Λ.submatrix e.symm e.symm).IsSymm := hΛ.submatrix _
  have hG := isGaussianAlong_openSeries (C := C) (hZ.pull _) hΛ' fun i j => by
    have h := h1 (e.symm i) (e.symm j)
    rw [completedChordsToJacobi_apply, ← closeStrands_chordsToJacobi closed,
      chordCount_closeStrands, ← completedChordsToJacobi_apply] at h
    have hij := chordCount_joinSpace_embedPieces e (e.symm i) (e.symm j)
      ((completedChordsToJacobi ℚ (fun _ => false) a).1 1)
    rw [e.apply_symm_apply, e.apply_symm_apply, ← hchord, h] at hij
    rw [hij, Aarhus.strutScalar, submatrix_apply]
    by_cases hij' : i = j <;> simp [hij', e.symm.injective.eq_iff, div_eq_inv_mul]
  have hopen : openSeries (completedChordsToJacobi ℚ (fun _ => false) Z) =
      JacobiSeries.recolour ℚ e (ofOpenSeries X (canonicalLift a)) := by
    rw [← ofOpenSeries_joinPlainSeries_embedPieces e.injective, openSeries]
    refine congrArg (ofOpenSeries _) (Subtype.ext (funext fun d => ?_))
    apply intervalEquiv.injective
    change intervalEquiv (intervalEquiv.symm _) = intervalEquiv (joinPlain _ (intervalEquiv.symm _))
    rw [intervalEquiv_joinPlain, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hchord]
  rw [hopen, JacobiSeries.recolour_recolour_apply] at hG
  have h := IsGaussianAlong.recolour (L := Λ) (id : C → C) e.symm hG
  rw [JacobiSeries.recolour_recolour_apply] at h
  refine (congrArg (fun u => IsGaussianAlong Λ (JacobiSeries.recolour ℚ u _))
    (funext fun x => ?_)).mp h
  simp

/-- **The lift is Gaussian along some of the colours**, the others being kept. -/
theorem isGaussianAlong_canonicalLift_part {T S : Type} [Fintype T] [DecidableEq T]
    [Fintype S] [DecidableEq S] (e : X ≃ T ⊕ S) :
    IsGaussianAlong (Λ.submatrix e.symm e.symm).toBlocks₂₂
      (JacobiSeries.recolour ℚ e (ofOpenSeries X (canonicalLift a))) := by
  have hA := isGaussianAlong_canonicalLift hZ hΛ closed h1 (C := Empty)
  have h := IsGaussianAlong.recolour (L := Λ.submatrix e.symm e.symm) (id : Empty → Empty) e
    (by rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]; exact hA)
  rw [← fromBlocks_toBlocks (Λ.submatrix e.symm e.symm)] at h
  have hsymm : (Λ.submatrix e.symm e.symm).toBlocks₂₁ =
      (Λ.submatrix e.symm e.symm).toBlocks₁₂ᵀ := by
    ext i j
    exact (hΛ.submatrix e.symm).apply _ _
  rw [hsymm] at h
  have h' := IsGaussianAlong.recolour (L := (Λ.submatrix e.symm e.symm).toBlocks₂₂)
    (Sum.elim Empty.elim id : Empty ⊕ T → T) (Equiv.refl S)
    (by rw [Equiv.coe_refl, submatrix_id_id]; exact isGaussianAlong_block h)
  simp only [JacobiSeries.recolour_recolour_apply] at h'
  refine (congrArg (fun u => IsGaussianAlong _ (JacobiSeries.recolour ℚ u _))
    (funext fun x => ?_)).mp h'
  rcases hx : e x with t | s <;> simp [hx]

end FiniteTypeFoundations

end
