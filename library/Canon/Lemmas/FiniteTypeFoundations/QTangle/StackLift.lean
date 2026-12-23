import Canon.Lemmas.FiniteTypeFoundations.Join.JoinSeries
import Canon.Lemmas.FiniteTypeFoundations.Join.SideBySide
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stack

/-!
# Lifts of stacks

The lifts of the values of two diagrams, side by side and joined, lift the value of their stack.
Joining twice is joining once, so a stack of several diagrams needs one joining only.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.IsStack.isSymmetrizedLift`: lifts of a stack.
* `FiniteTypeFoundations.keepLeftPieces`: joining on the right of a disjoint union only.
* `FiniteTypeFoundations.joinPlainSeries_joinPlainSeries`, `sideSeries_joinPlainSeries`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram StrandChord

variable {X Y Z S T U : Type}

/-- Closing no strand changes nothing. -/
theorem closeStrands_self {κ : X → SiteKind}
    (h : ∀ x, κ x = κ x ∨ (κ x = SiteKind.interval ∧ κ x = SiteKind.circle))
    (u : TangleSpace ℚ κ) : TangleSpace.closeStrands ℚ κ κ h u = u := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, ha]
  | hof D => rw [TangleSpace.closeStrands_of]

/-- Lists of pieces, composed. -/
abbrev composePieces (c : S → List T) (d : T → List U) : S → List U :=
  fun s => (c s).flatMap d

/-- **Joining twice is joining once.** -/
theorem joinSpace_joinSpace {κU : U → SiteKind} {κT : T → SiteKind} {κS : S → SiteKind}
    {c : S → List T} {d : T → List U} (hc : IsJoining κT κS c) (hd : IsJoining κU κT d)
    (hcd : IsJoining κU κS (composePieces c d)) (x : TangleSpace ℚ κU) :
    joinSpace ℚ hc (joinSpace ℚ hd x) = joinSpace ℚ hcd x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [joinSpace_of, joinSpace_of, joinSpace_of]
    exact TangleSpace.of_iso (TangleDiagram.Iso.of_same rfl
      (fun _ => List.flatMap_assoc.symm) _ _ _ _ _ _ _ _)

/-- The pieces that keep the components on the left and join those on the right along `c`. -/
def keepLeftPieces (Y : Type) (c : S → List T) : Y ⊕ S → List (Y ⊕ T) :=
  Sum.elim (fun y => [Sum.inl y]) fun s => (c s).map Sum.inr

/-- These pieces join intervals to intervals. -/
theorem isJoining_keepLeftPieces {c : S → List T}
    (hc : IsJoining (skeletonKinds fun _ : T => false) (skeletonKinds fun _ : S => false) c) :
    IsJoining (skeletonKinds fun _ : Y ⊕ T => false) (skeletonKinds fun _ : Y ⊕ S => false)
      (keepLeftPieces Y c) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
  · rintro (y | s)
    · exact List.nodup_singleton _
    · exact (hc.toIsCutting.nodup s).map Sum.inr_injective
  · rintro (y | s) (y' | s') hne z hz hz'
    · exact hne (congrArg Sum.inl (Sum.inl_injective
        ((List.mem_singleton.mp hz).symm.trans (List.mem_singleton.mp hz'))))
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz'
      simp [keepLeftPieces] at hz
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz
      simp [keepLeftPieces] at hz'
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
      obtain ⟨t', ht', e⟩ := List.mem_map.mp hz'
      cases Sum.inr_injective e
      exact hc.toIsCutting.disjoint s s' (fun e => hne (congrArg Sum.inr e)) ht ht'
  · rintro (y | t)
    · exact ⟨Sum.inl y, List.mem_singleton_self _⟩
    · obtain ⟨s, hs⟩ := hc.1.2.2 t
      exact ⟨Sum.inr s, List.mem_map.mpr ⟨t, hs, rfl⟩⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

/-- Joining twice, read among open diagrams. -/
theorem joinPlain_joinPlain {c : S → List T} {d : T → List U}
    (hc : IsJoining (skeletonKinds fun _ : T => false) (skeletonKinds fun _ : S => false) c)
    (hd : IsJoining (skeletonKinds fun _ : U => false) (skeletonKinds fun _ : T => false) d)
    (hcd : IsJoining (skeletonKinds fun _ : U => false) (skeletonKinds fun _ : S => false)
      (composePieces c d))
    (x : TangleSpace ℚ (fun _ : U => SiteKind.asterisk)) :
    joinPlain hc (joinPlain hd x) = joinPlain hcd x := by
  apply (intervalEquiv (X := S)).injective
  rw [intervalEquiv_joinPlain, intervalEquiv_joinPlain, intervalEquiv_joinPlain,
    joinSpace_joinSpace hc hd hcd]

/-- Joining series twice is joining once. -/
theorem joinPlainSeries_joinPlainSeries {c : S → List T} {d : T → List U}
    (hc : IsJoining (skeletonKinds fun _ : T => false) (skeletonKinds fun _ : S => false) c)
    (hd : IsJoining (skeletonKinds fun _ : U => false) (skeletonKinds fun _ : T => false) d)
    (hcd : IsJoining (skeletonKinds fun _ : U => false) (skeletonKinds fun _ : S => false)
      (composePieces c d))
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : U => SiteKind.asterisk))) :
    joinPlainSeries hc (joinPlainSeries hd G) = joinPlainSeries hcd G :=
  Subtype.ext (funext fun n => joinPlain_joinPlain hc hd hcd (G.1 n))

/-- Joining one of two diagrams side by side. -/
theorem sideSpace_joinPlain {c : S → List T}
    (hc : IsJoining (skeletonKinds fun _ : T => false) (skeletonKinds fun _ : S => false) c)
    (a : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk))
    (b : TangleSpace ℚ (fun _ : T => SiteKind.asterisk)) :
    sideSpace a (joinPlain hc b) =
      joinPlain (isJoining_keepLeftPieces hc) (sideSpace a b) := by
  apply (intervalEquiv (X := Y ⊕ S)).injective
  rw [intervalEquiv_joinPlain]
  simp only [sideSpace, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, intervalEquiv_joinPlain]
  generalize intervalEquiv a = A
  generalize intervalEquiv b = B
  induction A using TangleSpace.induction_on with
  | h0 => simp
  | hadd p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | hsmul r p hp => simp only [map_smul, LinearMap.smul_apply, hp]
  | hof D =>
    induction B using TangleSpace.induction_on with
    | h0 => simp
    | hadd p q hp hq => simp only [map_add, hp, hq]
    | hsmul r p hp => simp only [map_smul, hp]
    | hof E =>
      simp only [joinSpace_of, TangleSpace.stack_of_of]
      refine TangleSpace.of_iso (TangleDiagram.Iso.of_same rfl (fun x => ?_) _ _ _ _ _ _ _ _)
      rcases x with y | s
      · have h1 : embedPieces (Sum.inr : S → Y ⊕ S) (Sum.inl y) = [] := by simp [embedPieces]
        have h2 : embedPieces (Sum.inr : T → Y ⊕ T) (Sum.inl y) = [] := by simp [embedPieces]
        simp [TangleDiagram.join, TangleDiagram.stack, keepLeftPieces,
          embedPieces_apply Sum.inl_injective, h1, h2]
        exact List.append_nil _
      · have h1 : embedPieces (Sum.inl : Y → Y ⊕ S) (Sum.inr s) = [] := by simp [embedPieces]
        have h2 : ∀ t, embedPieces (Sum.inl : Y → Y ⊕ T) (Sum.inr t) = [] := fun t => by
          simp [embedPieces]
        simp [TangleDiagram.join, TangleDiagram.stack, keepLeftPieces,
          embedPieces_apply Sum.inr_injective, h1, h2, List.flatMap_map, List.map_flatMap]
        rfl

/-- Joining one of two series side by side. -/
theorem sideSeries_joinPlainSeries {c : S → List T}
    (hc : IsJoining (skeletonKinds fun _ : T => false) (skeletonKinds fun _ : S => false) c)
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk)))
    (H : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : T => SiteKind.asterisk))) :
    sideSeries G (joinPlainSeries hc H) =
      joinPlainSeries (isJoining_keepLeftPieces hc) (sideSeries G H) :=
  Subtype.ext (funext fun n => by
    simp only [sideSeries, joinPlainSeries, map_sum, sideSpace_joinPlain])

namespace QTangleDecomposition

variable {D : QTangleDecomposition X} {A : QTangleDecomposition Y} {B : QTangleDecomposition Z}
  {c : X → List (Y ⊕ Z)}

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
/-- The pieces of a stack joined to intervals. -/
theorem IsStack.isJoiningIntervals (h : D.IsStack A B c) :
    IsJoining (skeletonKinds fun _ : Y ⊕ Z => false) (skeletonKinds fun _ : X => false) c :=
  ⟨h.joining.toIsCutting, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩

/-- **Lifts of the parts, side by side and joined, lift the value of a stack.** -/
theorem IsStack.isSymmetrizedLift (h : D.IsStack A B c) (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (nA : Y → ℕ) (nB : Z → ℕ) (nD : X → ℕ)
    (hnD : ∀ x, nD x = ((c x).map (Sum.elim nA nB)).sum)
    {GA : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk))}
    {GB : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Z => SiteKind.asterisk))}
    (hA : IsSymmetrizedLift A.closed (completedChordsToJacobi ℚ A.closed (A.withNu Φ nA)) GA)
    (hB : IsSymmetrizedLift B.closed (completedChordsToJacobi ℚ B.closed (B.withNu Φ nB)) GB) :
    IsSymmetrizedLift D.closed (completedChordsToJacobi ℚ D.closed (D.withNu Φ nD))
      (joinPlainSeries h.isJoiningIntervals (sideSeries GA GB)) := by
  intro d
  have hside := isSymmetrizedLift_sideSeries A.closed B.closed hA hB d
  rw [h.completedChordsToJacobi_withNu Φ nA nB nD hnD]
  change symmetrizeClose D.closed (joinPlain _ ((sideSeries GA GB).1 d)) = _
  rw [symmetrizeClose_joinPlain _ _ (Sum.elim A.closed B.closed) h.joining, hside,
    completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    ← closeStrands_chordsToJacobi (Sum.elim A.closed B.closed),
    ← closeStrands_joinSpace _ (fun _ => Or.inl rfl) h.isJoining h.joining, closeStrands_self]

end QTangleDecomposition

end FiniteTypeFoundations

end
