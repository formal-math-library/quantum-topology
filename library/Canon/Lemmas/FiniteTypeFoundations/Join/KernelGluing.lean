import Canon.Lemmas.FiniteTypeFoundations.Join.ChordKernel
import Canon.Lemmas.FiniteTypeFoundations.Join.OrderingPerms

/-!
# Joining after symmetrisation is gluing into the chord kernel

Putting the legs of each colour in all orders on intervals of their own, averaging, and joining
the intervals is gluing the diagram into its chord kernel, divided by the factorials of the
numbers of legs.

## Main definitions and results

* `FiniteTypeFoundations.kernelGluing`: the gluing pairing into diagrams on a skeleton.
* `FiniteTypeFoundations.joinSpace_intervalEquiv_of`: this identity.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {S Y : Type} [Fintype Y] [DecidableEq Y] {κ : S → SiteKind} {c : S → List Y}

/-- The kinds of a joined skeleton with the colours of the diagrams glued to it. -/
abbrev kernelKinds (κ : S → SiteKind) : S ⊕ Y → SiteKind :=
  Sum.elim κ fun _ : Y => SiteKind.asterisk

omit [Fintype Y] [DecidableEq Y] in
/-- The symmetrisation of a diagram as a sum over permutations of its legs. -/
theorem intervalEquiv_of {X : Type} [Fintype X] [DecidableEq X] (G : TangleDiagram X) :
    intervalEquiv (TangleSpace.of ℚ (fun _ : X => SiteKind.asterisk) G) =
      (∏ x, ((G.numLegs x).factorial : ℚ)⁻¹) •
        ∑ π ∈ legPerms G (Finset.univ : Finset X).toList,
          TangleSpace.of ℚ (skeletonKinds fun _ : X => false) (G.permLegs π.symm) := by
  rw [intervalEquiv, LinearEquiv.ofBijective_apply]
  refine (TangleSpace.lift_of _ _ _ _ _ _ G).trans ?_
  rw [Finset.prod_map_toList, sum_map_reorderings _ (Finset.nodup_toList _)]

variable (Y κ) in
/-- The gluing pairing of the diagrams on a skeleton with colours and the open diagrams. -/
def kernelGluing : TangleSpace ℚ (kernelKinds (Y := Y) κ) →ₗ[ℚ]
    TangleSpace ℚ (fun _ : Y => SiteKind.asterisk) →ₗ[ℚ] TangleSpace ℚ κ :=
  gluingPairing ℚ _ fun _ => Or.inl rfl

omit [Fintype Y] [DecidableEq Y] in
/-- Its value on two diagrams, as the skeleton part of the sum of the joined diagrams. -/
theorem kernelGluing_of_of (C : TangleDiagram (S ⊕ Y)) (D : TangleDiagram Y) :
    kernelGluing Y κ (TangleSpace.of ℚ _ C) (TangleSpace.of ℚ _ D) =
      TangleSpace.skeletonPart ℚ (kernelKinds κ) (fun _ => Or.inl rfl)
        (D.joinSum ℚ (kernelKinds κ) C) :=
  gluingPairing_of_of ℚ (kernelKinds κ) (fun _ => Or.inl rfl) C D

omit [Fintype Y] [DecidableEq Y] in
open Classical in
/-- Its value on two diagrams, one summand for each way of gluing. -/
theorem kernelGluing_of_of_eq_sum (C : TangleDiagram (S ⊕ Y)) (D : TangleDiagram Y) :
    kernelGluing Y κ (TangleSpace.of ℚ _ C) (TangleSpace.of ℚ _ D) =
      ∑ φ : D.L ↪ C.L, if hφ : D.IsJoining C φ then
        ((D.forgetColours.glueInto C φ hφ.2).skeletonClass ℚ (kernelKinds κ) :
          TangleSpace ℚ κ)
      else 0 := by
  rw [kernelGluing_of_of]
  unfold TangleDiagram.joinSum
  refine (map_sum (TangleSpace.skeletonPart ℚ (kernelKinds κ) fun _ => Or.inl rfl) _ _).trans
    (Finset.sum_congr rfl fun φ _ => ?_)
  by_cases hφ : D.IsJoining C φ
  · rw [dif_pos hφ, dif_pos hφ]
    exact TangleSpace.lift_of _ _ _ _ _ _ _
  · rw [dif_neg hφ, dif_neg hφ]
    exact map_zero _

/-- **Joining after symmetrisation is gluing into the chord kernel.** -/
theorem joinSpace_intervalEquiv_of
    (hc : IsJoining (skeletonKinds fun _ : Y => false) κ c) (D : TangleDiagram Y) :
    joinSpace ℚ hc (intervalEquiv (TangleSpace.of ℚ (fun _ : Y => SiteKind.asterisk) D)) =
      (∏ y, ((D.numLegs y).factorial : ℚ)⁻¹) •
        kernelGluing Y κ (TangleSpace.of ℚ (kernelKinds κ) (chordKernel D hc.toIsCutting))
          (TangleSpace.of ℚ (fun _ : Y => SiteKind.asterisk) D) := by
  classical
  rw [kernelGluing_of_of]
  refine Eq.trans ?_ (congrArg _ (skeletonPart_joinSum_chordKernel D hc.toIsCutting ℚ κ).symm)
  rw [intervalEquiv_of, map_smul, map_sum]
  simp only [joinSpace_of, TangleDiagram.join_permLegs]
  refine congrArg _ ((Finset.sum_subtype _ (fun π => ?_) _))
  simp [mem_legPerms]

end FiniteTypeFoundations

end
