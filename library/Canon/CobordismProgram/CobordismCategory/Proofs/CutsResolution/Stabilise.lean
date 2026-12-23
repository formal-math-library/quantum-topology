import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.SmoothCuts
import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.Stabilisation

/-!
# Smooth cuts along stabilisation

Adding a last coordinate to the members of a smooth family of long manifolds with cuts keeps the
cuts regular, and forgetting them commutes with it.

## Main definitions

* `CobordismProgram.CutsResolution.longCutsStage θ q`: the smooth families with chains of cuts
  in `ℝ^(q + 1)`, on the diagonal.
* `CobordismProgram.CutsResolution.cutsToLong θ q`: forgetting the cuts.
* `CobordismProgram.CutsResolution.cutsStep θ q`: adding a last coordinate.

## Main results

* `CobordismProgram.CutsResolution.isWeakEquivalence_cutsToLong`
* `CobordismProgram.CutsResolution.cutsStep_cutsToLong`
-/

open CategoryTheory Set CobordismProgram.Submanifolds HigherBord

noncomputable section

namespace CobordismProgram.CutsResolution

open Smoothing Bisimplicial Stages

variable {d l p : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- Adding a last coordinate keeps smooth families with cuts smooth. -/
theorem isSmoothCuts_stabilise {q : ℕ}
    {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}
    (hv : IsSmoothCuts (kind θ (q + 1)) d p v) :
    IsSmoothCuts (kind θ (q + 1 + 1)) d p fun s ↦ ((v s).1, stabilise θ (q + 1) (v s).2) := by
  have h : IsSmoothLongFamily (kind θ (q + 1)) d ∅ fun s ↦ (v s).2 :=
    ⟨isMember_longClass_empty_iff.2 hv.1.2.2.2, hv.2.2⟩
  have h' := isSmoothLongFamily_stabilise h
  exact ⟨⟨hv.1.1, hv.1.2.1,
    fun s ↦ ⟨(hv.1.2.2.1 s).1, fun i ↦ ((hv.1.2.2.1 s).2 i).stabilise⟩, h'.1.1⟩, hv.2.1, h'.2⟩

/-- Adding a last coordinate, in each degree. -/
def stabiliseCuts (q : ℕ) :
    smoothCuts (kind θ (q + 1)) d ⟶ smoothCuts (kind θ (q + 1 + 1)) d where
  app _ :=
    { app := fun _ ↦ ↾fun v ↦ ⟨fun s ↦ ((v.1 s).1, stabilise θ (q + 1) (v.1 s).2),
        isSmoothCuts_stabilise θ v.2⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The smooth families with chains of cuts in `ℝ^(q + 1)`, on the diagonal. -/
abbrev longCutsStage (q : ℕ) : SSet.{0} :=
  diag.obj (smoothCuts (kind θ (q + 1)) d)

/-- Forgetting the cuts. -/
def cutsToLong (q : ℕ) : longCutsStage θ q ⟶ confinedSpace (kind θ (q + 1)) d 1 :=
  diag.map (restrictCuts (kind θ (q + 1)) d) ≫
    forgetCuts (confinedClass (kind θ (q + 1)) d 1) HasRegularLevel

/-- Adding a last coordinate. -/
def cutsStep (q : ℕ) : longCutsStage θ q ⟶ longCutsStage θ (q + 1) :=
  diag.map (stabiliseCuts θ q)

/-- Smooth families with chains of cuts model the long manifolds of their stage. -/
theorem isWeakEquivalence_cutsToLong (q : ℕ) : Canon.IsWeakEquivalence (cutsToLong θ q) :=
  isWeakEquivalence_forgetSmoothCuts _ _

/-- Forgetting the cuts commutes with adding a last coordinate. -/
theorem cutsStep_cutsToLong (q : ℕ) :
    cutsStep θ q ≫ cutsToLong θ (q + 1) = cutsToLong θ q ≫ longStep θ q :=
  rfl

end CobordismProgram.CutsResolution
