/-
The formal values of saddle steps, on chains of labelled states.
-/
import Canon.Bridge.Proofs.BarNatan.SaddleValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MorseChains

/-!
# Formal values of saddles on labelled states

A saddle has the map of any of its readings as value.

## Main results

* `TopologicalFour.BallSurfaces.exists_isFormalValue_of_isSaddleStep`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (DressedStep formalChains formalChains_comp relabelChains saddleChains)
open Canon.LinkCobordism (drawnBracket)

attribute [local instance] Mat_.linear

namespace TopologicalFour.BallSurfaces

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- **A saddle has the map of a reading as formal value**, over any ring. -/
theorem exists_isFormalValue_and_formalChains (R : Type*) [CommRing R] (hk : s.kind = .saddle)
    (hs : Knot.IsSaddleStep F G E s) {C : Canon.LinkDiagram} {b : C.SaddleBand}
    {pre : (X.1.toLinkDiagram X.2).Relabelling C}
    {post : (C.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)}
    (hμ : DressedStep.Underlies ⟨C, C.saddle b, pre, .saddle C b, post⟩ s) :
    ∃ ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
      E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      formalChains R ψ = relabelChains R post ∘ₗ saddleChains R 0 0 b ∘ₗ relabelChains R pre := by
  obtain ⟨g, -, ⟨h₁, h₂, φ, χ, ψ, hφ, hχ, hψ, rfl⟩, hv⟩ := hs.isStepValue hk hμ
  refine ⟨φ ≫ χ ≫ ψ, hv, ?_⟩
  rw [formalChains_comp, formalChains_comp,
    Canon.LinkHomology.MovieStep.formalChains_relabel (R := R) pre hφ,
    Canon.LinkHomology.MovieStep.formalChains_saddle (R := R) b hχ,
    Canon.LinkHomology.MovieStep.formalChains_relabel (R := R) post hψ]
  rfl

/-- **A saddle has the map of a reading as formal value.** -/
theorem exists_isFormalValue_of_isSaddleStep (hk : s.kind = .saddle)
    (hs : Knot.IsSaddleStep F G E s) {C : Canon.LinkDiagram} {b : C.SaddleBand}
    {pre : (X.1.toLinkDiagram X.2).Relabelling C}
    {post : (C.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)}
    (hμ : DressedStep.Underlies ⟨C, C.saddle b, pre, .saddle C b, post⟩ s) :
    ∃ ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
      E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      formalChains GaussianInt ψ = relabelChains GaussianInt post ∘ₗ
        saddleChains GaussianInt 0 0 b ∘ₗ relabelChains GaussianInt pre :=
  exists_isFormalValue_and_formalChains GaussianInt hk hs hμ

end TopologicalFour.BallSurfaces
