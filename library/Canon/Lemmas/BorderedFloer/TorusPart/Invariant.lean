import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.FurtherNotions.BorderedCurves.CoreOrientation
import Canon.Lemmas.FurtherNotions.SolidTorusInvariant

/-!
# The invariant of a manifold with torus boundary over the torus algebra

The type D invariant of a bordered three-manifold with torus boundary is a structure over the
algebra of the reversed torus circle. The diagrams with one strand form a quotient of this algebra,
the torus algebra, and `CFD(M, α, β)` is the part of the invariant over it. The curves `α` and `β`
orient the manifold.

## Main results

* `BorderedFloer.isTorusCFD_iff_typeDPart`
* `BorderedFloer.IsTorusCFD.existsUnique_orientation`
-/

open scoped Manifold ContDiff
open Set BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

namespace BorderedFloer

open CurveExistence TorusPart FurtherNotions.BorderedCurves

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}

/-- **The invariant `CFD(M, α, β)` is the type D invariant of the bordered manifold, over the torus
algebra.** The plane parametrises the boundary torus, and the structure is homotopy equivalent to
the part with one strand of the type D invariant of `M`, whose boundary is parametrised by the
surface of the torus circle so that the closed up cores of the handles are `-α` and `β`. -/
theorem isTorusCFD_iff_typeDPart :
    IsTorusCFD φ N ↔ IsBorderedStructure ((𝓡∂ 3).boundary M) φ ∧
      ∃ (o : Manifold.Orientation (𝓡∂ 3) M) (ψ : torusCircle.Surface → M)
        (N' : TypeDStructure (borderedDGA torusCircle.reverse)),
        IsBorderedManifold torusCircle o ψ ∧ AgreeOnCores φ ψ ∧ IsTypeDRepresentative o ψ N' ∧
          (∀ x, (N'.idem x).card = 1) ∧ N.IsHomotopyEquivalent (typeDPart N') := by
  refine and_congr_right fun _ => exists_congr fun o => exists_congr fun ψ => exists_congr fun N' =>
    ⟨fun ⟨X, hψ, ha, hD, hX, e⟩ => ?_, fun ⟨hψ, ha, hD, hc, e⟩ => ?_⟩
  · have hc : ∀ x, (N'.idem x).card = 1 := fun x => by
      rw [(hX x).1]
      split_ifs <;> rfl
    obtain ⟨Y, hY, hi, hδ⟩ := exists_isTorusPart N' hc
    have h1 : X.idem = Y.idem := funext fun x => by
      have key : ∀ a b : ZMod 2, (if a = 0 then {1} else {0} : Finset (Fin 2)) =
          (if b = 0 then {1} else {0}) → a = b := by decide
      exact key _ _ ((hX x).1.symm.trans (hY x).1)
    have h2 : X.δ = Y.δ := Matrix.ext fun x y => Subtype.ext (Matrix.ext fun i j =>
      ((hX x).2 y i j).trans ((hY x).2 y i j).symm)
    refine ⟨hψ, ha, hD, hc, isHomotopyEquivalent_trans e (isHomotopyEquivalent_symm
      (typeDPart_isHomotopyEquivalent (Equiv.refl _) hc (fun x => ?_) fun x y => ?_))⟩
    · exact (congrFun h1 x).trans (hi x)
    · exact (congrFun (congrFun h2 x) y).trans (hδ x y)
  · obtain ⟨Y, hY, hi, hδ⟩ := exists_isTorusPart N' hc
    exact ⟨Y, hψ, ha, hD, hY, isHomotopyEquivalent_trans e
      (typeDPart_isHomotopyEquivalent (Equiv.refl _) hc hi hδ)⟩

/-- **The orientation.** The curves `α` and `β` orient the manifold: just one orientation admits a
parametrisation of the boundary that preserves it and has them as the cores of its handles. -/
theorem IsTorusCFD.existsUnique_orientation (hN : IsTorusCFD φ N) :
    ∃! o : Manifold.Orientation (𝓡∂ 3) M, ∃ ψ, IsBorderedManifold torusCircle o ψ ∧
      AgreeOnCores φ ψ := by
  obtain ⟨-, o, ψ, -, -, hψ, h, -⟩ := hN
  exact ⟨o, ⟨ψ, hψ, h⟩, fun o' ⟨ψ', hψ', h'⟩ => orientation_eq_of_agreeOnCores hψ' hψ h' h⟩

end BorderedFloer
