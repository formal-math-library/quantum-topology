/-
The gradings and the minus complexes of good paths of diagrams of knots.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.MinusSquare
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Complex
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.MoveCases

/-!
# Minus complexes of diagrams of knots

Given the counts in nice diagrams, the effect of extra pairs of basepoints, and that the complexes
of two good paths of a valid diagram are equivalent up to shifts, every good path of a diagram of
a knot has normalised gradings.  With vanishing parities it then gives a minus complex: these are
the two inputs that the assembly of the single moves asks besides the moves.

## Main results

* `FloerAnalysis.MinusLaws.exists_isKnotGrading`: the gradings.
* `FloerAnalysis.MinusLaws.isMinusComplex_of_parity`: the complexes.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MinusLaws

variable
    (hnice : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
      A.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
          (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
              (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
                IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
            (¬ (D.genus = 2 ∧ D.k = 1) →
              Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
            Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
                x.1 y.1) (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
              unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
          ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
              (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
                IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
            moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ = ∅))
    (hBP : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
      ∀ z' : Fin D'.k → D'.Surface,
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
      ∀ data' : AnalyticData D',
      ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' →
          (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
          (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
            ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
          ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
            IsHatComplex D' J' (Set.finite_range z').toFinset C' →
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
            ∃ μ a : ℤ,
              C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
              (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
                GradedModule.GradedTensor (ZMod 2)
                  (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                  (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                    fun _ => (p.2 : ℚ)) (e, s))) ∧
              ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
                degreeHomology (vPower (D.k - 1)) e))
    (hrefl : ∀ P : DoublyPointed, P.IsValid →
      P.AreEquivalentForGoodPaths DoublyPointed.IsGood P)
include hnice hBP hrefl

/-- **Gradings at every good path** of a diagram of a knot. -/
theorem exists_isKnotGrading (P : DoublyPointed)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hP : IsDoublyPointedDiagramOf P K) (A : AnalyticData P.D) (J : P.Path)
    (hJ : P.IsGood A J) : ∃ M L, P.IsKnotGrading J M L := by
  have hv := isValid_of_isDoublyPointedDiagramOf hP
  refine exists_isKnotGrading_of_isGood hnice (hBP K)
    (fun D z i hk hD A => Grid.holdsForGenericPath_sq_single_eq i A hk hD) hP
    (fun J J' h h' => ?_) hJ
  exact (hrefl P hv A A J J' h h').areCorresponding hv.exists_isRelativeGrading
    hv.exists_isRelativeGrading hv.mem_offCurves hv.mem_offCurves

/-- **A good path of a diagram of a knot gives a minus complex**, when the parities vanish. -/
theorem isMinusComplex_of_parity
    (hparity : ∀ (P : DoublyPointed) (A : AnalyticData P.D) (J : P.Path), P.IsValid →
      P.IsGood A J → ∀ x : P.D.Generator, Degeneration.parity P.D.lower P.D.upper J x = 0)
    (D : SphereDiagram) (hd : 0 < D.genus + 1 - 1) (z : D.Surface)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsDiagramOfKnot D z K) (J : D.StructurePath)
    (hJ : (DoublyPointed.ofAnalytic D hd z).IsGood (AnalyticBridge.data D hd) J) :
    IsMinusComplex D z J :=
  have hP := AnalyticBridge.isKnotDiagramOf_pointed D hd h
  isMinusComplex_of_isGood D hd h hJ
    (hparity (DoublyPointed.ofAnalytic D hd z) (AnalyticBridge.data D hd) J
      (isValid_of_isDoublyPointedDiagramOf hP) hJ)
    (exists_isKnotGrading hnice hBP hrefl (DoublyPointed.ofAnalytic D hd z) K hP
      (AnalyticBridge.data D hd) J hJ)

end FloerAnalysis.MinusLaws
