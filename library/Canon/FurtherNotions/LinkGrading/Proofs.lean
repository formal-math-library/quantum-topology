/-
Proof that the gradings normalised by symmetry are those normalised by the Alexander polynomial.
-/
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.Assembly
import Canon.FurtherNotions.LinkGrading.Statements

/-!
# The two normalisations of the Alexander multi-grading, proved

For a generic path the complex `CF⁻` of a diagram of a link is a grid complex of the link, whose hat
homology is symmetric and has the Euler characteristic given by the Alexander polynomial.

## Main results

* `ComparisonTheorems.LinkGrading.existsUnique_isGrading_and_gradedEulerChar_eq_iff_proved`.
-/

open HeegaardFloer

open scoped Manifold ContDiff

namespace ComparisonTheorems.LinkGrading

-- The statement's imports find the norms and rings of `ℝ`, `ℂ`, `ZMod 2` and the polynomials, and
-- the order on sets, by other instance paths; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing CommSemiring.toSemiring
  CommRing.toCommSemiring CommRing.toRing ChainCompletePartialOrder.toPartialOrder
  HeytingAlgebra.toOrderBot
attribute [local instance 2500] Real.normedCommRing Int.instSemiring Int.instRing Rat.semiring
  AddMonoidAlgebra.semiring AddMonoidAlgebra.ring

/-- The Alexander multi-grading normalised by symmetry is the one normalised by the Alexander
polynomial (`existsUnique_isGrading_and_gradedEulerChar_eq_iff`).

Route: For a generic path the complex `CF⁻` of a diagram with circles is, for some gradings, the
grid complex of a presentation of the link (Manolescu, Ozsváth and Sarkar, Section 3, with the
invariance under moves that they cite; `holdsForGenericPath_exists_gridModel`).  So its hat homology
is grid homology with one marked column for every pair of basepoints
(`nonempty_hatHomology_linearEquiv_gridHomology`).

Each further marked column doubles grid homology (Proposition 4.22 of Manolescu, Ozsváth, Szabó and
Thurston; `markedTotal_insert`, `exists_mapDomain_gradedEulerChar_eq`).

Grid homology is symmetric (their Proposition 5.3; `markedTotal_reflect`), so these gradings are
normalised by symmetry (`isGrading_of_filteredQuasiIsomorphic`).

The determinant of a grid is a multiple of the Alexander polynomial (their Proposition 6.2, by the
free differential calculus of Fox), which gives the Euler characteristic
(`exists_gradedEulerChar_eq_smul_prod_mul`, and for knots
`isNormalizedAlexanderPolynomial_gradedEulerChar`).

Departures: The published proof is about grid diagrams; other diagrams are compared with them as
above.  Other gradings differ from these by constants, which the symmetry or a polynomial that is
not zero determines (`normalisationsAgree_of_isGrading`).  A diagram without circles is compared
with one of genus one (`exists_gradedEulerChar_eq_of_genus_zero`). -/
theorem existsUnique_isGrading_and_gradedEulerChar_eq_iff_proved {r g k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r)
    (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (α β : Fin (g + k - 1) → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w z : Fin k → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (comp : Fin k → Fin r)
    (hL : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L)
    (hcomp : ∀ i, w i ∈ Set.range (L (comp i)) ∧ z i ∈ Set.range (L (comp i)))
    (hsurj : Function.Surjective comp)
    (hadm : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w))
    (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    (ι : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g k H₁ H₂ α β w ι)
    (a b : Fin (g + k - 1) → Circle → S) (w' z' : Fin k → S)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i) :
    (∃ Δ, L.IsSymmetrizedAlexanderPolynomial Δ) ∧
      (∃ (B : Set S) (W : Set (SymmetricProductSpace S (g + k - 1)))
        (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
        (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B W η J₀) ∧
          MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B ∧
          Disjoint (closure W) (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b))) ∧
      ∀ (B : Set S) (W : Set (SymmetricProductSpace S (g + k - 1)))
        (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
        (hT : ∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B W η J₀),
        MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
        Disjoint (closure W) (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
        HoldsForGenericPath hT fun J =>
          (∃! p : (↥(torus (Set.range ∘ a) ∩ torus (Set.range ∘ b)) → ℤ) ×
              (↥(torus (Set.range ∘ a) ∩ torus (Set.range ∘ b)) → Fin r → ℚ),
            IsGrading (Set.range ∘ a) (Set.range ∘ b) w' z' J comp p.1 p.2) ∧
          ∀ Δ P E : AddMonoidAlgebra ℤ (Fin r → ℚ), L.IsSymmetrizedAlexanderPolynomial Δ →
            (P = if r = 1 then Δ else (∏ j, (AddMonoidAlgebra.single (Pi.single j (1 / 2)) 1 -
              AddMonoidAlgebra.single (Pi.single j (-1 / 2)) 1)) * Δ) →
            E = (∏ j, (1 - AddMonoidAlgebra.single (Pi.single j (-1)) 1) ^
              ((Finset.univ.filter fun i => comp i = j).card - 1)) * P →
            (∀ M A, IsGrading (Set.range ∘ a) (Set.range ∘ b) w' z' J comp M A →
              ∃ h : IsRelativeGrading (Set.range ∘ a) (Set.range ∘ b) w' z' comp M A,
                Module.gradedEulerChar (ZMod 2) (fun e s => hatHomology J h e s) ∈
                  ({E, -E} : Set _)) ∧
            (Δ ≠ 0 → ∀ M A (h : IsRelativeGrading (Set.range ∘ a) (Set.range ∘ b) w' z' comp M A),
              (IsGrading (Set.range ∘ a) (Set.range ∘ b) w' z' J comp M A ↔
                IsGreatest {e | ∃ c ∈ maslovPiece M e,
                  minusDifferential (Set.range ∘ a) (Set.range ∘ b) w' J c = 0 ∧
                  c ∉ LinearMap.range (minusDifferential (Set.range ∘ a) (Set.range ∘ b) w' J)} 0 ∧
                Module.gradedEulerChar (ZMod 2) (fun e s => hatHomology J h e s) ∈
                  ({E, -E} : Set _))) ∧
            (1 < r → Δ = 0 → ∀ M A,
              IsGrading (Set.range ∘ a) (Set.range ∘ b) w' z' J comp M A → ∀ v : Fin r → ℚ,
                (∃ h : IsRelativeGrading (Set.range ∘ a) (Set.range ∘ b) w' z' comp M
                    fun x => A x + v,
                  Module.gradedEulerChar (ZMod 2) (fun e s => hatHomology J h e s) ∈
                    ({E, -E} : Set _)) ∧
                (IsGrading (Set.range ∘ a) (Set.range ∘ b) w' z' J comp M (fun x => A x + v) ↔
                  v = 0)) :=
  ⟨exists_isSymmetrizedAlexanderPolynomial (comp ⟨0, hL.isPointed.1.basepoint_pos⟩).pos L,
    FloerAnalysis.Link.exists_triple_of_isComplexHeegaardDiagram hι hab, fun _ _ _ hT hB hW =>
      holdsForGenericPath_normalisationsAgree_of_isLinkDiagram hsurj hL hcomp hadm hι hab hwz hT hB
        hW⟩

end ComparisonTheorems.LinkGrading
