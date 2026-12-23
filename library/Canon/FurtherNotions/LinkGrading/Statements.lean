/-
Statement: the gradings of link Floer homology normalised by symmetry are those normalised by the
multivariable Alexander polynomial.
-/
import Canon.Alexander.Multivariable
import Canon.Algebra.GradedEulerChar
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.LinkDiagram
import Canon.FurtherNotions.LinkGrading

/-!
# The two normalisations of the Alexander multi-grading

## Main statement

* `ComparisonTheorems.LinkGrading.existsUnique_isGrading_and_gradedEulerChar_eq_iff`: on every admissible
  Heegaard diagram of a link, the gradings normalised by the symmetry of the hat homology exist, are
  unique and have the Euler characteristic given by the Alexander polynomial of the link, which
  fixes them when it is not zero.
-/

open HeegaardFloer

open scoped Manifold ContDiff

namespace ComparisonTheorems.LinkGrading

/-- The Alexander multi-grading normalised by symmetry is the one normalised by the Alexander
polynomial (Section 6 of Manolescu, Ozsváth, Szabó and Thurston).

Let `L` be an oriented link with `r` components in the three-sphere, and take an admissible Heegaard
diagram of `L` with `k` pairs of basepoints `w i`, `z i`, the pair `i` on the component `comp i`, of
which the component `j` has `k_j ≥ 1`.  Give its Heegaard surface a complex structure, that is, a
Riemann surface `S` smoothly embedded onto it; the circles are smooth and cross transversally.  Then
`L` has a symmetrised multivariable Alexander polynomial `Δ`, which is up to a monomial a greatest
common divisor of the first elementary ideal of its Alexander module; there is a triple `(j, η, W)`
for nearly symmetric almost complex structures on the symmetric product of `S`, of the complex
structure `j` of `S`, a Kähler form `η` and an open set `W`, whose marked points meet every region
and whose open set has its closure off the two tori; and for every such triple the following holds
for a generic path `J` of nearly symmetric structures.

Let `P` be `Δ` for a knot and `∏_j (t_j^(1/2) - t_j^(-1/2)) · Δ` for `r > 1`, and `E` the product of
`P` with `∏_j (1 - t_j⁻¹)^(k_j - 1)`; and for a relative Maslov grading `M` and a relative Alexander
multi-grading `A` of the points of `T_α ∩ T_β` let `χ = ∑ (-1)^e dim H_e(s) t^s` be the Euler
characteristic of the homology of the hat complex, in the bidegrees `(e, s)` of `M` and `A`.

(1) There is exactly one pair of gradings `(M, A)` that is normalised by symmetry
(`HeegaardFloer.IsGrading`): its differences are given by the Whitney disks, the top class of the
homology of `CF⁻` is in Maslov grading `0`, and the hat homology has the same total dimension in the
multi-gradings `s` and `-s - (k_1 - 1, …, k_r - 1)`.

(2) This is a pair of relative gradings, and its `χ` is `E` or `-E`.

(3) If `Δ` is not zero, a pair of relative gradings is normalised by symmetry exactly when it is
normalised by the Alexander polynomial: the homology of `CF⁻` has its top class in Maslov grading
`0`, and `χ` is `E` or `-E`.

(4) If `r > 1` and `Δ` is zero, then every shift of the multi-grading of (1) is a relative one with
`χ` equal to `E` or `-E`, and only the shift by zero is normalised by symmetry.

Catalogue: qt-thm-w-std-bridge-2-3-is-grading

Convention: generic: on a dense countable intersection of open sets in the space of paths of nearly symmetric structures of a triple marked in every region whose open set has closure off the tori; a complex structure on the Heegaard surface is a Riemann surface smoothly embedded onto it.
First proved or stated (we believe): This library. -/
theorem existsUnique_isGrading_and_gradedEulerChar_eq_iff {r g k : ℕ}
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
  sorry

end ComparisonTheorems.LinkGrading
