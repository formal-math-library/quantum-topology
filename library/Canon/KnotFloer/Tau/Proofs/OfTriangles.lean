/-
The theorems on τ from the theorem on triangles.
-/
import Canon.KnotFloer.Tau.Proofs.GridAgreement
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.TauFromMoves
import Canon.Lemmas.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# The theorems on `τ`, from the theorem on triangles

Invariance of the hat complex under isotopies and handleslides follows from the theorem on
triangles, since the linearised equations of triangles at the complex structure are Fredholm with
the index of the class.  These two moves give that every grid presentation of a knot computes its
`τ`, so the four theorems on `τ` rest on the theorem on triangles alone.

## Main results

* `KnotFloer.existsUnique_isTau_and_eq_of_triangles`, `KnotFloer.isTau_additive_of_triangles`,
  `KnotFloer.abs_tau_le_fourBallGenus_of_triangles`, `KnotFloer.isTau_torusKnot_of_triangles`:
  the four theorems, with the theorem on triangles as hypothesis.
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ENNReal

noncomputable section

namespace KnotFloer

open Metric (sphere)

universe u

variable
  (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)

include htri

/-- The agreement of `τ` with the invariant of grid diagrams, given the theorem on triangles. -/
theorem forall_exists_isHatTau_and_isTau_iff_of_triangles {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (G : _root_.Grid.Diagram n)
    (hG : G.Presents K) :
    (∃ m : ℤ, G.IsHatTau m) ∧ ∀ m : ℤ, IsTau K m ↔ G.IsHatTau m := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hfred := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4) (hij : i ≠ j)
      (hjl : j ≠ l) (hil : i ≠ l) =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp ENNReal.ofNat_ne_top hij hjl hil 1
  exact FloerAnalysis.Grid.forall_exists_isHatTau_and_isTau_iff_of_moves
    (fun D D' z z' => Isotopy.areEquivalent_of_triangles_and_models htri
      (Isotopy.hasBandModels_of_fredholm hp ENNReal.ofNat_ne_top hfred) D D' z z')
    (HS.areEquivalent_of_triangles hp ENNReal.ofNat_ne_top hfred htri) K G hG

/-- Concordance invariance of `τ`, given the theorem on triangles. -/
theorem existsUnique_isTau_and_eq_of_triangles :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∃! m : ℤ, IsTau K m) ∧
      ∀ (K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m₀ m₁ : ℤ),
        Knot.Concordant K₀ K₁ → IsTau K₀ m₀ → IsTau K₁ m₁ → m₀ = m₁ :=
  existsUnique_isTau_and_eq_of_agreement
    fun K G hG => forall_exists_isHatTau_and_isTau_iff_of_triangles htri K G hG

/-- Additivity of `τ` and the homomorphism on the concordance group, given the theorem on
triangles. -/
theorem isTau_additive_of_triangles :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∃! m : ℤ, IsTau K m) ∧
      (∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∃ K, Knot.IsSphereConnectedSum K₁ K₂ K) ∧
      (∀ (K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m₁ m₂ : ℤ),
        Knot.IsSphereConnectedSum K₁ K₂ K → IsTau K₁ m₁ → IsTau K₂ m₂ → IsTau K (m₁ + m₂)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        IsTau K m → IsTau K.sphereMirror.reverse (-m)) ∧
      (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type u) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
          (∀ K, c K.sphereMirror.reverse = -c K) ∧
            ∃ f : G →+ ℤ, ∀ K, IsTau K (f (c K)) :=
  isTau_additive_of_agreement.{u}
    fun K G hG => forall_exists_isHatTau_and_isTau_iff_of_triangles htri K G hG

/-- The four-ball genus bound, given the theorem on triangles. -/
theorem abs_tau_le_fourBallGenus_of_triangles
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃! m : ℤ, IsTau K m) ∧ ∀ m : ℤ, IsTau K m → |m| ≤ (Knot.fourBallGenus K : ℤ) :=
  abs_tau_le_fourBallGenus_of_agreement
    (fun K G hG => forall_exists_isHatTau_and_isTau_iff_of_triangles htri K G hG) K

/-- The value on positive torus knots, given the theorem on triangles. -/
theorem isTau_torusKnot_of_triangles (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hpq : Int.gcd p q = 1) :
    (∃! m : ℤ, IsTau (Knot.torusKnot p q hpq) m) ∧
      ∀ m : ℤ, IsTau (Knot.torusKnot p q hpq) m → 2 * m = (p - 1) * (q - 1) :=
  isTau_torusKnot_of_agreement
    (fun K G hG => forall_exists_isHatTau_and_isTau_iff_of_triangles htri K G hG) p q hp hq hpq

end KnotFloer
