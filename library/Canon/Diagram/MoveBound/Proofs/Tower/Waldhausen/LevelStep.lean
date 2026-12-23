/-
One step between levels in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.MatchedPieces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.MatchedSubdivided
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Step
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCompressible
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetIncompressible

/-!
# The step of a ladder of levels

A level is matched in a subdivision, its target is cut along discs or along the surface of a
class, the two sides are subdivided with it, and each is cut over the cut of the target.

## Main results

* `LowDimensionalTopology.Tower.exists_level_step`: the step of `exists_ladders_of_level` from the surface
  of a class and the cut of one side.

This file contains auxiliary lemmas only.
-/

open Set Function Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Topology Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **One step between levels**, of at most `4210` storeys. -/
theorem exists_level_step
    (hsurf : ∀ (s : ℕ) (dY : ℕ × List (List ℕ)), IsTetrahedronList dY →
      (tetraList dY).length ≤ s → dY.1 ≤ s →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY) →
      Manifold3.IsIrreducible (tetrahedraSpace dY) →
      (∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
      DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY))) →
      ∀ (z : Fin (dY.1 + 1) → Fin (dY.1 + 1) → ℤ), (∀ u v, |z u v| ≤ iteratedExp 3 (s + 10)) →
      (∀ l ∈ dY.2, ∀ u v w : Fin (dY.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
        z u v + z v w = z u w) →
      ∀ G : tetrahedraSpace dY → Circle, Continuous G →
      (∀ l ∈ dY.2, ∀ o : Fin (dY.1 + 1), (o : ℕ) ∈ l → ∀ x : tetrahedraSpace dY,
        (∀ i : Fin (dY.1 + 1), (i : ℕ) ∉ l → x.1 i = 0) →
          G x = Circle.exp (2 * Real.pi * ∑ v, x.1 v * z o v)) →
      ∃ (S : Set (tetrahedraSpace dY)) (c : S × ℝ → tetrahedraSpace dY),
        IsBandFamily (iteratedExp 2000 (s + 10)) S c ∧ DiscsRetreat univ S ∧
        TopManifold.IsTopologicalManifold 3 ↥(c '' {p | |p.2| < 1})ᶜ ∧
        (∀ x : S, ∃ w ∈ connectedComponent x,
          (w : tetrahedraSpace dY) ∈ edgeSet (univ : Set (tetrahedraSpace dY))) ∧
        ∃ θ : C(tetrahedraSpace dY, ℝ),
          ∀ x ∈ (c '' {p | |p.2| < 1})ᶜ, G x = Circle.exp (θ x))
    (hpull : ∀ (s j : ℕ) (dY d : ℕ × List (List ℕ)) X g P f π
      (V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1))
      (y : Fin (tetraList dY).length × Fin 10 → ℕ) (dZ : ℕ × List (List ℕ))
      (Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
      (φ : tetrahedraSpace dZ ≃ₜ ↥(cutComplement V y))
      (L : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ),
      IsTetrahedronList dY → (tetraList dY).length ≤ s → dY.1 ≤ s →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY) →
      (∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
      Manifold3.IsIrreducible (tetrahedraSpace dY) →
      IsMatchedPiece s dY X g d P f π → IsTargetCut s j dY V y →
      IsTetrahedronList dZ → (tetraList dZ).length ≤ s → dZ.1 ≤ s →
      (∀ z, (φ z : Fin (dY.1 + 1) → ℝ) = L z) →
      (∀ l ∈ dZ.2, ∃ t, ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∈ l →
        L (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4)) →
      MapsTo Q (tetrahedraSpace dZ) (tetrahedraSpace dY) →
      SurjOn Q (tetrahedraSpace dZ) (tetrahedraSpace dY) →
      InjOn Q (tetrahedraSpace dZ \ Q ⁻¹' placedBand V y {0}) →
      (∀ (z : tetrahedraSpace dZ) i, Q z i = 0 ↔ L z i = 0) →
      (∀ w ∈ placedBand V y {0}, (tetrahedraSpace dZ ∩ Q ⁻¹' {w}).ncard = 2) →
      (∀ z : tetrahedraSpace dZ, (Q z ∈ placedBand V y {0} ↔
          (φ z : Fin (dY.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4}) ∧
        (Q z ∈ placedBand V y {0} ↔
          ∀ v, (z : Fin (dZ.1 + 1) → ℝ) v ≠ 0 → Q (Pi.single v 1) ∈ placedBand V y {0})) →
      ∃ (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
        (g₁ : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ)
        (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        (∀ {m : ℕ} (ι : (Fin (dY.1 + 1) → ℝ) → Fin m → ℝ)
          (ι₁ : (Fin (dZ.1 + 1) → ℝ) → Fin m → ℝ) (p : (Fin m → ℝ) → Fin m → ℝ),
          Injective ι → EqOn (p ∘ ι₁) (ι ∘ Q) (tetrahedraSpace dZ) →
          IsCutOver (iteratedExp 2048 (s + 10)) (ι '' edgeSet (tetrahedraSpace dY)) p X (ι ∘ g)
            X₁ (ι₁ ∘ g₁) q) ∧
        ∃ d₁ P₁ f₁ π₁, IsPulledPiece (iteratedExp 2048 (s + 10)) dZ X₁ g₁ d₁ P₁ f₁ π₁)
    (k s m : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
    (g g' : EuclideanSpace ℝ (Fin 3) → Fin m → ℝ) (hm : m ≤ s) (hI : IsLevel k s m X X' g g') :
    (∃ B, IsBallsOver (iteratedExp 4210 s) B X g ∧ IsBallsOver (iteratedExp 4210 s) B X' g') ∨
      ∃ j < k, ∃ m' ≤ iteratedExp 4210 s, ∃ (ι : (Fin m → ℝ) → Fin m' → ℝ)
        (B : Set (Fin m' → ℝ)) (p : (Fin m' → ℝ) → Fin m' → ℝ)
        (X₁ X₁' : Set (EuclideanSpace ℝ (Fin 3)))
        (g₁ g₁' : EuclideanSpace ℝ (Fin 3) → Fin m' → ℝ)
        (q q' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        Injective ι ∧ IsCutOver (iteratedExp 4210 s) B p X (ι ∘ g) X₁ g₁ q ∧
        IsCutOver (iteratedExp 4210 s) B p X' (ι ∘ g') X₁' g₁' q' ∧
        IsLevel j (iteratedExp 4210 s) m' X₁ X₁' g₁ g₁' :=
  exists_step (cT := 2100) le_rfl
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hY _ hlab h h' => exists_matched_pieces hY hlab h h')
    (exists_target_of_halves
      (fun j s dY h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
        have ⟨d, R, V, y, hR, hy⟩ := exists_target_of_compressible h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
        have hle : iteratedExp 40 s ≤ iteratedExp 2100 (s + 10) :=
          iteratedExp_le_iteratedExp (by norm_num) (Nat.le_add_right s 10)
        ⟨d, R, V, y, hR.mono hle, hy.mono hle⟩)
      fun j s dY h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
        have h := exists_target_of_incompressible hsurf h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
        ⟨2 * (j - 1) + 1, by have := h.1; omega, h.2⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hlab hR hp => exists_matched_subdivided hlab hR hp)
    hpull k s m X X' g g' hm hI

end LowDimensionalTopology.Tower
