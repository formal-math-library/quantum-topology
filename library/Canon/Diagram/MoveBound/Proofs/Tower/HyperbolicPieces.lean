/-
Bounded homeomorphisms of hyperbolic pieces from a common model.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Manifold3.Irreducible
import Canon.Hyperbolic.Manifold
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# Hyperbolic pieces through a common model

A hyperbolic piece `P` and its image `H '' P` are mapped boundedly to one model `Y`, homotopically
to homeomorphisms and so that the two maps differ on the frontier by the prescribed map `g`.  One
hierarchy of the model pulled back to both sides gives a bounded map of `P` onto `H '' P` equal to
`g` on the frontier: only polyhedra of space are ever cut down to balls, never the model.

## Main results

* `LowDimensionalTopology.Tower.exists_pieces_of_hyperbolic`: the bound for hyperbolic pieces from its two
  inputs, the maps to the model and the effective rigidity theorem of Waldhausen.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Hyperbolic pieces.**

`hmodel`: a piece and its image go boundedly to one model, each map homotopic to a homeomorphism
and bijective on the frontier, the two maps differing there by `g`.  `hwaldhausen`: two such maps
give a bounded homeomorphism of the piece onto the image that equals `g` on the frontier. -/
theorem exists_pieces_of_hyperbolic (D : ℕ → Set (EuclideanSpace ℝ (Fin 3)) → Prop)
    (hmodel : ∀ (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      IsPolyhedronWith t P → IsPolyhedronWith t (H '' P) → IsConnected P →
      Manifold3.IsIrreducible P → TopManifold.IsTopologicalManifold 3 P →
      (∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle)) →
      D d P → (∃ S : Hyperbolic.CompleteStructure
        ↥(univ \ TopManifold.boundary 3 P : Set P), S.volume < ⊤) →
      HasPiecesOn N g (frontier P) → EqOn g H (frontier P) →
      let B := iteratedExp ((d + 2) ^ 8) (t + N + 10)
      ∃ (n : ℕ) (Y : Set (Fin n → ℝ)) (S : Finset (Finset (Fin n → ℝ)))
        (F F' : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ) (c : C(P, Y)) (c' : C(H '' P, Y))
        (Ψ : P ≃ₜ Y) (Ψ' : H '' P ≃ₜ Y),
        n ≤ B ∧ S.card ≤ B ∧ (∀ s ∈ S, s.card ≤ 4) ∧
        Y = ⋃ s ∈ S, convexHull ℝ (s : Set (Fin n → ℝ)) ∧
        HasPiecesOn B F P ∧ (∀ x : P, F x.1 = (c x).1) ∧ c.Homotopic Ψ ∧
        InjOn F (frontier P) ∧
        F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)) ∧
        HasPiecesOn B F' (H '' P) ∧ (∀ x : H '' P, F' x.1 = (c' x).1) ∧ c'.Homotopic Ψ' ∧
        InjOn F' (frontier (H '' P)) ∧
        F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))) ∧
        EqOn (F' ∘ g) F (frontier P))
    (hwaldhausen : ∀ (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (n : ℕ) (Y : Set (Fin n → ℝ))
      (S : Finset (Finset (Fin n → ℝ))) (F F' : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ)
      (c : C(P, Y)) (c' : C(H '' P, Y)) (Ψ : P ≃ₜ Y) (Ψ' : H '' P ≃ₜ Y),
      IsPolyhedronWith t P → IsPolyhedronWith t (H '' P) → IsConnected P →
      Manifold3.IsIrreducible P → TopManifold.IsTopologicalManifold 3 P →
      (∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle)) →
      D d P → n ≤ t → S.card ≤ t → (∀ s ∈ S, s.card ≤ 4) →
      Y = ⋃ s ∈ S, convexHull ℝ (s : Set (Fin n → ℝ)) →
      HasPiecesOn N g (frontier P) → EqOn g H (frontier P) →
      HasPiecesOn N F P → (∀ x : P, F x.1 = (c x).1) → c.Homotopic Ψ →
      InjOn F (frontier P) →
      F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)) →
      HasPiecesOn N F' (H '' P) → (∀ x : H '' P, F' x.1 = (c' x).1) → c'.Homotopic Ψ' →
      InjOn F' (frontier (H '' P)) →
      F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))) →
      EqOn (F' ∘ g) F (frontier P) →
      ∃ f, HasPiecesOn (iteratedExp ((d + 2) ^ 20) (t + N + 10)) f P ∧ ContinuousOn f P ∧
        BijOn f P (H '' P) ∧ EqOn f g (frontier P))
    (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hP : IsPolyhedronWith t P) (hP' : IsPolyhedronWith t (H '' P)) (hc : IsConnected P)
    (hirr : Manifold3.IsIrreducible P) (hman : TopManifold.IsTopologicalManifold 3 P)
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hD : D d P) (hS : ∃ S : Hyperbolic.CompleteStructure
      ↥(univ \ TopManifold.boundary 3 P : Set P), S.volume < ⊤)
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P)) :
    ∃ f, HasPiecesOn (iteratedExp ((d + 2) ^ 24) (t + N + 10)) f P ∧ ContinuousOn f P ∧
      BijOn f P (H '' P) ∧ EqOn f g (frontier P) := by
  obtain ⟨n, Y, S, F, F', c, c', Ψ, Ψ', hn, hSB, hS4, hY, hF, hFc, hFΨ, hFi, hFb, hF', hF'c,
    hF'Ψ, hF'i, hF'b, hFF'⟩ := hmodel d t N P g H hP hP' hc hirr hman htor hD hS hg hgH
  set x := t + N + 10 with hx
  set B := iteratedExp ((d + 2) ^ 8) x
  have hxB : x ≤ B := self_le_iteratedExp _ _
  obtain ⟨f, hf, hfc, hfb, hfg⟩ := hwaldhausen d B B P g H n Y S F F' c c' Ψ Ψ'
    (hP.mono (by omega)) (hP'.mono (by omega)) hc hirr hman htor hD hn hSB hS4 hY
    (hg.mono (by omega)) hgH hF hFc hFΨ hFi hFb hF' hF'c hF'Ψ hF'i hF'b hFF'
  refine ⟨f, hf.mono ?_, hfc, hfb, hfg⟩
  have hpos : 0 < x := by omega
  have harg : B + B + 10 ≤ iteratedExp ((d + 2) ^ 8 + 2) x := by
    have h₁ := two_mul_iteratedExp_le ((d + 2) ^ 8) hpos
    have h₂ : 2 * iteratedExp ((d + 2) ^ 8 + 1) x ≤ iteratedExp ((d + 2) ^ 8 + 2) x :=
      two_mul_iteratedExp_le _ hpos
    omega
  refine (iteratedExp_mono_right _ harg).trans ?_
  rw [← iteratedExp_add]
  refine iteratedExp_le_iteratedExp ?_ le_rfl
  have h₈ : 2 ≤ (d + 2) ^ 8 :=
    le_trans (show 2 ≤ d + 2 by omega) (Nat.le_self_pow (by norm_num) _)
  have hmono : ∀ i j, i < j → 2 * (d + 2) ^ i ≤ (d + 2) ^ j := fun i j hij =>
    calc 2 * (d + 2) ^ i ≤ (d + 2) * (d + 2) ^ i := Nat.mul_le_mul_right _ (by omega)
      _ = (d + 2) ^ (i + 1) := (pow_succ' _ i).symm
      _ ≤ (d + 2) ^ j := Nat.pow_le_pow_right (by omega) hij
  have h₂₀ := hmono 8 20 (by norm_num)
  have h₂₄ := hmono 20 24 (by norm_num)
  omega

end LowDimensionalTopology.Tower
