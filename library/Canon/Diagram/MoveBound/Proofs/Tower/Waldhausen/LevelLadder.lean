/-
Two ladders from a step between levels.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Ladder
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.TopManifold.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# The ladders of effective rigidity

Two bounded maps of a piece and of its image to one model give a level of height `2 d + 3`, and a
level that is not at the bottom gives two cuts over one target and a level of smaller height.  So
there are two ladders over the same targets, as effective rigidity asks.

## Main results

* `LowDimensionalTopology.Tower.exists_ladders_of_level`.
-/

open Set Function Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Two ladders from an entry and a step between levels.** -/
theorem exists_ladders_of_level {c : ℕ} (hc : c ≤ 2 ^ 13)
    (hentry : ∀ (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (n : ℕ) (Y : Set (Fin n → ℝ))
      (S : Finset (Finset (Fin n → ℝ))) (F F' : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ)
      (f : C(P, Y)) (f' : C(H '' P, Y)) (Ψ : P ≃ₜ Y) (Ψ' : H '' P ≃ₜ Y),
      IsPolyhedronWith t P → IsPolyhedronWith t (H '' P) → IsConnected P →
      Manifold3.IsIrreducible P → TopManifold.IsTopologicalManifold 3 P →
      (∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle)) →
      HasDepthLE P d → n ≤ t → S.card ≤ t → (∀ s ∈ S, s.card ≤ 4) →
      Y = ⋃ s ∈ S, convexHull ℝ (s : Set (Fin n → ℝ)) →
      HasPiecesOn N g (frontier P) → EqOn g H (frontier P) →
      HasPiecesOn N F P → (∀ x : P, F x.1 = (f x).1) → f.Homotopic Ψ →
      InjOn F (frontier P) →
      F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)) →
      HasPiecesOn N F' (H '' P) → (∀ x : H '' P, F' x.1 = (f' x).1) → f'.Homotopic Ψ' →
      InjOn F' (frontier (H '' P)) →
      F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))) →
      EqOn (F' ∘ g) F (frontier P) →
      ∃ (s m : ℕ) (ι : (Fin n → ℝ) → Fin m → ℝ), s ≤ iteratedExp c (t + N + 10) ∧ m ≤ s ∧
        Injective ι ∧ IsLevel (2 * d + 3) s m P (H '' P) (ι ∘ F) (ι ∘ F'))
    (hstep : ∀ (k s m : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
      (g g' : EuclideanSpace ℝ (Fin 3) → Fin m → ℝ), m ≤ s → IsLevel k s m X X' g g' →
      (∃ B, IsBallsOver (iteratedExp c s) B X g ∧ IsBallsOver (iteratedExp c s) B X' g') ∨
      ∃ j < k, ∃ m' ≤ iteratedExp c s, ∃ (ι : (Fin m → ℝ) → Fin m' → ℝ)
        (B : Set (Fin m' → ℝ)) (p : (Fin m' → ℝ) → Fin m' → ℝ)
        (X₁ X₁' : Set (EuclideanSpace ℝ (Fin 3)))
        (g₁ g₁' : EuclideanSpace ℝ (Fin 3) → Fin m' → ℝ)
        (q q' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        Injective ι ∧ IsCutOver (iteratedExp c s) B p X (ι ∘ g) X₁ g₁ q ∧
        IsCutOver (iteratedExp c s) B p X' (ι ∘ g') X₁' g₁' q' ∧
        IsLevel j (iteratedExp c s) m' X₁ X₁' g₁ g₁')
    (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (n : ℕ) (Y : Set (Fin n → ℝ))
    (S : Finset (Finset (Fin n → ℝ))) (F F' : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ)
    (f : C(P, Y)) (f' : C(H '' P, Y)) (Ψ : P ≃ₜ Y) (Ψ' : H '' P ≃ₜ Y)
    (hP : IsPolyhedronWith t P) (hP' : IsPolyhedronWith t (H '' P)) (hconn : IsConnected P)
    (hirr : Manifold3.IsIrreducible P) (hman : TopManifold.IsTopologicalManifold 3 P)
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hD : HasDepthLE P d) (hn : n ≤ t) (hS : S.card ≤ t) (hS4 : ∀ s ∈ S, s.card ≤ 4)
    (hY : Y = ⋃ s ∈ S, convexHull ℝ (s : Set (Fin n → ℝ)))
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P))
    (hF : HasPiecesOn N F P) (hFf : ∀ x : P, F x.1 = (f x).1) (hFΨ : f.Homotopic Ψ)
    (hFi : InjOn F (frontier P))
    (hFb : F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)))
    (hF' : HasPiecesOn N F' (H '' P)) (hF'f : ∀ x : H '' P, F' x.1 = (f' x).1)
    (hF'Ψ : f'.Homotopic Ψ') (hF'i : InjOn F' (frontier (H '' P)))
    (hF'b : F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))))
    (hFF' : EqOn (F' ∘ g) F (frontier P)) :
    let L := iteratedExp ((d + 2) ^ 16) (t + N + 10)
    ∃ (e m : ℕ) (ι : (Fin n → ℝ) → Fin m → ℝ) (B : ℕ → Set (Fin m → ℝ))
      (p : ℕ → (Fin m → ℝ) → Fin m → ℝ), e ≤ L ∧ m ≤ L ∧ Injective ι ∧
      HasCutLadder L e B p P (ι ∘ F) ∧ HasCutLadder L e B p (H '' P) (ι ∘ F') := by
  intro L
  obtain ⟨s, m, ι, hs, hm, hι, hlev⟩ := hentry d t N P g H n Y S F F' f f' Ψ Ψ' hP hP' hconn hirr
    hman htor hD hn hS hS4 hY hg hgH hF hFf hFΨ hFi hFb hF' hF'f hF'Ψ hF'i hF'b hFF'
  obtain ⟨e, M, κ, B, p, he, hM, hκ, hlad, hlad'⟩ :=
    HasCutLadder.exists_of_step c IsLevel hstep (2 * d + 3) s m _ _ _ _ hm hlev
  set x := t + N + 10 with hx
  have h15 : 2 ^ 15 ≤ (d + 2) ^ 15 := Nat.pow_le_pow_left (by omega) 15
  have hexp : c * (2 * d + 4) + c ≤ (d + 2) ^ 16 := by
    calc c * (2 * d + 4) + c = c * (2 * d + 5) := by ring
      _ ≤ 2 ^ 13 * (4 * (d + 2)) := Nat.mul_le_mul hc (by omega)
      _ = 2 ^ 15 * (d + 2) := by ring
      _ ≤ (d + 2) ^ 15 * (d + 2) := Nat.mul_le_mul_right _ h15
      _ = (d + 2) ^ 16 := (pow_succ _ 15).symm
  have hL : iteratedExp (c * (2 * d + 3 + 1)) s ≤ L := by
    refine (iteratedExp_mono_right _ hs).trans ?_
    rw [← iteratedExp_add]
    exact iteratedExp_le_iteratedExp hexp le_rfl
  have hd : d + 2 ≤ (d + 2) ^ 16 := Nat.le_self_pow (by norm_num) _
  refine ⟨e, M, κ ∘ ι, B, p, he.trans ?_, hM.trans hL, hκ.comp hι, hlad.mono hL, hlad'.mono hL⟩
  refine le_trans ?_ (iteratedExp_le_iteratedExp (show d + 1 ≤ (d + 2) ^ 16 by omega)
    (show 2 ≤ x by omega))
  refine le_trans ?_ (Nat.le_of_eq (iteratedExp_succ d 2).symm)
  have h₃ : d + 2 ≤ iteratedExp d 2 := by
    clear * -
    induction d with
    | zero => simp
    | succ d ih =>
      rw [iteratedExp_succ]
      have := Nat.lt_two_pow_self (n := iteratedExp d 2)
      omega
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h₃
  have := Nat.lt_two_pow_self (n := d + 1)
  simp only [pow_succ] at *
  omega

end LowDimensionalTopology.Tower
