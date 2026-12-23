/-
The induction over the cuts of a Seifert piece in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Basic
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.IrreducibleSurgery
import Canon.Manifold3.SeifertFibred

/-!
# The induction over Seifert pieces

Two matched levels are cut along annuli between two tori until one torus is left.  Each cut lowers
the depth, so if a cut and the last torus cost a tower of height `c`, a piece of depth `d` costs one
of height `c (d + 2) + d + 1`, which is below `(d + 2) ^ 24`.

## Main results

* `LowDimensionalTopology.Tower.exists_pieces_of_levels`: the induction.
* `LowDimensionalTopology.Tower.exists_seifert_pieces`: the bound for Seifert pieces from its three inputs.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The height of a piece of depth `d` fits below `(d + 2) ^ 24`. -/
theorem seifertHeight_le {c : ℕ} (hc : c ≤ 10 ^ 6) (d : ℕ) :
    c * (d + 2) + d + 1 ≤ (d + 2) ^ 24 := by
  have h : (2 : ℕ) ^ 23 ≤ (d + 2) ^ 23 := Nat.pow_le_pow_left (by omega) 23
  calc c * (d + 2) + d + 1 ≤ (c + 1) * (d + 2) := by rw [Nat.succ_mul]; omega
    _ ≤ (d + 2) ^ 23 * (d + 2) := Nat.mul_le_mul_right _ (le_trans (by omega) h)
    _ = (d + 2) ^ 24 := (pow_succ _ 23).symm

/-- **The induction.**  `hone`: two matched levels with one torus have a map with a bound of height
`c`.  `hcut`: two matched levels with more tori have sublevels, bounded with height `c`, of one
torus or of less depth, whose maps go back with `iteratedExp c` more pieces. -/
theorem exists_pieces_of_levels {c : ℕ}
    (hone : ∀ (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → IsConnected (frontier X) →
      ∃ f, HasPiecesOn (iteratedExp c (t + N + 10)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
        EqOn f g (frontier X))
    (hcut : ∀ (d t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → HasDepthLE X d → ¬ IsConnected (frontier X) →
      ∃ (t₁ N₁ : ℕ) (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
        (h₁ : ∀ x : X₁, FundamentalGroup X₁ x) (X₁' : Set (EuclideanSpace ℝ (Fin 3)))
        (h₁' : ∀ x : X₁', FundamentalGroup X₁' x)
        (g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        t₁ + N₁ + 10 ≤ iteratedExp c (t + N + 10) ∧ IsSeifertLevel t₁ X₁ h₁ ∧
        IsSeifertLevel t₁ X₁' h₁' ∧ HasPiecesOn N₁ g₁ (frontier X₁) ∧
        IsSeifertMatched X₁ h₁ X₁' h₁' g₁ ∧
        (IsConnected (frontier X₁) ∨ ∃ e < d, HasDepthLE X₁ e) ∧
        ∀ (K : ℕ) (f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
          HasPiecesOn K f₁ X₁ → ContinuousOn f₁ X₁ → BijOn f₁ X₁ X₁' →
          EqOn f₁ g₁ (frontier X₁) →
          ∃ f, HasPiecesOn (K + iteratedExp c (t + N + 10)) f X ∧ ContinuousOn f X ∧
            BijOn f X X' ∧ EqOn f g (frontier X))
    {d t N : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
    {X' : Set (EuclideanSpace ℝ (Fin 3))} {h' : ∀ x : X', FundamentalGroup X' x}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : IsSeifertLevel t X h)
    (hX' : IsSeifertLevel t X' h') (hd : HasDepthLE X d) (hN : HasPiecesOn N g (frontier X))
    (hm : IsSeifertMatched X h X' h' g) :
    ∃ f, HasPiecesOn (iteratedExp (c * (d + 2) + d + 1) (t + N + 10)) f X ∧ ContinuousOn f X ∧
      BijOn f X X' ∧ EqOn f g (frontier X) := by
  induction d using Nat.strong_induction_on generalizing t N X h X' h' g with
  | _ d ih =>
    by_cases hc : IsConnected (frontier X)
    · obtain ⟨f, hf, hrest⟩ := hone t N X h X' h' g hX hX' hN hm hc
      refine ⟨f, hf.mono (iteratedExp_le_iteratedExp ?_ le_rfl), hrest⟩
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (d + 2) := Nat.mul_le_mul_left c (by omega)
        _ ≤ _ := by omega
    obtain ⟨t₁, N₁, X₁, h₁, X₁', h₁', g₁, hsize, hX₁, hX₁', hN₁, hm₁, hnext, hback⟩ :=
      hcut d t N X h X' h' g hX hX' hN hm hd hc
    set x := t + N + 10 with hx
    -- a map of the sublevel, at most two towers high
    obtain ⟨f₁, hf₁, hc₁, hb₁, he₁⟩ : ∃ f₁,
        HasPiecesOn (iteratedExp (c * (d + 2) + d) x) f₁ X₁ ∧ ContinuousOn f₁ X₁ ∧
          BijOn f₁ X₁ X₁' ∧ EqOn f₁ g₁ (frontier X₁) := by
      rcases hnext with hconn | ⟨e, he, hde⟩
      · obtain ⟨f₁, hf₁, hrest⟩ := hone t₁ N₁ X₁ h₁ X₁' h₁' g₁ hX₁ hX₁' hN₁ hm₁ hconn
        refine ⟨f₁, hf₁.mono ((iteratedExp_mono_right c hsize).trans ?_), hrest⟩
        rw [← iteratedExp_add]
        refine iteratedExp_le_iteratedExp ?_ le_rfl
        have : c * 2 ≤ c * (d + 2) := Nat.mul_le_mul_left c (by omega)
        omega
      · obtain ⟨f₁, hf₁, hrest⟩ := ih e he hX₁ hX₁' hde hN₁ hm₁
        refine ⟨f₁, hf₁.mono ((iteratedExp_mono_right _ hsize).trans ?_), hrest⟩
        rw [← iteratedExp_add]
        refine iteratedExp_le_iteratedExp ?_ le_rfl
        have : c * (e + 3) ≤ c * (d + 2) := Nat.mul_le_mul_left c (by omega)
        rw [show e + 3 = e + 2 + 1 from rfl, mul_add, mul_one] at this
        omega
    obtain ⟨f, hf, hrest⟩ := hback _ f₁ hf₁ hc₁ hb₁ he₁
    refine ⟨f, hf.mono ?_, hrest⟩
    calc iteratedExp (c * (d + 2) + d) x + iteratedExp c x
        ≤ iteratedExp (c * (d + 2) + d) x + iteratedExp (c * (d + 2) + d) x :=
          Nat.add_le_add_left (iteratedExp_le_iteratedExp (by
            have : c * 1 ≤ c * (d + 2) := Nat.mul_le_mul_left c (by omega)
            omega) le_rfl) _
      _ = 2 * iteratedExp (c * (d + 2) + d) x := (two_mul _).symm
      _ ≤ _ := two_mul_iteratedExp_le _ (by omega)

/-- **Seifert pieces** (`hseifert` of `exists_pieces_of_geometric_pieces`, with the depth as `D`)
from the fibre class of a Seifert piece in space, the case of one torus and one cut. -/
theorem exists_seifert_pieces {c : ℕ} (hc : c ≤ 10 ^ 6)
    (hfibre : ∀ (t : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3))), IsPolyhedronWith t P →
      IsConnected P → Manifold3.IsIrreducible P → TopManifold.IsTopologicalManifold 3 P →
      (∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle)) →
      Nonempty (Manifold3.SeifertFibration P) →
      ∃ h : ∀ x : P, FundamentalGroup P x, IsFibreClass P h)
    (hone : ∀ (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → IsConnected (frontier X) →
      ∃ f, HasPiecesOn (iteratedExp c (t + N + 10)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
        EqOn f g (frontier X))
    (hcut : ∀ (d t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → HasDepthLE X d → ¬ IsConnected (frontier X) →
      ∃ (t₁ N₁ : ℕ) (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
        (h₁ : ∀ x : X₁, FundamentalGroup X₁ x) (X₁' : Set (EuclideanSpace ℝ (Fin 3)))
        (h₁' : ∀ x : X₁', FundamentalGroup X₁' x)
        (g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        t₁ + N₁ + 10 ≤ iteratedExp c (t + N + 10) ∧ IsSeifertLevel t₁ X₁ h₁ ∧
        IsSeifertLevel t₁ X₁' h₁' ∧ HasPiecesOn N₁ g₁ (frontier X₁) ∧
        IsSeifertMatched X₁ h₁ X₁' h₁' g₁ ∧
        (IsConnected (frontier X₁) ∨ ∃ e < d, HasDepthLE X₁ e) ∧
        ∀ (K : ℕ) (f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
          HasPiecesOn K f₁ X₁ → ContinuousOn f₁ X₁ → BijOn f₁ X₁ X₁' →
          EqOn f₁ g₁ (frontier X₁) →
          ∃ f, HasPiecesOn (K + iteratedExp c (t + N + 10)) f X ∧ ContinuousOn f X ∧
            BijOn f X X' ∧ EqOn f g (frontier X))
    {d t N : ℕ} {P : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hP : IsPolyhedronWith t P)
    (hP' : IsPolyhedronWith t (H '' P)) (hconn : IsConnected P)
    (hirr : Manifold3.IsIrreducible P) (hman : TopManifold.IsTopologicalManifold 3 P)
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hd : HasDepthLE P d) (hS : Nonempty (Manifold3.SeifertFibration P))
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P)) :
    ∃ f, HasPiecesOn (iteratedExp ((d + 2) ^ 24) (t + N + 10)) f P ∧ ContinuousOn f P ∧
      BijOn f P (H '' P) ∧ EqOn f g (frontier P) := by
  obtain ⟨h, hh⟩ := hfibre t P hP hconn hirr hman htor hS
  obtain ⟨h', hh', hm⟩ := hh.exists_image H hgH
  have htor' : ∀ y ∈ frontier (H '' P),
      Nonempty (connectedComponentIn (frontier (H '' P)) y ≃ₜ Circle × Circle) := by
    rw [← H.image_frontier]
    rintro _ ⟨x, hx, rfl⟩
    rw [← H.image_connectedComponentIn hx]
    exact ⟨(H.image _).symm.trans (htor x hx).some⟩
  have hlevel' : IsSeifertLevel t (H '' P) h' :=
    ⟨hP', hconn.image H H.continuous.continuousOn,
      (by have := hman.t2Space; exact hirr.transfer_homeomorph (H.image P)),
      hman.of_homeomorph (H.image P), htor', hh'⟩
  obtain ⟨f, hf, hrest⟩ := exists_pieces_of_levels hone hcut
    (⟨hP, hconn, hirr, hman, htor, hh⟩ : IsSeifertLevel t P h) hlevel' hd hg hm
  exact ⟨f, hf.mono (iteratedExp_le_iteratedExp (seifertHeight_le hc d) le_rfl), hrest⟩

end LowDimensionalTopology.Tower
