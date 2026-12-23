/-
A level with one torus and a fibre drilled out of its collar.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Collar.Bounded
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Lemmas.LowDimensionalTopology.Tower.CollarDrill

/-!
# Drilled levels

The frontier of a level is a torus with flat coordinates in which the first coordinate circle has
the class of the fibre.  In a bounded collar the fibre of second coordinate one half at height one
half is drilled out, by a solid torus that is a product of that circle with a square.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsCollarDrilled`: a drilled level with its collar and coordinates.
* `LowDimensionalTopology.Tower.exists_isCollarDrilled`: a bounded one.
-/

open Set Diagram Complex
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A collar of a level, coordinates of its torus with the fibre as first circle, and the solid
torus round the middle circle in the collar. -/
structure IsCollarDrilled (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x)
    (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ)
    (N : ℕ) (χ : ℂ → EuclideanSpace ℝ (Fin 3)) (d : EuclideanSpace ℝ (Fin 3) → ℂ)
    (τ : SolidTori 1) : Prop where
  continuousOn : ContinuousOn c (frontier X ×ˢ Icc (0 : ℝ) 1)
  mapsTo : MapsTo c (frontier X ×ˢ Icc (0 : ℝ) 1) X
  invOn : InvOn ci c (frontier X ×ˢ Icc (0 : ℝ) 1) (c '' (frontier X ×ˢ Icc (0 : ℝ) 1))
  continuousOn_inv : ContinuousOn ci (c '' (frontier X ×ˢ Icc (0 : ℝ) 1))
  zero : ∀ x ∈ frontier X, c (x, 0) = x
  nhds : ∀ x ∈ frontier X, c '' (frontier X ×ˢ Ico (0 : ℝ) 1) ∈ nhdsWithin x X
  chart : IsTorusChart N (frontier X) χ d
  fibre : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = χ 0 → ∃ l : Path x x,
    (∀ s : unitInterval, (l s : EuclideanSpace ℝ (Fin 3)) = χ ((s : ℝ) : ℂ)) ∧
      fromPath (qmk l) = h x
  closure_subset : closure τ.openSet ⊆ interior X
  openSet_eq : τ.openSet = (fun p : ℂ × ℝ => c (χ p.1, p.2)) ''
    {p | |Int.fract p.1.im - 1 / 2| < 1 / 4 ∧ |p.2 - 1 / 2| < 1 / 4}
  core : ∀ u : ℝ, τ.map 0 (Circle.exp u, 0) =
    c (χ ((u / (2 * Real.pi) : ℝ) + (1 / 2 : ℝ) * I), 1 / 2)

/-- The size of a drilled level is a power of the size of the collar. -/
theorem drilledSize_le {a K N t : ℕ} (ha : 30 ≤ a) (hK : K ≤ a) (ht : t + N + 1 ≤ a) :
    128 * t + 2 * (4 * (K * (N + 1)) + 1) ^ 2 + 2 ≤ a ^ 8 := by
  have h₁ : K * (N + 1) ≤ a * a := Nat.mul_le_mul hK (by omega)
  have h₄ : 4 * (K * (N + 1)) + 1 ≤ a ^ 3 := by
    have : 5 * (a * a) ≤ a * (a * a) := Nat.mul_le_mul_right _ (by omega)
    have : 1 ≤ a * a := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [pow_succ', sq]
    omega
  have h₅ : (4 * (K * (N + 1)) + 1) ^ 2 ≤ a ^ 6 :=
    (Nat.pow_le_pow_left h₄ 2).trans_eq (by ring)
  have h₆ : 128 * t ≤ a ^ 6 :=
    calc 128 * t ≤ a ^ 2 * a := Nat.mul_le_mul (by nlinarith) (by omega)
      _ = a ^ 3 := by ring
      _ ≤ a ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₇ : 2 ≤ a ^ 6 := le_trans (by omega) (Nat.le_self_pow (by norm_num) a)
  calc 128 * t + 2 * (4 * (K * (N + 1)) + 1) ^ 2 + 2 ≤ 4 * a ^ 6 := by omega
    _ ≤ a ^ 2 * a ^ 6 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = a ^ 8 := by ring

/-- **A bounded drilled level.** -/
theorem exists_isCollarDrilled {t N : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} {χ : ℂ → EuclideanSpace ℝ (Fin 3)}
    {d : EuclideanSpace ℝ (Fin 3) → ℂ} (hX : IsSeifertLevel t X h)
    (hχ : IsTorusChart N (frontier X) χ d)
    (hfibre : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = χ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : EuclideanSpace ℝ (Fin 3)) = χ ((s : ℝ) : ℂ)) ∧
        fromPath (qmk l) = h x) :
    ∃ c ci τ, IsCollarDrilled X h c ci N χ d τ ∧
      HasPiecesOn (iteratedExp 30 (t + 30)) c (frontier X ×ˢ Icc (0 : ℝ) 1) ∧
      HasPiecesOn (iteratedExp 30 (t + 30)) ci (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) ∧
      IsPolyhedronWith (iteratedExp 40 (t + N + 30)) (X \ τ.openSet) := by
  obtain ⟨c, ci, hc, hmaps, hinv, hci, hc0, hnhd, -, hcp, hcip⟩ :=
    exists_collar hX.polyhedron hX.isManifold
  obtain ⟨τ, hτ, hY, hO, hcore⟩ :=
    exists_collarDrill hX.polyhedron hc hmaps hinv hci hc0 hnhd hcip hχ
  refine ⟨c, ci, τ, ⟨hc, hmaps, hinv, hci, hc0, hnhd, hχ, hfibre, hτ, hO, hcore⟩, hcp, hcip,
    hY.mono ?_⟩
  set x := t + N + 30
  have hx : 30 ≤ x := by omega
  have h₂ : 128 * t + 2 * (4 * (iteratedExp 30 (t + 30) * (N + 1)) + 1) ^ 2 + 2 ≤
      iteratedExp 34 x := by
    have hxa := self_le_iteratedExp 30 x
    have h₃ := drilledSize_le (hx.trans hxa) (iteratedExp_mono_right 30 (show t + 30 ≤ x by omega))
      (show t + N + 1 ≤ iteratedExp 30 x from le_trans (by omega) hxa)
    exact h₃.trans ((iteratedExp_pow_le (by omega) le_rfl (le_trans (by omega : 8 ≤ x) hxa)).trans
      (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
  have hbig : 200 ^ 12 ≤ iteratedExp 37 x := by
    have h200 : 200 ≤ iteratedExp 34 x :=
      le_trans (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hx :
        2 ^ 30 ≤ 2 ^ x)) ((iteratedExp_succ 0 x).symm.le.trans
          (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
    exact iteratedExp_pow_le (by omega) h200 (le_trans (by omega) (self_le_iteratedExp _ _))
  exact (iteratedExp_mul_le (by omega) (iteratedExp_pow_le (by omega) h₂
    (le_trans (by omega) (self_le_iteratedExp _ _))) hbig).trans
    (iteratedExp_le_iteratedExp (by norm_num) le_rfl)

end LowDimensionalTopology.Tower

end
