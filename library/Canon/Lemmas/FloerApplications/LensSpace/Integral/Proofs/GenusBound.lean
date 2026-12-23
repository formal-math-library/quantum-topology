/-
A positive lens space surgery has slope at least twice the genus plus two.
-/
import Canon.DehnSurgery.LensSpaceRealization.Proofs.Obstruction
import Canon.Lemmas.FloerApplications.LensSpace.Glue.Changemaker
import Canon.Lemmas.FloerApplications.LensSpace.Torsion.Proofs.Surgery

/-!
# The slope of a lens space surgery and the degree of the Alexander polynomial

If `S³_p(K)`, `p ≥ 2`, is a lens space, then `p` is the norm of a changemaker of sum `p - 2 g`, `g`
the least index at which the torsion coefficient vanishes.  A changemaker of norm at least two has
sum at least two, so `2 g + 2 ≤ p` (Greene).  Hence a diagram of the knot of width `2 g` is narrow
enough at the slope `p`.

## Main results

* `FarFloer.LensSpace.exists_degree_bound_of_lensSpace_surgery`
-/

open Metric Finset
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FarFloer.LensSpace

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- A changemaker of norm at least two has sum at least two. -/
theorem two_le_sum_of_isChangemaker {n : ℕ} {σ : Fin (n + 1) → ℤ} (h : Greene.IsChangemaker σ)
    (h2 : 2 ≤ ∑ j, σ j ^ 2) : 2 ≤ ∑ j, σ j := by
  have hpos : ∀ j, 1 ≤ σ j := fun j => h.zero_eq ▸ h.monotone (Fin.zero_le j)
  have hcard : ((n + 1 : ℕ) : ℤ) ≤ ∑ j, σ j := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => hpos j)
    simp
  rcases n with _ | n
  · simp [h.zero_eq] at h2
  · push_cast at hcard
    omega

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p : ℕ} {q : ℤ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}
  {Δ : ℤ[T;T⁻¹]}

/-- **The bound on the slope.**  If the surgery of slope `p ≥ 2` is a lens space, the degree `g`
of the normalised Alexander polynomial has `2 g + 2 ≤ p`. -/
theorem exists_degree_bound_of_lensSpace_surgery (hT : T.IsZeroFramed) (hp : 2 ≤ p)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    (hL : Manifold3.IsOrientedLensSpace p q oL) (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    ∃ g : ℕ, 2 * g + 2 ≤ p ∧ IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g := by
  obtain ⟨k, η, j, hk, hid⟩ := exists_torsion_identity hT (by omega) hM hL hh hΔ
  obtain ⟨-, π, hπ, -⟩ := id hL
  obtain ⟨l, hl, hnum, hden⟩ := Greene.exists_string (p : ℤ) (q % p)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
    (by
      obtain ⟨a, b, hab⟩ := hπ.isCoprime (by omega)
      exact ⟨a + b * (q / p), b, by linear_combination hab + b * Int.emod_def q p⟩)
  obtain ⟨g₁, N, a, hg₁, htop, hnat, hdich, hsymm, hN, -, heqn⟩ :=
    exists_leastSquare_of_lensSpace_surgery hT hp hM hL h hh hΔ hk ⟨η, j, hid⟩ hl hnum
      (hden ▸ Int.mod_modEq q p)
  -- the degree
  obtain ⟨e, -⟩ := hπ.exists_homeomorph_lensSpace
  have := hπ.compactSpace
  have := hπ.connectedSpace
  have := hπ.t2Space (by omega)
  have := h.symm.compactSpace
  have := h.symm.t2Space
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  have hc : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x =>
    funext fun i => by fin_cases i; rfl
  rw [hc, hc] at hM
  obtain ⟨g, hgg, hzero, -, -⟩ := exists_genus_of_isLSpace hT (by omega) hM
    (Knot.isLSpace_lensSpace_of_homeomorph (by omega) (hπ.isCoprime (by omega))
      (e.trans h.symm)) hΔ
  refine ⟨g, ?_, hgg⟩
  -- the torsion numbers decrease to zero
  set V : ℕ → ℕ := fun i => (foldedTorsion Δ p (min i (p / 2) : ℕ)).toNat with hV
  have hmin : ∀ i, i ≤ p → V (min i (p - i)) = (foldedTorsion Δ p i).toNat := fun i hi => by
    simp only [hV]
    rcases le_total i (p - i) with e | e
    · rw [min_eq_left e, min_eq_left (by omega)]
    · rw [min_eq_right e, min_eq_left (by omega), hsymm i hi]
  have h' : ∀ i : ℕ, i ≤ p → leastSquare l (N + 2 * a * i) =
      l.length + 1 - (2 * (i : ℚ) - p) ^ 2 / p + 8 * V (min i (p - i)) := fun i hi => by
    rw [hmin i hi, heqn i hi]
    ring
  obtain ⟨i₀, hi₀, h₀⟩ := exists_zero_of_leastSquare hl hnum hp hN h'
  obtain ⟨hanti, hend⟩ := hdich.resolve_left fun hpos =>
    (hpos i₀ hi₀).ne' (by simpa only [hV, min_eq_left (show i₀ ≤ p / 2 by omega)] using h₀)
  have hVanti : Antitone V := fun i j hij =>
    hanti (show 2 * min i (p / 2) ≤ p by omega) (show 2 * min j (p / 2) ≤ p by omega)
      (min_le_min_right _ hij)
  have hex : ∃ i, V i = 0 := ⟨p / 2, by simp only [hV, min_self, hend]⟩
  obtain ⟨τ, hτ, hnorm, hsum, -, -⟩ := exists_changemaker_of_leastSquare hl hnum hp hN hVanti
    ⟨Nat.find_spec hex, fun i hi => Nat.find_min' hex hi⟩ h'
  have hτ2 := two_le_sum_of_isChangemaker hτ (by
    simp only [sq]
    exact le_of_le_of_eq (by exact_mod_cast hp) hnorm.symm)
  -- the least zero is not below the degree
  have hle : Nat.find hex ≤ p / 2 := Nat.find_min' hex (by simp only [hV, min_self, hend])
  set g' := Nat.find hex with hg'
  have hz : (foldedTorsion Δ p g').toNat = 0 := by
    have hs : V g' = 0 := Nat.find_spec hex
    simpa only [hV, min_eq_left hle] using hs
  rw [foldedTorsion_eq (by omega) (fun j hj => htop j (by omega)) (by omega)] at hz
  have hz' : torsionCoeff Δ g' = 0 := by
    have := hnat g'
    rw [foldedTorsion_eq (by omega) (fun j hj => htop j (by omega)) (by omega)] at this
    omega
  have := (hzero g').1 hz'
  rw [Int.abs_natCast] at this
  omega

end FarFloer.LensSpace
