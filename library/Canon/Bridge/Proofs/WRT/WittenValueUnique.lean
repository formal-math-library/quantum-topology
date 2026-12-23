/-
Witten's normalisation of the quantum invariant has exactly one value.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Bridge.Proofs.WRT.KirbyMelvinValue
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.WRT.WittenQuotient
import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti

/-!
# The values of Witten's invariant

A surgery diagram of a closed oriented 3-manifold gives, in the normalisation of Kirby and Melvin,
a power of `√(2/r) sin(π/r)` times the number `τ_ζ` of `WRT.IsValue`, which does not depend on the
diagram.  The exponent, the nullity of the linking matrix, is the first Betti number.  So both
`τ_r` and `Z_r` have exactly one value on every closed connected oriented 3-manifold, in every
universe and over every model.

## Main results

* `WRT.IsKirbyMelvinValue.unique`: there is at most one value of `τ_r`.
* `WRT.IsKirbyMelvinValue.existsUnique`: there is exactly one value of `τ_r`.
* `WRT.IsWittenValue.existsUnique`: there is exactly one value of `Z_r`.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Metric Module

namespace WRT

open Canon Diagram

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'} {r : ℕ} {t : ℂ}

/-- Oriented diffeomorphic manifolds have the same values of `τ_r`. -/
theorem IsKirbyMelvinValue.of_diffeomorphic (h : IsKirbyMelvinValue r M o t)
    (hd : o.Diffeomorphic o') : IsKirbyMelvinValue r M' o' t := by
  obtain ⟨hr, D, q, f, ⟨n, L, hP, hS⟩, ht⟩ := h
  exact ⟨hr, D, q, f, ⟨n, L, hP, hS.of_diffeomorphic hd⟩, ht⟩

end Model

variable {r : ℕ} {M : BordismB.ClosedOrientedManifold 3} {t : ℂ}

/-- A value of `τ_r` is the power of `√(2/r) sin(π/r)` with the first Betti number as exponent
times the value at the root `wittenRoot r` of the invariant `τ_ζ`. -/
theorem IsKirbyMelvinValue.exists_isValue (h : IsKirbyMelvinValue r M.carrier M.orientation t) :
    ∃ s, IsValue r (wittenRoot r) M.carrier M.orientation s ∧
      t = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ^ (bettiNumber ℚ 1 M.carrier).toNat * s := by
  obtain ⟨hr, P, q, f, ⟨n, L, hP, hS⟩, rfl⟩ := h
  refine ⟨_, ⟨n, L, hS, Or.inr ⟨Nat.le_of_succ_le hr, P, q, f, hP, rfl⟩⟩, ?_⟩
  obtain ⟨F, e, D, hL, hf, hD, -, hp, hq⟩ := exists_colouredSum_and_inertia_eq hP
  obtain ⟨-, -, -, -, e', -⟩ := hP
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  obtain ⟨g, -⟩ := hS.areOrientedHomeomorphic_of_isSurgeryPresentation hN
    (Knot.IntFramedLink.isotopicB_of_toLink hL hf)
  have hb := hN.toNat_bettiNumber_add_sigma
  rw [← Canon.bettiNumber_congr ℚ g.toHomotopyEquiv 1] at hb
  have hcard : Fintype.card P.Component = F.numComponents := by
    rw [Fintype.card_congr e', ← Fintype.card_congr e.symm, Fintype.card_fin]
  obtain ⟨hp', hq'⟩ := hD.indices_eq_inertia
  rw [IsKirbyMelvinValue.diagramValue, rank_eq_posInertia_add_negInertia
    (Matrix.IsHermitian.ext fun i j => by
      simpa using congrArg (Int.cast : ℤ → ℝ) ((isSymm_framedLinkingMatrix P q f).apply i j)),
    hp, hq, hp', hq', hcard]
  congr 2
  exact Nat.sub_eq_of_eq_add hb.symm

/-- Witten's root of level `r` is minus a primitive `4r`-th root of unity. -/
theorem exists_wittenRoot_eq_neg (hr : 2 ≤ r) :
    ∃ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (4 * r) ∧ wittenRoot r = -a :=
  ⟨Units.mk0 (Complex.exp (π * Complex.I / (2 * r))) (Complex.exp_ne_zero _), by
    rw [Units.val_mk0]
    convert Complex.isPrimitiveRoot_exp (4 * r) (by omega) using 2
    push_cast
    ring, Units.ext rfl⟩

/-- A closed oriented 3-manifold in the lowest universe has at most one value of `τ_r`. -/
theorem IsKirbyMelvinValue.unique_closedOrientedManifold {t' : ℂ}
    (h : IsKirbyMelvinValue r M.carrier M.orientation t)
    (h' : IsKirbyMelvinValue r M.carrier M.orientation t') : t = t' := by
  obtain ⟨s, hs, rfl⟩ := h.exists_isValue
  obtain ⟨s', hs', rfl⟩ := h'.exists_isValue
  obtain ⟨a, ha, hroot⟩ := exists_wittenRoot_eq_neg (Nat.le_of_succ_le h.1)
  rw [hroot] at hs hs'
  rw [hs.eq_of_areOrientedHomeomorphic (Or.inr ⟨Nat.le_of_succ_le h.1, ha⟩) hs' (AreOrientedHomeomorphic.refl _)]

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}
  {r : ℕ} {t t' : ℂ}

/-- An oriented 3-manifold without boundary has at most one value of `τ_r`. -/
theorem IsKirbyMelvinValue.unique (h : IsKirbyMelvinValue r M o t)
    (h' : IsKirbyMelvinValue r M o t') : t = t' := by
  obtain ⟨-, -, -, -, ⟨n, L, -, hS⟩, -⟩ := id h
  have := hS.compactSpace
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other hS.finrank_eq
  exact IsKirbyMelvinValue.unique_closedOrientedManifold
    (M := BordismB.ClosedOrientedManifold.ofOther T) (h.of_diffeomorphic ⟨Φ, hΦ⟩)
    (h'.of_diffeomorphic ⟨Φ, hΦ⟩)

/-- Every closed connected oriented 3-manifold has exactly one value of `τ_r` at every level
`r ≥ 3`. -/
theorem IsKirbyMelvinValue.existsUnique [CompactSpace M] [ConnectedSpace M]
    (hE : finrank ℝ E = 3) (hr : 3 ≤ r) (o : Manifold.Orientation I M) :
    ∃! t, IsKirbyMelvinValue r M o t := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other hE
  have : ConnectedSpace (BordismB.ClosedOrientedManifold.ofOther T).carrier :=
    Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨t, ht⟩ := exists_isKirbyMelvinValue hr (BordismB.ClosedOrientedManifold.ofOther T)
  have h := ht.of_diffeomorphic (o' := o) ⟨Φ.symm, hΦ.diffeomorph_symm⟩
  exact ⟨t, h, fun t' h' => h'.unique h⟩

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- The values of `Z_r` are `√(2/r) sin(π/r)` times the values of `τ_r`. -/
theorem IsWittenValue.exists_eq_mul {z : ℂ} (h : IsWittenValue r M o z) :
    ∃ t, IsKirbyMelvinValue r M o t ∧ z = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * t := by
  obtain ⟨t, t₀, ht, ⟨o₀, ht₀⟩, -, rfl⟩ := h
  refine ⟨t, ht, ?_⟩
  rw [ht₀.unique (isKirbyMelvinValue_inv_circle_prod_sphere ht.1 o₀), Complex.ofReal_inv,
    div_inv_eq_mul, mul_comm]

/-- An oriented 3-manifold without boundary has at most one value of `Z_r`. -/
theorem IsWittenValue.unique {z z' : ℂ} (h : IsWittenValue r M o z)
    (h' : IsWittenValue r M o z') : z = z' := by
  obtain ⟨t, ht, rfl⟩ := h.exists_eq_mul
  obtain ⟨t', ht', rfl⟩ := h'.exists_eq_mul
  rw [ht.unique ht']

/-- Every closed connected oriented 3-manifold has exactly one value of `Z_r` at every level
`r ≥ 3`. -/
theorem IsWittenValue.existsUnique [CompactSpace M] [ConnectedSpace M]
    (hE : finrank ℝ E = 3) (hr : 3 ≤ r) (o : Manifold.Orientation I M) :
    ∃! z, IsWittenValue r M o z := by
  obtain ⟨t, ht, -⟩ := IsKirbyMelvinValue.existsUnique hE hr o
  exact ⟨_, ht.isWittenValue, fun z hz => hz.unique ht.isWittenValue⟩

end Closed

end WRT

end
