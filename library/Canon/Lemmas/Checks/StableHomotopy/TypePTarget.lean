import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Lemmas.StableHomotopy.LoopShift

/-!
# The target of a class with Type P on the sphere

A class of maps `Σᵐ MTH_m^β → Y` with partition function of Type P on the sphere `Sᵐ` exists only
for a target `Y` whose group `π_{m+1}` is isomorphic to `ℤ(1)`, an infinite cyclic group.

## Main results

* `Checks.TypePTarget.nonempty_mulEquiv_int`: the group `π_{m+1}` of the target of a class with
  Type P on the sphere is infinite cyclic.
* `Checks.TypePTarget.not_hasTypePOnSphere`: no class has Type P on the sphere when the group
  `π_{m+1}` of the target is not infinite cyclic.
-/

namespace Checks.TypePTarget

/-- A group that embeds in `ℂ` with the periods `2πi ℤ` of the exponential as its image is
infinite cyclic. -/
theorem nonempty_mulEquiv_int_of_periods {K : Type*} [Group K] {κ : K →* Multiplicative ℂ}
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) :
    Nonempty (K ≃* Multiplicative ℤ) := by
  obtain ⟨a, ha⟩ : Multiplicative.ofAdd (2 * (Real.pi : ℂ) * Complex.I) ∈ Set.range κ := by
    rw [hκr]
    exact Complex.exp_two_pi_mul_I
  have hpow (j : ℤ) : κ (a ^ j) = Multiplicative.ofAdd (j * (2 * (Real.pi : ℂ) * Complex.I)) := by
    rw [map_zpow, ha, ← ofAdd_zsmul, zsmul_eq_mul]
  refine ⟨(MulEquiv.ofBijective (zpowersHom K a) ⟨fun i j hij => ?_, fun b => ?_⟩).symm⟩
  · have h1 := (hpow i.toAdd).symm.trans ((congrArg κ hij).trans (hpow j.toAdd))
    have h2 := mul_right_cancel₀ Complex.two_pi_I_ne_zero (Multiplicative.ofAdd.injective h1)
    exact Multiplicative.toAdd.injective (Int.cast_injective h2)
  · have hb : κ b ∈ Set.range κ := ⟨b, rfl⟩
    rw [hκr] at hb
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hb
    exact ⟨Multiplicative.ofAdd j, hκ ((hpow j).trans (congrArg Multiplicative.ofAdd hj.symm))⟩

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- If some class of maps into `Y` has Type P on the sphere `Sᵐ`, the group `π_{m+1}` of `Y` is
isomorphic to `ℤ(1)`, an infinite cyclic group. -/
theorem nonempty_mulEquiv_int (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    {F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y}
    (h : T.HasTypePOnSphere k F) :
    Nonempty (Y.toSequentialSpectrum.homotopyGroup ((n + k : ℕ) + 1) ≃* Multiplicative ℤ) := by
  obtain ⟨A', Y', w, p, v, s, -, hv, -, -, r, κ, e, -, hκ, hκr, -⟩ := h
  obtain ⟨φ⟩ := nonempty_mulEquiv_int_of_periods hκ hκr
  exact ⟨((MulEquiv.ofBijective _ (hv ((n + k : ℕ) + 1))).trans
    (Y'.toSequentialSpectrum.loopHomotopyGroupEquiv (n + k : ℕ)).symm).trans φ⟩

/-- No class of maps into `Y` has Type P on the sphere `Sᵐ` when the group `π_{m+1}` of `Y` is not
isomorphic to `ℤ(1)`, an infinite cyclic group. -/
theorem not_hasTypePOnSphere (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (hY : IsEmpty (Y.toSequentialSpectrum.homotopyGroup ((n + k : ℕ) + 1) ≃* Multiplicative ℤ))
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y) :
    ¬ T.HasTypePOnSphere k F :=
  fun h => hY.false (nonempty_mulEquiv_int T k h).some

end Checks.TypePTarget
