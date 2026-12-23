import Canon.ConformalNet.Dual
import Canon.Lemmas.VonNeumann.ConnesFusion.Separable

/-!
# Separable sectors

A vacuum sector, a dualisable sector and an invertible sector between nets whose half circle
algebras act on separable spaces are separable.

## Main results

* `ConformalNet.Sector.IsVacuum.separableSpace`: vacuum sectors.
* `ConformalNet.Sector.IsDualizable.separableSpace`: dualisable sectors.
* `ConformalNet.Sector.IsInvertible.separableSpace`: invertible sectors.
-/

open VonNeumannAlgebra TopologicalSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule.IsUnitarilyEquivalent

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {X Y : Bimodule M N}

/-- Unitary equivalence is symmetric. -/
theorem symm (h : X.IsUnitarilyEquivalent Y) : Y.IsUnitarilyEquivalent X := by
  obtain ⟨U, hl, hr⟩ := h
  exact ⟨U.symm, fun x ξ => U.injective (by rw [U.apply_symm_apply, hl, U.apply_symm_apply]),
    fun y ξ => U.injective (by rw [U.apply_symm_apply, hr, U.apply_symm_apply])⟩

/-- A bimodule unitarily equivalent to a separable one is separable. -/
theorem separableSpace [SeparableSpace X.space] (h : X.IsUnitarilyEquivalent Y) :
    SeparableSpace Y.space := by
  obtain ⟨U, -, -⟩ := h
  exact U.surjective.denseRange.separableSpace U.continuous

/-- Of two unitarily equivalent bimodules both left actions are injective or neither is. -/
theorem left_injective (h : X.IsUnitarilyEquivalent Y) (hX : Function.Injective X.left) :
    Function.Injective Y.left := by
  obtain ⟨U, hU, -⟩ := h
  exact fun a b hab => hX (ContinuousLinearMap.ext fun v => U.injective (by rw [hU, hU, hab]))

end VonNeumannAlgebra.Bimodule.IsUnitarilyEquivalent

namespace ConformalNet.Sector

variable {A B : Net} {D E : BicolouredNet A B}

/-- A vacuum sector is separable. -/
theorem IsVacuum.separableSpace {V : Sector D D} (h : V.IsVacuum)
    [SeparableSpace (D.alg BiInterval.standard).space] : SeparableSpace V.space := by
  obtain ⟨S, hS⟩ := h
  have : SeparableSpace S.toBimodule.space := StandardForm.separableSpace S
  exact hS.separableSpace

variable [SeparableSpace (D.alg BiInterval.standard).space]
  [SeparableSpace (E.alg BiInterval.standard).space]

/-- A dualisable sector is separable. -/
theorem IsDualizable.separableSpace {H : Sector D E} (h : H.IsDualizable) :
    SeparableSpace H.space := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  exact a.separableSpace

/-- A sector with an inverse is separable. -/
theorem IsVerticalFusion.separableSpace_first {H : Sector D E} {K : Sector E D} {V : Sector D D}
    {W : Sector E E} (hV : IsVerticalFusion H K V) (hVv : V.IsVacuum)
    (hW : IsVerticalFusion K H W) (hWv : W.IsVacuum) : SeparableSpace H.space := by
  obtain ⟨S, R, hR⟩ := hV
  obtain ⟨T, R', hR'⟩ := hW
  obtain ⟨T', hT'⟩ := hWv
  have : SeparableSpace S.space := StandardForm.separableSpace S
  have : SeparableSpace V.toBimodule.space := hVv.separableSpace
  have : SeparableSpace R.toBimodule.space := hR.symm.separableSpace
  exact R.separableSpace_first (R'.left_injective_of_injective
    (hR'.symm.left_injective (hT'.left_injective T'.rep_injective)))

/-- An invertible sector is separable. -/
theorem IsInvertible.separableSpace {H : Sector D E} (h : H.IsInvertible) :
    SeparableSpace H.space := by
  obtain ⟨K, V, W, ⟨hV, hVv⟩, hW, hWv⟩ := h
  exact hV.separableSpace_first hVv hW hWv

end ConformalNet.Sector
