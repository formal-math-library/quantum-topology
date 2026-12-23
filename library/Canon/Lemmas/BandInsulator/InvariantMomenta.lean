import Canon.AltlandZirnbauer.BandInsulator
import Mathlib.GroupTheory.Index

/-!
# Point groups and invariant momenta

Over the translations a lattice symmetry is a finite group: a power of every element is a
translation, and every momentum has finitely many images.  At a momentum fixed by an antiunitary
element that commutes with a translation, the phase of the translation is a sign, and the same
holds for any twisting.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.exists_pow_mem_translations`: finite order modulo translations.
* `AltlandZirnbauer.LatticeSymmetry.finite_range_momentumAct`: the images of a momentum are finite.
* `KTheory.EquivariantTwist.scalar_sq_eq_one`: phases at points fixed by antilinear elements.
-/

noncomputable section

open AltlandZirnbauer

namespace KTheory.EquivariantTwist

/-- At a point fixed by an antilinear element that commutes with an element acting by phases, the
phase of that element is a sign. -/
theorem scalar_sq_eq_one (τ : EquivariantTwist) (g : τ.sym) (hg : τ.antilinearSign g = -1)
    (n : τ.kernel) (hn : g * n * g⁻¹ = n) (x : τ.space) (hx : τ.act g x = x) :
    τ.scalar n x * τ.scalar n x = 1 := by
  have h := τ.scalar_conj g n x
  rw [show (⟨g * n * g⁻¹, τ.normal.conj_mem n n.2 g⟩ : τ.kernel) = n from Subtype.ext hn, hx,
    hg, signAct, Units.val_neg, Units.val_one, zpow_neg, zpow_one] at h
  exact mul_eq_one_iff_eq_inv.2 h

end KTheory.EquivariantTwist

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} (σ : LatticeSymmetry d)

/-- A positive power of every element is a translation. -/
theorem exists_pow_mem_translations (g : σ.sym) : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ σ.translations := by
  obtain ⟨k, hk, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero σ.finiteIndex.index_ne_zero g
  exact ⟨k, hk, h⟩

/-- A momentum has only finitely many images. -/
theorem finite_range_momentumAct (χ : σ.Torus) :
    (Set.range fun g => σ.momentumAct g χ).Finite := by
  have := σ.finiteIndex
  let f : σ.sym ⧸ σ.translations → σ.Torus := Quotient.lift (fun g => σ.momentumAct g χ)
    fun a b hab => by
      have h : a⁻¹ * b ∈ σ.translations := QuotientGroup.leftRel_apply.1 hab
      rw [← mul_inv_cancel_left a b, σ.momentumAct_mul, σ.momentumAct_translation _ h]
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨QuotientGroup.mk g, rfl⟩

end AltlandZirnbauer.LatticeSymmetry

end
