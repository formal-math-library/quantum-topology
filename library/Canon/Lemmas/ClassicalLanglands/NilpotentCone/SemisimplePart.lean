/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/Weights/Killing.lean
  Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash
-/
/-
Semisimple elements of a Lie algebra with non-degenerate Killing form.
-/
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.JordanChevalley

/-!
# Semisimple parts and Cartan subalgebras

In a finite-dimensional Lie algebra with non-degenerate Killing form over an algebraically closed
field, the semisimple part of `ad h` is a derivation, hence inner: an eigenvector of `ad h` is an
eigenvector, of the same eigenvalue, of a semisimple element.  Over any infinite field a semisimple
element of a Lie algebra lies in a Cartan subalgebra.

## Main results

* `LieAlgebra.exists_isSemisimple_lie_eq_smul`: the semisimple element.
* `LieAlgebra.exists_isCartanSubalgebra_mem_of_isSemisimple`: the Cartan subalgebra.
-/

open Module Module.End

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- An eigenvector of an inner derivation is an eigenvector of a semisimple one. -/
theorem exists_isSemisimple_lie_eq_smul [IsAlgClosed K] [LieAlgebra.IsKilling K L] {h e : L} {c : K}
    (he : ⁅h, e⁆ = c • e) : ∃ s : L, (ad K L s).IsSemisimple ∧ ⁅s, e⁆ = c • e := by
  obtain ⟨N, -, S, hS₀, hN, hS, hSN⟩ := (ad K L h).exists_isNilpotent_isSemisimple
  replace hS₀ : Commute (ad K L h) S := Algebra.commute_of_mem_adjoin_self hS₀
  rw [eq_sub_of_add_eq hSN.symm] at hN
  have aux : ∀ {a : K} {y : L}, y ∈ (ad K L h).maxGenEigenspace a → S y = a • y := by
    intro a y hy
    rw [maxGenEigenspace_eq] at hy
    exact apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hy hS₀ hS.isFinitelySemisimple hN
  have htop : ∀ y : L, y ∈ ⨆ a, (ad K L h).maxGenEigenspace a := fun y => by
    rw [iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  have hder : ∀ y z : L, S ⁅y, z⁆ = ⁅y, S z⁆ - ⁅z, S y⁆ := by
    intro y z
    induction htop y using Submodule.iSup_induction' with
    | mem a y hy =>
      induction htop z using Submodule.iSup_induction' with
      | mem b z hz =>
        rw [aux hy, aux hz, aux (LieModule.lie_mem_maxGenEigenspace_toEnd hy hz), lie_smul,
          lie_smul, ← lie_skew y z, add_smul]
        module
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp only [lie_add, add_lie, map_add, h₁, h₂]; abel
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [lie_add, add_lie, map_add, h₁, h₂]; abel
  obtain ⟨s, hs⟩ := LieDerivation.IsKilling.exists_eq_ad (⟨S, hder⟩ : LieDerivation K L L)
  have hS' : ad K L s = S := by
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply s, hs]
  refine ⟨s, hS'.symm ▸ hS, ?_⟩
  have : e ∈ (ad K L h).maxGenEigenspace c :=
    mem_maxGenEigenspace _ _ _ |>.2 ⟨1, by simp [he]⟩
  rw [← LieAlgebra.ad_apply (R := K), hS', aux this]

/-- A semisimple element lies in a Cartan subalgebra. -/
theorem exists_isCartanSubalgebra_mem_of_isSemisimple [Infinite K] {s : L}
    (hs : (ad K L s).IsSemisimple) : ∃ H : LieSubalgebra K L, H.IsCartanSubalgebra ∧ s ∈ H := by
  set l := LieSubalgebra.engel K s
  have hl : ∀ y ∈ l, ⁅s, y⁆ = 0 := by
    intro y hy
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff K s y).1 hy
    have := (hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace (0 : K)) ▸
      ((mem_maxGenEigenspace _ _ _).2 ⟨n, by simpa using hn⟩ :
        y ∈ (ad K L s).maxGenEigenspace 0)
    simpa [mem_eigenspace_iff] using this
  obtain ⟨x, hx⟩ := exists_isCartanSubalgebra_engel K l
  set c := LieSubalgebra.engel K x
  have hsc : (⟨s, LieSubalgebra.self_mem_engel K s⟩ : l) ∈ c := by
    refine (LieSubalgebra.mem_engel_iff K _ _).2 ⟨1, Subtype.ext ?_⟩
    simp only [pow_one, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    rw [← lie_skew, hl _ x.2, neg_zero]
  refine ⟨c.map l.incl, ⟨?_, ?_⟩, ⟨⟨s, LieSubalgebra.self_mem_engel K s⟩, hsc, rfl⟩⟩
  · have := hx.nilpotent
    exact (c.equivMapOfInjective (f := l.incl) Subtype.val_injective).nilpotent_iff_equiv_nilpotent.1
      this
  · refine le_antisymm (fun y hy => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hy
    have hyl : y ∈ l := by
      obtain ⟨z, hz, hzy⟩ := hy s ⟨⟨s, LieSubalgebra.self_mem_engel K s⟩, hsc, rfl⟩
      obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff K s (z : L)).1 z.2
      refine (LieSubalgebra.mem_engel_iff K s y).2 ⟨n + 1, ?_⟩
      have hzy' : ((z : L)) = ⁅y, s⁆ := hzy
      rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, ← lie_skew, ← hzy', map_neg, hn,
        neg_zero]
    have hyc : (⟨y, hyl⟩ : l) ∈ c.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro w hw
      obtain ⟨z, hz, hzy⟩ := hy w ⟨w, hw, rfl⟩
      have : z = ⁅(⟨y, hyl⟩ : l), w⁆ := Subtype.ext hzy
      exact this ▸ hz
    rw [hx.self_normalizing] at hyc
    exact ⟨⟨y, hyl⟩, hyc, rfl⟩

end LieAlgebra
