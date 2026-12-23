import Canon.Lemmas.ClassicalLanglands.IdealSheafComap
import Canon.Lemmas.FurtherNotions.EllipticCurve.Thickening
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Infinitesimal neighbourhoods of a closed subscheme

The subscheme that a power of an ideal cuts out has the points of the subscheme of the ideal, and is
affine if that one is.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isAffine_subscheme_pow`
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {Y : Scheme.{u}}

/-- An ideal becomes zero on the subscheme that it cuts out. -/
theorem comap_subschemeι_self (I : Y.IdealSheafData) : I.comap I.subschemeι = ⊥ := by
  rw [← ker_inclusion le_rfl, show inclusion le_rfl = 𝟙 I.subscheme by
    rw [← cancel_mono I.subschemeι, inclusion_subschemeι, Category.id_comp]]
  exact Scheme.Hom.ker_eq_bot_of_isIso _

/-- A larger closed subscheme with the same points is covered by the smaller one. -/
theorem surjective_inclusion {I J : Y.IdealSheafData} (h : I ≤ J) (hs : I.support = J.support) :
    Surjective (inclusion h) := ⟨fun z ↦ by
  obtain ⟨z', hz'⟩ : I.subschemeι z ∈ Set.range J.subschemeι := by
    rw [range_subschemeι, ← hs, ← range_subschemeι]
    exact ⟨z, rfl⟩
  refine ⟨z', I.subschemeι.isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, inclusion_subschemeι, hz']⟩

/-- The infinitesimal neighbourhoods of an affine closed subscheme are affine. -/
theorem isAffine_subscheme_pow (I : Y.IdealSheafData) [IsAffine I.subscheme] (n : ℕ) :
    IsAffine (I ^ (n + 1)).subscheme := by
  induction n with
  | zero => rwa [zero_add, pow_one]
  | succ n ih =>
    have hle : I ^ (n + 1 + 1) ≤ I ^ (n + 1) := fun U ↦ by
      simpa using Ideal.pow_le_pow_right (Nat.le_succ (n + 1))
    let j := (I ^ (n + 1 + 1)).subschemeι
    let i := inclusion hle
    have : Surjective i :=
      surjective_inclusion hle ((support_pow_succ I (n + 1)).trans (support_pow_succ I n).symm)
    have h0 : I.comap j ^ (n + 1 + 1) = ⊥ := (comap_pow _ _ _).symm.trans (comap_subschemeι_self _)
    have hk : ∀ V (hV : IsAffineOpen V) a, i.app V a = 0 →
        a ∈ (I.comap j).ideal ⟨V, hV⟩ ^ (n + 1) := fun V hV a ha ↦ by
      rw [← Pi.pow_apply, ← ideal_pow, ← comap_pow, ← ker_inclusion hle, Scheme.Hom.ker_apply]
      exact ha
    have haff : IsAffineOpen (⊤ : (I ^ (n + 1 + 1)).subscheme.Opens) := by
      refine isAffineOpen_of_isAffineOpen_preimage i (fun V hV a b ha hb ↦ ?_) (isAffineOpen_top _)
      have h := Ideal.mul_mem_mul (hk V hV a ha) (hk V hV b hb)
      rw [← pow_add] at h
      replace h := Ideal.pow_le_pow_right (by omega : n + 1 + 1 ≤ n + 1 + (n + 1)) h
      rwa [← Pi.pow_apply, ← ideal_pow, h0] at h
    exact @IsAffine.of_isIso _ _ (Scheme.topIso (I ^ (n + 1 + 1)).subscheme).inv _ haff

end AlgebraicGeometry.Scheme.IdealSheafData
