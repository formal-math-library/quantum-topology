import Canon.AlgebraicTopology.Bordism.Unoriented.GeneratorClass
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace UnorientedCobordismRing

/-- `[ℝP⁰] = 1`: the point is the unit of `𝔑_*`.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 219 (pdf p. 227), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem realProjectiveClass_zero_eq_one : realProjectiveClass 0 = 1 :=
  realProjectiveClass_zero

/-- `[ℝP⁰] · [ℝP²] = [ℝP²]`: multiplying by the class of the point changes nothing.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 219 (pdf p. 227), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem realProjectiveClass_zero_mul_two :
    realProjectiveClass 0 * realProjectiveClass 2 = realProjectiveClass 2 := by
  rw [realProjectiveClass_zero, one_mul]

/-- `[ℝP²]` lies in degree `2`.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem realProjectiveClass_two_mem_range_toRing :
    realProjectiveClass 2 ∈ Set.range (UnorientedCobordismGroup.toRing.{0} 2) :=
  realProjectiveClass_mem_range_toRing 2

/-- `u₂ = [ℝP²]` lies in degree `2`.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem evenGeneratorClass_one_mem_range_toRing :
    evenGeneratorClass 1 ∈ Set.range (UnorientedCobordismGroup.toRing.{0} 2) :=
  evenGeneratorClass_mem_range_toRing 1

/-- The tie applied at `u₂`: `u₂` is the class of a closed smooth surface that has two distinct
points, is homeomorphic to `unorientedGenerator 2` (`ℝP²`), and is not homeomorphic to
`unorientedGenerator 1`, which is empty (`1 = 2¹ − 1` carries no generator).
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem evenGeneratorClass_one_tie :
    ∃ (s : SingularManifold.{0} PUnit.{1} ∞ (𝓡 (2 * 1))) (_ : T2Space s.M),
      evenGeneratorClass 1 = UnorientedCobordismRing.mk s ∧
        Nonempty (s.M ≃ₜ unorientedGenerator 2) ∧ Nontrivial s.M ∧
          IsEmpty (s.M ≃ₜ unorientedGenerator 1) := by
  have hempty : IsEmpty (unorientedGenerator 1) := by
    have hp : padicValNat 2 (1 + 1) = 1 := padicValNat.self (by norm_num)
    unfold unorientedGenerator
    rw [if_neg (by decide)]
    simp only [hp]
    rw [dif_neg (by norm_num)]
    exact inferInstanceAs (IsEmpty PEmpty)
  have hpts : Nontrivial (ℙ ℝ (Fin 3 → ℝ)) := by
    have h₀ : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
    have h₁ : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 1
    refine ⟨⟨Projectivization.mk ℝ _ h₀, Projectivization.mk ℝ _ h₁, fun e => ?_⟩⟩
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ h₀ h₁).1 e
    have h := congrFun ht 0
    simp at h
  obtain ⟨s, hs, he, ⟨f⟩⟩ := exists_homeomorph_unorientedGenerator 1
  have : Nontrivial (unorientedGenerator 2) := by
    unfold unorientedGenerator
    rw [if_pos (by decide)]
    exact hpts
  have hn : Nontrivial s.M := f.symm.injective.nontrivial
  refine ⟨s, hs, he, ⟨f⟩, hn, ⟨fun g => ?_⟩⟩
  obtain ⟨x⟩ := hn.to_nonempty
  exact hempty.false (g x)

/-- Degenerate: `u₀ = [ℝP⁰] = 1`, the convention at `i = 0`, where Thom's theorem
has no generator.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 219 (pdf p. 227), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem evenGeneratorClass_zero : evenGeneratorClass 0 = 1 :=
  realProjectiveClass_zero

end UnorientedCobordismRing
