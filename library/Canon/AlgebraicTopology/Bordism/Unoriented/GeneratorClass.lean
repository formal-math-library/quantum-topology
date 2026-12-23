import Canon.AlgebraicTopology.Bordism.Unoriented.GradedCupPow
import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.AlgebraicTopology.Bordism.Basic

open scoped Manifold ContDiff

namespace UnorientedCobordismRing

/-- `ℝP⁰` is a single point: any two lines of `ℝ¹` agree.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 219 (pdf p. 227), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem subsingleton_realProjectiveSpace_zero : Subsingleton (FinRealProjectiveSpace 0) := by
  refine ⟨fun p q => ?_⟩
  have hp := FinRealProjectiveSpace.affineInv_affineCoord (n := 0) 0 (p := p)
  have hq := FinRealProjectiveSpace.affineInv_affineCoord (n := 0) 0 (p := q)
  obtain ⟨j, hj⟩ := FinRealProjectiveSpace.exists_mem_affineDomain (n := 0) p
  obtain ⟨k, hk⟩ := FinRealProjectiveSpace.exists_mem_affineDomain (n := 0) q
  fin_cases j
  fin_cases k
  rw [← hp hj, ← hq hk, Subsingleton.elim (FinRealProjectiveSpace.affineCoord 0 p)
    (FinRealProjectiveSpace.affineCoord 0 q)]

/-- The class `[ℝPⁿ] ∈ 𝔑_*` of real projective `n`-space, the closed smooth manifold
`FinRealProjectiveSpace.singularManifold n` (Hausdorff by `FinRealProjectiveSpace.instT2Space`).

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
noncomputable def realProjectiveClass (n : ℕ) : UnorientedCobordismRing.{0} :=
  @UnorientedCobordismRing.mk _ (FinRealProjectiveSpace.singularManifold n)
    (FinRealProjectiveSpace.instT2Space n)

/-- `[ℝPⁿ]` lies in degree `n`: it is the image of the bordism class of `ℝPⁿ` in `𝔑ₙ` under the
degree inclusion `𝔑ₙ →+ 𝔑_*`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem realProjectiveClass_mem_range_toRing (n : ℕ) :
    realProjectiveClass n ∈ Set.range (UnorientedCobordismGroup.toRing.{0} n) :=
  have : T2Space (FinRealProjectiveSpace.singularManifold n).M :=
    FinRealProjectiveSpace.instT2Space n
  ⟨UnorientedBordismGroup.mk (FinRealProjectiveSpace.singularManifold n), rfl⟩

/-- `[ℝP⁰] = 1`: the point `ℝP⁰` is the unit of `𝔑_*`.

See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 219 (pdf p. 227), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem realProjectiveClass_zero : realProjectiveClass 0 = 1 := by
  refine (RingQuot.mkRingHom_rel (SingularManifold.UnorientedRingRel.unit
    ⟨FinRealProjectiveSpace.singularManifold 0, FinRealProjectiveSpace.instT2Space 0⟩
    ⟨?_⟩)).trans (map_one _)
  exact { default := FinRealProjectiveSpace.affineInv (n := 0) 0 0
          uniq := fun _ => @Subsingleton.elim _ subsingleton_realProjectiveSpace_zero _ _ }

/-- Thom's generator `u₂ᵢ = [ℝP²ⁱ]` of the unoriented cobordism ring `𝔑_*` in degree `2i`: the
class of real projective `2i`-space. Only the even generators are rendered; the odd ones are not
rendered here. At `i = 0` the value is `[ℝP⁰] = 1`, which is no generator (Thom's `uᵢ` have
`i > 1`): a convention.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
noncomputable def evenGeneratorClass (i : ℕ) : UnorientedCobordismRing.{0} :=
  realProjectiveClass (2 * i)

/-- `u₂ᵢ` lies in degree `2i`.
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem evenGeneratorClass_mem_range_toRing (i : ℕ) :
    evenGeneratorClass i ∈ Set.range (UnorientedCobordismGroup.toRing.{0} (2 * i)) :=
  realProjectiveClass_mem_range_toRing (2 * i)

/-- The tie to the library's `unorientedGenerator`: `u₂ᵢ` is the class of a closed smooth
`2i`-manifold whose space is homeomorphic to `unorientedGenerator (2 * i)` (`ℝP²ⁱ`).
See more: May, A concise course in algebraic topology, Ch. 25 §1, p. 220 (pdf p. 228), prose.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem exists_homeomorph_unorientedGenerator (i : ℕ) :
    ∃ (s : SingularManifold.{0} PUnit.{1} ∞ (𝓡 (2 * i))) (_ : T2Space s.M),
      evenGeneratorClass i = UnorientedCobordismRing.mk s ∧
        Nonempty (s.M ≃ₜ unorientedGenerator (2 * i)) := by
  refine ⟨FinRealProjectiveSpace.singularManifold (2 * i),
    FinRealProjectiveSpace.instT2Space (2 * i), rfl, ?_⟩
  unfold unorientedGenerator
  rw [if_pos (even_two_mul i)]
  exact ⟨FinRealProjectiveSpace.homeomorphPi (2 * i)⟩

end UnorientedCobordismRing
