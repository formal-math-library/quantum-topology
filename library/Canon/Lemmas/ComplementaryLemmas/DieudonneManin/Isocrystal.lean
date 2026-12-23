/-
The slope decomposition of isocrystals over an algebraically closed field.
-/
import Canon.Lemmas.ComplementaryLemmas.DieudonneManin.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Isocrystal

/-!
# The Dieudonné–Manin slope decomposition

A finite-dimensional isocrystal over an algebraically closed field of characteristic `p` is the
direct sum, over the rational numbers `α = r / s` in lowest terms, of the spans of the vectors `d`
with `Φ ^ s d = p ^ r • d`.
-/

set_option backward.isDefEq.respectTransparency.types false

open Module WittVector
open scoped Isocrystal

noncomputable section

namespace ComplementaryLemmas

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p]

/-- The Witt vectors over a perfect field with their Frobenius. -/
def wittFrobeniusLift [PerfectRing k p] : FrobeniusLift p (WittVector p k) k where
  π := p
  res := WittVector.constantCoeff
  τ := WittVector.frobenius
  res_surjective x := ⟨teichmuller p x, teichmuller_coeff_zero p x⟩
  res_eq_zero_iff x := by
    rw [← Ideal.mem_span_singleton]
    exact (WittVector.mem_span_p_iff_coeff_zero_eq_zero x).symm
  τ_π := map_natCast _ p
  res_τ x := coeff_frobenius_charP p x 0
  complete := inferInstance

/-- The fraction field of the Witt vectors over a perfect field with its Frobenius. -/
def wittFractionLift [PerfectRing k p] : FractionLift (wittFrobeniusLift p k) K(p, k) where
  σ := φ(p, k)
  σ_algebraMap a := IsFractionRing.ringEquivOfRingEquiv_algebraMap (frobeniusEquiv p k) a
  injective := IsFractionRing.injective _ _
  π_ne_zero := WittVector.p_nonzero p k
  exists_eq c hc := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) c
    have hp0 : algebraMap (WittVector p k) K(p, k) p ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (WittVector.p_nonzero p k)
    obtain ⟨m, u, rfl⟩ := exists_eq_pow_p_mul' a fun h => hc (by rw [h, map_zero, zero_div])
    obtain ⟨n, v, rfl⟩ := exists_eq_pow_p_mul' b (nonZeroDivisors.ne_zero hb)
    refine ⟨m - n, u * (v⁻¹ : (WittVector p k)ˣ), ?_, ?_⟩
    · exact ((u * v⁻¹).isUnit.map (WittVector.constantCoeff : WittVector p k →+* k)).ne_zero
    · have hv : algebraMap (WittVector p k) K(p, k) v ≠ 0 := (v.isUnit.map _).ne_zero
      have hv' : algebraMap (WittVector p k) K(p, k) ((v⁻¹ : (WittVector p k)ˣ) : WittVector p k) =
          (algebraMap (WittVector p k) K(p, k) v)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, Units.inv_mul, map_one]
      rw [show (wittFrobeniusLift p k).π = p from rfl, map_mul, map_mul, map_mul, map_pow, map_pow,
        hv', zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
      field_simp

variable [IsAlgClosed k] (V : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V]
  [FiniteDimensional K(p, k) V]

/-- **Dieudonné–Manin**: a finite-dimensional isocrystal over an algebraically closed field is the
direct sum, over the rational numbers `r / s` in lowest terms, of the spans of the vectors `d` with
`Φ ^ s d = p ^ r • d`. -/
theorem isInternal_span_slope : DirectSum.IsInternal fun α : ℚ => Submodule.span K(p, k)
    {d : V | (⇑(Isocrystal.frobenius p k (V := V)))^[α.den] d = (p : K(p, k)) ^ α.num • d} := by
  set E := wittFractionLift p k
  let φ : AddMonoid.End V := (Isocrystal.frobenius p k (V := V)).toLinearMap.toAddMonoidHom
  have hφ : ∀ (c : K(p, k)) (x : V), φ (c • x) = E.σ c • φ x :=
    fun c x => (Isocrystal.frobenius p k (V := V)).map_smulₛₗ c x
  have hbij : Function.Bijective φ := (Isocrystal.frobenius p k (V := V)).bijective
  have hset : ∀ α : ℚ, Submodule.span K(p, k) {d : V |
      (⇑(Isocrystal.frobenius p k (V := V)))^[α.den] d = (p : K(p, k)) ^ α.num • d} =
        E.slopeSpan φ {α} := fun α => by
    rw [FractionLift.slopeSpan]
    congr 1
    ext d
    simp only [FractionLift.eigenvectors, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
    rw [show (wittFrobeniusLift p k).π = p from rfl, map_natCast]
    rfl
  simp only [hset]
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · refine iSupIndep_def.2 fun α => (E.disjoint_slopeSpan hφ hp.out.one_lt hbij.1
      (disjoint_compl_right (a := ({α} : Set ℚ)))).mono_right (iSup₂_le fun β hβ => ?_)
    exact Submodule.span_mono fun d ⟨γ, hγ, h⟩ => ⟨γ, by rw [hγ]; exact hβ, h⟩
  · rw [← top_le_iff, ← E.slopeSpan_univ hφ hp.out.one_lt
      (FractionRing.frobenius p k).surjective hbij, FractionLift.slopeSpan, Submodule.span_le]
    rintro d ⟨β, -, h⟩
    exact Submodule.mem_iSup_of_mem β (Submodule.subset_span ⟨β, rfl, h⟩)

end ComplementaryLemmas
