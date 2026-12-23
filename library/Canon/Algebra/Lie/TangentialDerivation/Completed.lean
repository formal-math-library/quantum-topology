import Canon.Algebra.Lie.BakerCampbellHausdorff
import Mathlib.Algebra.Lie.Derivation.Basic

noncomputable section

namespace FreeLieAlgebra.completion

variable (R : Type*) [CommRing R] (X : Type*)

/-- Auxiliary definition with no counterpart in the source. The generator `x` read in the
completed free Lie algebra `FreeLieAlgebra.completion R X`, defined as the series `x t`, with
coefficient `x` in degree one and `0` in every other degree. The source names the generators only
in the uncompleted `lie_n`; this is their image in the completion, declared once so that the
tangential derivations below and the tangential automorphisms use one constant.
See more: Bar-Natan–Dancso, Finite type invariants of w-knotted objects II, §3, Definition 3.17,
pp. 19–20.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def gen (x : X) : FreeLieAlgebra.completion R X :=
  ⟨FreeAlgebra.toCompletion R X (FreeAlgebra.ι R x), fun n => by
    rw [FreeAlgebra.toCompletion_ι, PowerSeries.coeff_monomial]
    split_ifs
    exacts [⟨FreeLieAlgebra.of R x, by simp only [LieHom.coe_toLinearMap, lift_of_apply]⟩,
      zero_mem _]⟩

/-- `tder_n`, the tangential derivations of the completed free Lie algebra `L^_X :=
FreeLieAlgebra.completion R X`: the Lie derivations `D` of `L^_X` such that (filtration) for every
`k`, `D` maps `F^k`, the series with no coefficient below degree `k`, into `F^k`; and (tangency)
for every generator `x` there is an `a ∈ L^_X` with `D (gen x) = ⁅gen x, a⁆`. A Lie subalgebra of
Mathlib's `LieDerivation R L^_X L^_X`: `⁅D, E⁆ (gen x) = ⁅gen x, D b - E a + ⁅a, b⁆⁆`.

Definition 3.17 (pp. 21 to 22) prints `lie_n` uncompleted, and completing it is a reading of the
print, forced by the use of `exp` on p. 25. The print's field hypothesis (a
vector space, its scalars) is dropped: `R` is any commutative ring, and characteristic 0 enters
only with the exponential. The ambient is the filtration-preserving
derivations, which stand for the completed form of the printed (graded) `der_n`, and not all Lie
derivations of `L^_X`. `X` is any type, and `X := Fin n` gives the completed form of
the printed `tder_n`, not `tder_n` itself.
The `a_i` are existential only, and no normalisation of them is fixed: the
print notes they are determined up to `a_i ↦ a_i + α_i x_i`. Not claimed here: the identification
`a_n ⊕ tder_n ≅ ⊕ lie_n` (p. 22), that `exp (tder_n)` is a group (p. 25), nor that for finite `X`
every derivation of `L^_X` preserves the filtration.
See more: Bar-Natan–Dancso, Finite type invariants of w-knotted objects II, §3, Definition 3.17,
pdf pp. 21–22 (printed pp. 19–20).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def tangentialDerivations :
    LieSubalgebra R (LieDerivation R (FreeLieAlgebra.completion R X)
      (FreeLieAlgebra.completion R X)) where
  carrier := {D | (∀ (k : ℕ) (f : FreeLieAlgebra.completion R X),
      (∀ m < k, PowerSeries.coeff m
        ((f : FreeAlgebra.powerSeriesCompletion R X) : PowerSeries (FreeAlgebra R X)) = 0) →
      ∀ m < k, PowerSeries.coeff m
        ((D f : FreeAlgebra.powerSeriesCompletion R X) : PowerSeries (FreeAlgebra R X)) = 0) ∧
    ∀ x, ∃ a, D (gen R X x) = ⁅gen R X x, a⁆}
  zero_mem' := ⟨fun k f _ m _ => by
      simp only [LieDerivation.coe_zero, Pi.zero_apply, ZeroMemClass.coe_zero, map_zero],
    fun x => ⟨0, by simp only [LieDerivation.coe_zero, Pi.zero_apply, lie_zero]⟩⟩
  add_mem' := by
    rintro D E ⟨hD, tD⟩ ⟨hE, tE⟩
    refine ⟨fun k f hf m hm => ?_, fun x => ?_⟩
    · simp only [LieDerivation.coe_add, Pi.add_apply, AddMemClass.coe_add, map_add,
        hD k f hf m hm, hE k f hf m hm, add_zero]
    · obtain ⟨a, ha⟩ := tD x
      obtain ⟨b, hb⟩ := tE x
      exact ⟨a + b, by rw [LieDerivation.add_apply, ha, hb, lie_add]⟩
  smul_mem' := by
    rintro t D ⟨hD, tD⟩
    refine ⟨fun k f hf m hm => ?_, fun x => ?_⟩
    · show PowerSeries.coeff m (t • ((D f : FreeAlgebra.powerSeriesCompletion R X) :
        PowerSeries (FreeAlgebra R X))) = 0
      rw [← algebraMap_smul (FreeAlgebra R X) t, map_smul, hD k f hf m hm, smul_zero]
    · obtain ⟨a, ha⟩ := tD x
      exact ⟨t • a, by rw [LieDerivation.smul_apply, ha, lie_smul]⟩
  lie_mem' := by
    rintro D E ⟨hD, tD⟩ ⟨hE, tE⟩
    refine ⟨fun k f hf m hm => ?_, fun x => ?_⟩
    · show PowerSeries.coeff m (((D (E f) : FreeAlgebra.powerSeriesCompletion R X) :
        PowerSeries (FreeAlgebra R X)) - ((E (D f) : FreeAlgebra.powerSeriesCompletion R X) :
        PowerSeries (FreeAlgebra R X))) = 0
      rw [map_sub, hD k _ (hE k f hf) m hm, hE k _ (hD k f hf) m hm, sub_zero]
    · obtain ⟨a, ha⟩ := tD x
      obtain ⟨b, hb⟩ := tE x
      refine ⟨D b - E a + ⁅a, b⁆, ?_⟩
      rw [LieDerivation.commutator_apply, hb, ha, LieDerivation.apply_lie_eq_add D _ b,
        LieDerivation.apply_lie_eq_add E _ a, ha, hb, lie_add, lie_sub,
        leibniz_lie (gen R X x) a b, ← lie_skew a ⁅gen R X x, b⁆]
      abel

end FreeLieAlgebra.completion
