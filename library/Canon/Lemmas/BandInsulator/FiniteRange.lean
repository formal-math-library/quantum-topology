import Canon.Lemmas.BandInsulator.LatticeTorus

/-!
# Hoppings of finite range have Bloch symbols

A translation-invariant operator that couples each site only to the finitely many sites at
differences in `F` has as Bloch symbol the trigonometric polynomial of its hoppings, so that the
local translation-invariant Hamiltonians are among those with continuous symbols.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.hasBlochSymbol_of_finiteRange`: the symbol.
-/

noncomputable section

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} {σ : LatticeSymmetry d} {m m' : ℕ}

open Classical in
/-- The symbol of hoppings `L a` over the differences `a ∈ F` is `χ ↦ ∑ a, χ(a) L a`. -/
theorem hasBlochSymbol_of_finiteRange (F : Finset σ.translations)
    (L : σ.translations → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m')))
    (A : σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m')
    (hA : ∀ n v l, (A (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin m')) l =
      if l * n⁻¹ ∈ F then L (l * n⁻¹) v else 0) :
    σ.HasBlochSymbol 1 A fun χ v => ∑ a ∈ F, ((χ a : Circle) : ℂ) • L a v := by
  have hc : ∀ a : σ.translations, Continuous fun χ : σ.Torus => ((χ a : Circle) : ℂ) :=
    fun a => (σ.charFun a).continuous
  refine ⟨continuous_finsetSum _ fun a _ =>
    ((hc a).comp continuous_fst).smul ((L a).continuous.comp continuous_snd), fun n v l => ?_,
    A.continuous, map_add A, fun z f => by simp [KTheory.signConj],
    fun χ v w => by simp [Finset.sum_add_distrib],
    fun χ z v => by simp [KTheory.signConj, Finset.smul_sum, smul_comm z]⟩
  simp only [inv_one, σ.momentumAct_one]
  ext i
  let G : C(σ.Torus, EuclideanSpace ℂ (Fin m')) :=
    ⟨fun χ => ∑ a ∈ F, ((χ a : Circle) : ℂ) • L a (((χ n : Circle) : ℂ) • v),
      continuous_finsetSum _ fun a _ =>
        (hc a).smul ((L a).continuous.comp ((hc n).smul continuous_const))⟩
  have hw : ∀ χ, (∑ a ∈ F, (L a v i) • σ.charFun (a * n)) χ = G χ i := fun χ => by
    simp only [G, ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, map_smul, charFun_mul,
      ContinuousMap.mul_apply, charFun_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine Eq.trans ?_ (σ.fourierCoefficient_apply G _ i hw l).symm
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply, hA]
  simp only [map_smul, coefficients_charFun, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [eq_comm (a := l), show ∀ x, (x * n = l) ↔ (l * n⁻¹ = x) from fun x =>
    (eq_mul_inv_iff_mul_eq.symm).trans eq_comm]
  rw [Finset.sum_ite_eq]
  split_ifs <;> rfl

end AltlandZirnbauer.LatticeSymmetry
