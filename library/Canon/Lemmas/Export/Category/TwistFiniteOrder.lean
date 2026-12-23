import Canon.Lemmas.ModularData.Vafa
import Canon.Lemmas.TensorCat.AndersonMooreVafa
import Canon.Lemmas.TensorCat.FPdimCatIntegral
import Canon.Lemmas.TensorCat.FPdimNat
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.Modular
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Twists are roots of unity in every characteristic

Vafa's theorem for a pre-modular category over an algebraically closed field of any
characteristic.  The Anderson–Moore–Vafa equations are summed with the Frobenius–Perron
dimensions as weights: these are positive real algebraic integers, so the multiplier of a twist
obtained in this way is not zero whatever the ground field is, and a twist killed by a non-zero
element of the free abelian group they generate has finite order.

## Main results

* `Export.isOfFinOrder_of_amv_real`: units satisfying the equations, with positive real weights.
* `Export.isOfFinOrder_twistScalar_out`: the twist of every class of simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat TensorProduct

universe w v u

namespace Export

/-- Units of a commutative monoid that satisfy the Anderson–Moore–Vafa equations have finite
order as soon as the fusion rules admit positive real algebraic integer weights that are
multiplicative and invariant under the duality. -/
theorem isOfFinOrder_of_amv_real {I G : Type*} [Fintype I] [CommGroup G]
    {N : I → I → I → ℕ} {dual : I → I} {d : I → ℝ} {T : I → G}
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hd : ∀ x y, d x * d y = ∑ z, (N x y z : ℝ) * d z)
    (hddual : ∀ x, d (dual x) = d x)
    (hint : ∀ x, IsIntegral ℤ (d x))
    (hpos : ∀ x, 0 < d x)
    (hamv : ∀ i j m r, (T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
      = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r))
    (m : I) : IsOfFinOrder (T m) := by
  classical
  let R : Subalgebra ℤ ℝ := Algebra.adjoin ℤ (Set.range d)
  have hfg : (Subalgebra.toSubmodule R).FG :=
    fg_adjoin_of_finite (Set.finite_range d) (by rintro _ ⟨x, rfl⟩; exact hint x)
  have : Module.Finite ℤ R := .of_fg hfg
  have : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  let dR : I → R := fun x => ⟨d x, Algebra.subset_adjoin (Set.mem_range_self x)⟩
  let τ : I → R ⊗[ℤ] Additive G := fun x => (1 : R) ⊗ₜ[ℤ] Additive.ofMul (T x)
  have hdR : ∀ x y, dR x * dR y = ∑ z, (N x y z : R) * dR z := fun x y =>
    Subtype.ext (by simpa [dR] using hd x y)
  have hdRdual : ∀ x, dR (dual x) = dR x := fun x => Subtype.ext (hddual x)
  have hamv' : ∀ i j m r, (∑ p, N i j p * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r) • τ p := by
    intro i j m r
    have h := congrArg (fun u => (1 : R) ⊗ₜ[ℤ] Additive.ofMul u) (hamv i j m r)
    simp only [ofMul_pow, ofMul_mul, ofMul_prod, tmul_add, tmul_sum, tmul_smul] at h
    simpa [τ] using h
  set a : R := (∑ x, dR x ^ 2) ^ 2 * dR m with ha
  have hat : a ⊗ₜ[ℤ] Additive.ofMul (T m) = 0 := by
    rw [← ModularData.sq_dim_mul_smul_eq_zero_of_amv hfrob hdR hdRdual hamv' m, smul_tmul',
      smul_eq_mul, mul_one]
  have ha0 : a ≠ 0 := by
    intro h
    have h' : (a : ℝ) = 0 := by rw [h]; rfl
    have hval : (a : ℝ) = (∑ x, d x ^ 2) ^ 2 * d m := by simp [a, dR]
    rw [hval] at h'
    exact (mul_pos (pow_pos (Finset.sum_pos (fun x _ => pow_pos (hpos x) 2)
      ⟨m, Finset.mem_univ m⟩) 2) (hpos m)).ne' h'
  let b := Module.Free.chooseBasis ℤ R
  obtain ⟨i, hi⟩ : ∃ i, b.repr a i ≠ 0 := by
    by_contra! hall
    exact ha0 (b.repr.injective (Finsupp.ext fun i => by simpa using hall i))
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨_, hi, ?_⟩
  have h := congrArg (TensorProduct.lift ((LinearMap.lsmul ℤ (Additive G)).comp (b.coord i))) hat
  rw [TensorProduct.lift.tmul, map_zero] at h
  simpa [← ofMul_zpow] using h

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- In a braided fusion category with a twist over an algebraically closed field of any
characteristic the twist of every class of simple objects is a root of unity. -/
theorem isOfFinOrder_twistScalar_out [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (a : SimpleClass C) : IsOfFinOrder (twistScalar k θ a.out) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  let T : SimpleClass C → kˣ := fun x => Units.mk0 _ (twistScalar_out_ne_zero k θ x)
  have hamv : ∀ i j m r : SimpleClass C,
      (T i * T j * T m * T r) ^ (∑ p : SimpleClass C,
          fusionCoeff k i.out j.out p.out * fusionCoeff k p.out m.out r.out)
        = ∏ p : SimpleClass C, T p ^ (fusionCoeff k i.out j.out p.out
              * fusionCoeff k p.out m.out r.out
            + fusionCoeff k i.out m.out p.out * fusionCoeff k j.out p.out r.out
            + fusionCoeff k j.out m.out p.out * fusionCoeff k i.out p.out r.out) := by
    intro i j m r
    apply Units.ext
    have := amv_equation k θ hθ (fun x => twistScalar k θ x.out)
      (fun x => (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k x.out)).symm)
      i j m r
    simpa [T, Units.coe_prod] using this
  have h : IsOfFinOrder (T a) := isOfFinOrder_of_amv_real
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (d := fun x => FPdim x.out)
    (SimpleClass.fusionCoeff_dual_frobenius k) (FrobeniusPerron.FPdim_out_mul_out k)
    (FrobeniusPerron.FPdim_dual_out k) (fun x => isIntegral_FPdim k x.out)
    (fun x => zero_lt_one.trans_le (FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _)))
    hamv a
  exact (Units.isOfFinOrder_val (u := T a)).mpr h

/-- In a braided fusion category with a twist over an algebraically closed field of any
characteristic the twist acts on a simple object by a non-zero scalar, a root of unity. -/
theorem twistScalar_spec_of_simple [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X : C)
    [Simple X] :
    θ.hom.app X = twistScalar k θ X • 𝟙 X ∧ twistScalar k θ X ≠ 0 ∧
      IsOfFinOrder (twistScalar k θ X) := by
  have hb := IsLocallyFinite.bijective_algebraMap_end k X
  refine ⟨(twistScalar_smul_id k θ hb).symm, twistScalar_ne_zero k θ hb, ?_⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [← twistScalar_eq_of_iso k θ e]
  exact isOfFinOrder_twistScalar_out k hθ _

end Export
