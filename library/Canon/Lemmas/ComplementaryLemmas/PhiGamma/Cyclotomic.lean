import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The cyclotomic action on `ℤ_p⟦X⟧`

The group `Γ = ℤ_p^×` acts on `ℤ_p⟦X⟧` by `γ(X) = (1 + X)^γ - 1`, continuously for the topology of
coefficientwise convergence, and it commutes with the Frobenius `X ↦ (1 + X)^p - 1`.
-/

noncomputable section

namespace ComplementaryLemmas.PhiGamma

open PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology

section General

variable {R : Type*} [CommRing R]

/-- The coefficients of `f(g)`, `g(0) = 0`, are finite sums:
`[X^n] f(g) = ∑_{d ≤ n} f_d [X^n] g^d`. -/
theorem coeff_subst_eq_sum {g : R⟦X⟧} (hg : constantCoeff g = 0) (f : R⟦X⟧) (n : ℕ) :
    coeff n (f.subst g) = ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (g ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · rfl
  intro d hd
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
  by_contra h
  apply hd
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr hg
  rw [hq, mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

variable [TopologicalSpace R]

/-- A map into `R⟦X⟧` (product topology) is continuous if every coefficient is. -/
theorem continuous_of_coeff {Y : Type*} [TopologicalSpace Y] {F : Y → R⟦X⟧}
    (h : ∀ n, Continuous fun y => coeff n (F y)) : Continuous F :=
  continuous_iff_continuousAt.2 fun y =>
    (WithPiTopology.tendsto_iff_coeff_tendsto (f := F) (u := 𝓝 y) (g := F y)).2 fun n =>
      (h n).continuousAt

/-- Substitution `(f, g) ↦ f(g)` is jointly continuous on `g(0) = 0`. -/
theorem continuous_subst [IsTopologicalRing R] {Y : Type*} [TopologicalSpace Y]
    {f g : Y → R⟦X⟧} (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ y, constantCoeff (g y) = 0) : Continuous fun y => (f y).subst (g y) := by
  refine continuous_of_coeff fun n => ?_
  simp_rw [coeff_subst_eq_sum (h0 _)]
  exact continuous_finsetSum _ fun d _ =>
    ((WithPiTopology.continuous_coeff R d).comp hf).mul
      ((WithPiTopology.continuous_coeff R n).comp (hg.pow d))

end General

variable (p : ℕ) [Fact p.Prime]

/-- `(1 + X)^a - 1 ∈ ℤ_p⟦X⟧` for `a ∈ ℤ_p`. -/
def cycSeries (a : ℤ_[p]) : ℤ_[p]⟦X⟧ :=
  binomialSeries ℤ_[p] a - 1

theorem constantCoeff_cycSeries (a : ℤ_[p]) : constantCoeff (cycSeries p a) = 0 := by
  simp [cycSeries]

theorem hasSubst_cycSeries (a : ℤ_[p]) : HasSubst (cycSeries p a) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_cycSeries p a)

theorem cycSeries_natCast (m : ℕ) : cycSeries p (m : ℤ_[p]) = (1 + X) ^ m - 1 := by
  rw [cycSeries, binomialSeries_nat]

theorem cycSeries_one : cycSeries p 1 = X := by
  rw [← Nat.cast_one, cycSeries_natCast, pow_one, add_sub_cancel_left]

theorem continuous_cycSeries : Continuous (cycSeries p) := by
  have h : Continuous fun a : ℤ_[p] => binomialSeries ℤ_[p] a := by
    refine continuous_of_coeff fun n => ?_
    simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
    exact PadicInt.continuous_choose n
  exact h.sub continuous_const

/-- `((1 + X)^b - 1) ∘ ((1 + X)^a - 1) = (1 + X)^{ab} - 1`, by continuity from `a b : ℕ`. -/
theorem cycSeries_subst (a b : ℤ_[p]) :
    (cycSeries p b).subst (cycSeries p a) = cycSeries p (a * b) := by
  ext n
  have hF : Continuous fun q : ℤ_[p] × ℤ_[p] =>
      coeff n ((cycSeries p q.2).subst (cycSeries p q.1)) :=
    (WithPiTopology.continuous_coeff _ n).comp <|
      continuous_subst ((continuous_cycSeries p).comp continuous_snd)
        ((continuous_cycSeries p).comp continuous_fst) fun _ => constantCoeff_cycSeries p _
  have hG : Continuous fun q : ℤ_[p] × ℤ_[p] => coeff n (cycSeries p (q.1 * q.2)) :=
    (WithPiTopology.continuous_coeff _ n).comp <|
      (continuous_cycSeries p).comp (continuous_fst.mul continuous_snd)
  have hd : DenseRange (Prod.map (Nat.cast : ℕ → ℤ_[p]) (Nat.cast : ℕ → ℤ_[p])) :=
    PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast
  have key := hd.equalizer hF hG <| funext fun q => by
    obtain ⟨m, k⟩ := q
    simp only [Function.comp_apply, Prod.map_apply]
    rw [← Nat.cast_mul, cycSeries_natCast p (m * k), cycSeries_natCast p k,
      ← coe_substAlgHom (hasSubst_cycSeries p m), map_sub, map_pow, map_add, map_one,
      substAlgHom_X, cycSeries_natCast, add_sub_cancel, pow_mul]
  exact congrFun key (a, b)

/-- The substitution endomorphism `f ↦ f((1 + X)^a - 1)` of `ℤ_p⟦X⟧`, `a ∈ ℤ_p`. -/
def cycEnd (a : ℤ_[p]) : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  substAlgHom (hasSubst_cycSeries p a)

theorem cycEnd_apply (a : ℤ_[p]) (f : ℤ_[p]⟦X⟧) : cycEnd p a f = f.subst (cycSeries p a) := by
  rw [cycEnd, coe_substAlgHom]

theorem cycEnd_one (f : ℤ_[p]⟦X⟧) : cycEnd p 1 f = f := by
  rw [cycEnd_apply, cycSeries_one, X_subst]

theorem cycEnd_cycEnd (a b : ℤ_[p]) (f : ℤ_[p]⟦X⟧) :
    cycEnd p a (cycEnd p b f) = cycEnd p (a * b) f := by
  rw [cycEnd_apply, cycEnd_apply, cycEnd_apply,
    subst_comp_subst_apply (hasSubst_cycSeries p b) (hasSubst_cycSeries p a), cycSeries_subst]

/-- `Γ = Gal(ℚ_p(μ_{p^∞})/ℚ_p)`, identified with `ℤ_p^×` by the cyclotomic character (a type
synonym, so that `Γ` acts on `ℤ_p⟦X⟧` by the cyclotomic action, not by scalars). -/
def CycGamma : Type := ℤ_[p]ˣ

instance : Group (CycGamma p) := inferInstanceAs (Group ℤ_[p]ˣ)

instance : TopologicalSpace (CycGamma p) := inferInstanceAs (TopologicalSpace ℤ_[p]ˣ)

instance : IsTopologicalGroup (CycGamma p) := inferInstanceAs (IsTopologicalGroup ℤ_[p]ˣ)

instance : LocallyCompactSpace (CycGamma p) := inferInstanceAs (LocallyCompactSpace ℤ_[p]ˣ)

/-- The cyclotomic character `χ : Γ → ℤ_p^× ⊆ ℤ_p`. -/
def cycChar : CycGamma p →* ℤ_[p] :=
  Units.coeHom ℤ_[p]

theorem continuous_cycChar : Continuous (cycChar p) :=
  Units.continuous_val

/-- The cyclotomic action `γ(f)(X) = f((1 + X)^{χ(γ)} - 1)` of `Γ` on `ℤ_p⟦X⟧`. -/
instance : MulSemiringAction (CycGamma p) ℤ_[p]⟦X⟧ where
  smul γ f := cycEnd p (cycChar p γ) f
  one_smul f := by
    change cycEnd p (cycChar p 1) f = f
    rw [map_one, cycEnd_one]
  mul_smul γ δ f := by
    change cycEnd p (cycChar p (γ * δ)) f = cycEnd p (cycChar p γ) (cycEnd p (cycChar p δ) f)
    rw [cycEnd_cycEnd, map_mul]
  smul_zero γ := map_zero (cycEnd p (cycChar p γ))
  smul_add γ := map_add (cycEnd p (cycChar p γ))
  smul_one γ := map_one (cycEnd p (cycChar p γ))
  smul_mul γ := map_mul (cycEnd p (cycChar p γ))

theorem smul_def (γ : CycGamma p) (f : ℤ_[p]⟦X⟧) : γ • f = cycEnd p (cycChar p γ) f :=
  rfl

instance : ContinuousSMul (CycGamma p) ℤ_[p]⟦X⟧ where
  continuous_smul := by
    simp_rw [smul_def, cycEnd_apply]
    exact continuous_subst continuous_snd
      ((continuous_cycSeries p).comp ((continuous_cycChar p).comp continuous_fst))
      fun _ => constantCoeff_cycSeries p _

/-- The cyclotomic Frobenius lift `φ(f)(X) = f((1 + X)^p - 1)` on `ℤ_p⟦X⟧`. -/
def cycFrob : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧ :=
  (cycEnd p p).toRingHom

theorem cycFrob_apply (f : ℤ_[p]⟦X⟧) : cycFrob p f = cycEnd p p f :=
  rfl

/-- `φ` commutes with `Γ`. -/
theorem cycFrob_smul (γ : CycGamma p) (f : ℤ_[p]⟦X⟧) : cycFrob p (γ • f) = γ • cycFrob p f := by
  rw [cycFrob_apply, smul_def, smul_def, cycFrob_apply, cycEnd_cycEnd, cycEnd_cycEnd, mul_comm]

end ComplementaryLemmas.PhiGamma
