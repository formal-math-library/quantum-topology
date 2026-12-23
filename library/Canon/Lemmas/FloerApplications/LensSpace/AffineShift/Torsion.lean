/-
The second difference of the folded torsion coefficients.
-/
import Canon.Casson.Walker
import Canon.Lemmas.FloerApplications.LensSpace.Torsion.Coefficients
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The second difference of the folded torsion

For a symmetric Laurent polynomial with value one at one the second difference of the torsion
coefficients is the polynomial less one at `0`.  So the second difference of the folded torsion is
the polynomial modulo `t^p - 1` less one, and twice the sum of the torsion coefficients is `Γ`.

## Main definitions

* `FarFloer.LensSpace.foldedTorsionClass Δ p`: the folded torsion as a function of the class.

## Main results

* `FarFloer.LensSpace.foldedTorsionClass_intCast`: its values.
* `FarFloer.LensSpace.secondDifference_foldedTorsionClass`: the second difference.
* `FarFloer.LensSpace.two_mul_sum_foldedTorsionClass`: the sum is half of `Γ`.
-/

open Finset

open scoped LaurentPolynomial

noncomputable section

namespace FarFloer.LensSpace

/-- The second difference of a finitely supported function of the integers. -/
def secondDifference : (ℤ →₀ ℤ) →+ (ℤ →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (· + 1) + Finsupp.mapDomain.addMonoidHom (· - 1) -
    2 • AddMonoidHom.id _

/-- The second difference at a point. -/
theorem secondDifference_apply (g : ℤ →₀ ℤ) (s : ℤ) :
    secondDifference g s = g (s - 1) + g (s + 1) - 2 * g s := by
  simp only [secondDifference, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
    AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2
  · have h := Finsupp.mapDomain_apply (add_left_injective (1 : ℤ)) g (s - 1)
    rwa [sub_add_cancel] at h
  · have h := Finsupp.mapDomain_apply (sub_left_injective (b := (1 : ℤ))) g (s + 1)
    rwa [add_sub_cancel_right] at h

/-- Summation by parts against the squares. -/
theorem secondDifference_sum_sq (g : ℤ →₀ ℤ) :
    (secondDifference g).sum (fun s a => a * s ^ 2) = 2 * g.sum fun _ a => a := by
  let φ : (ℤ →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun s => AddMonoidHom.mulRight (s ^ 2)
  have e : φ.comp secondDifference =
      (AddMonoidHom.mulLeft 2).comp (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ) := by
    refine Finsupp.addHom_ext fun s a => ?_
    simp [φ, secondDifference, Finsupp.sum_add_index, add_mul]
    ring
  exact congrArg (fun f : (ℤ →₀ ℤ) →+ ℤ => f g) e

/-- Summing a finitely supported function along a residue class. -/
theorem finsum_add_mul_eq_mapDomain (p : ℕ) [NeZero p] (g : ℤ →₀ ℤ) (i : ℤ) :
    (∑ᶠ m : ℤ, g (i + p * m)) = Finsupp.mapDomain (Int.cast : ℤ → ZMod p) g i := by
  have hinj : Function.Injective fun m : ℤ => i + (p : ℤ) * m := fun a b h => by
    simpa [NeZero.ne p] using h
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [Finsupp.add_apply, Finsupp.mapDomain_add, ← hf, ← hg]
    exact finsum_add_distrib (f.hasFiniteSupport.preimage hinj.injOn)
      (g.hasFiniteSupport.preimage hinj.injOn)
  | single j a =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply]
    split_ifs with h
    · obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i j p).1 h.symm
      rw [finsum_eq_single _ m fun b hb => Finsupp.single_eq_of_ne fun e => hb (hinj ?_)]
      · rw [show i + (p : ℤ) * m = j by omega, Finsupp.single_eq_same]
      · change i + (p : ℤ) * b = i + p * m
        omega
    · refine finsum_eq_zero_of_forall_eq_zero fun m => Finsupp.single_eq_of_ne fun e => h ?_
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub j i p).2 ⟨-m, by rw [← e]; ring⟩

/-- The torsion coefficients as a finitely supported function. -/
def torsionFun (Δ : ℤ[T;T⁻¹]) : ℤ →₀ ℤ :=
  Finsupp.onFinset (Finset.Icc (-((Δ.coeff.support.sup Int.natAbs : ℕ) : ℤ))
      ((Δ.coeff.support.sup Int.natAbs : ℕ) : ℤ))
    (torsionCoeff Δ) fun s hs => by
      by_contra h
      refine hs (torsionCoeff_eq_zero fun j hj => Finsupp.notMem_support_iff.1 fun hj' => ?_)
      have := Finset.le_sup (f := Int.natAbs) hj'
      have hlt : j.natAbs ≤ Δ.coeff.support.sup Int.natAbs := this
      simp only [Finset.mem_Icc] at h
      rcases abs_cases s with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega

/-- The values of the finitely supported function. -/
@[simp] theorem torsionFun_apply (Δ : ℤ[T;T⁻¹]) (s : ℤ) : torsionFun Δ s = torsionCoeff Δ s :=
  rfl

variable {Δ : ℤ[T;T⁻¹]}

/-- The second difference of the torsion coefficients of a symmetric polynomial with value one
at one. -/
theorem secondDifference_torsionFun (hsymm : ∀ j, Δ.coeff (-j) = Δ.coeff j)
    (hone : Δ.coeff.sum (fun _ a => a) = 1) :
    secondDifference (torsionFun Δ) = Δ.coeff - Finsupp.single 0 1 := by
  ext s
  let u : ℤ → ℤ := fun j =>
    max (j - |s - 1|) 0 + max (j - |s + 1|) 0 - 2 * max (j - |s|) 0
  have hu : ∀ j, u j + u (-j) =
      (if j = s then 1 else 0) + (if j = -s then 1 else 0) - 2 * (if s = 0 then 1 else 0) := by
    intro j
    simp only [u, abs_eq_max_neg]
    split_ifs <;> omega
  have h1 : secondDifference (torsionFun Δ) s = Δ.coeff.sum fun j a => u j * a := by
    rw [secondDifference_apply]
    simp only [torsionFun_apply, torsionCoeff, Finsupp.sum, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib, u]
    exact sum_congr rfl fun j _ => by ring
  have hrefl : Δ.coeff.sum (fun j a => u (-j) * a) = Δ.coeff.sum fun j a => u j * a := by
    have e : Δ.coeff.mapDomain (fun j => -j) = Δ.coeff := by
      ext j
      have := Finsupp.mapDomain_apply neg_injective Δ.coeff (-j)
      rw [neg_neg] at this
      rw [this, hsymm]
    conv_rhs => rw [← e]
    rw [Finsupp.sum_mapDomain_index (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)]
  have h2 : (Δ.coeff.sum fun j a => u j * a) + Δ.coeff.sum (fun j a => u (-j) * a) =
      2 * (Δ.coeff - Finsupp.single 0 1 : ℤ →₀ ℤ) s := by
    rw [← Finsupp.sum_add]
    simp only [← add_mul, hu]
    simp only [sub_mul, add_mul]
    rw [Finsupp.sum_sub, Finsupp.sum_add]
    simp only [ite_mul, one_mul, zero_mul, mul_assoc, Finsupp.sum, sum_ite_eq',
      Finsupp.mem_support_iff, ← mul_sum]
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    have hs := hsymm s
    have hone' : ∑ j ∈ Δ.coeff.support, Δ.coeff j = 1 := hone
    by_cases h0 : s = 0
    · subst h0
      simp only [if_true, hone', neg_zero]
      split_ifs <;> omega
    · simp only [if_neg h0, if_neg (Ne.symm h0), sum_const_zero]
      split_ifs <;> omega
  rw [hrefl] at h2
  rw [h1]
  omega

/-- The folded torsion as a function of the class modulo `p`. -/
def foldedTorsionClass (Δ : ℤ[T;T⁻¹]) (p : ℕ) : ZMod p →₀ ℤ :=
  Finsupp.mapDomain Int.cast (torsionFun Δ)

/-- The function of the class gives the folded torsion. -/
theorem foldedTorsionClass_intCast (Δ : ℤ[T;T⁻¹]) (p : ℕ) [NeZero p] (i : ℤ) :
    foldedTorsionClass Δ p i = foldedTorsion Δ p i :=
  (finsum_add_mul_eq_mapDomain p (torsionFun Δ) i).symm

/-- **The second difference of the folded torsion.** -/
theorem secondDifference_foldedTorsionClass (p : ℕ) (hsymm : ∀ j, Δ.coeff (-j) = Δ.coeff j)
    (hone : Δ.coeff.sum (fun _ a => a) = 1) (x : ZMod p) :
    foldedTorsionClass Δ p (x - 1) + foldedTorsionClass Δ p (x + 1) -
        2 * foldedTorsionClass Δ p x =
      (AddMonoidAlgebra.mapDomain (Int.cast : ℤ → ZMod p) Δ).coeff x -
        if x = 0 then 1 else 0 := by
  have h := congrArg (fun g => Finsupp.mapDomain (Int.cast : ℤ → ZMod p) g x)
    (secondDifference_torsionFun hsymm hone)
  simp only [secondDifference, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
    AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, Finsupp.mapDomain.addMonoidHom_apply] at h
  have hm : ∀ (c : ℤ) (y : ZMod p), (Finsupp.mapDomain (Int.cast : ℤ → ZMod p)
      (Finsupp.mapDomain (· + c) (torsionFun Δ))) y = foldedTorsionClass Δ p (y - c) := by
    intro c y
    rw [← Finsupp.mapDomain_comp, show (Int.cast : ℤ → ZMod p) ∘ (· + c) =
      (· + (c : ZMod p)) ∘ Int.cast from funext fun n => Int.cast_add n c, Finsupp.mapDomain_comp]
    have h := Finsupp.mapDomain_apply (add_left_injective (c : ZMod p))
      (foldedTorsionClass Δ p) (y - c)
    rwa [sub_add_cancel] at h
  simp only [sub_eq_add_neg (_ : ℤ) 1] at h
  simp only [← Finsupp.mapDomain.addMonoidHom_apply, map_sub, map_add, map_nsmul] at h
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.sub_apply, Finsupp.add_apply,
    Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, hm, Finsupp.mapDomain_single,
    Finsupp.single_apply, Int.cast_zero, Int.cast_one, Int.cast_neg, sub_neg_eq_add] at h
  rw [AddMonoidAlgebra.coeff_mapDomain]
  simp only [@eq_comm _ x 0]
  exact h

/-- **The sum of the folded torsion is half of `Γ`.** -/
theorem two_mul_sum_foldedTorsionClass (p : ℕ) [NeZero p]
    (hsymm : ∀ j, Δ.coeff (-j) = Δ.coeff j) (hone : Δ.coeff.sum (fun _ a => a) = 1) :
    2 * (∑ x : ZMod p, (foldedTorsionClass Δ p x : ℚ)) = Casson.IsWalkerInvariant.gamma Δ := by
  have hsum : ∑ x : ZMod p, foldedTorsionClass Δ p x = (torsionFun Δ).sum fun _ a => a := by
    rw [← Finsupp.sum_fintype (foldedTorsionClass Δ p) (fun _ a => a) fun _ => rfl,
      foldedTorsionClass,
      Finsupp.sum_mapDomain_index (h := fun _ a => a) (fun _ => rfl) (fun _ _ _ => rfl)]
  have h := secondDifference_sum_sq (torsionFun Δ)
  rw [secondDifference_torsionFun hsymm hone, ← hsum,
    Finsupp.sum_sub_index (fun a b c => by ring), Finsupp.sum_single_index (by simp)] at h
  have hlin : Δ.coeff.sum (fun j a => (a : ℚ) * (j : ℚ)) = 0 := by
    have e : Δ.coeff.mapDomain (fun j => -j) = Δ.coeff := by
      ext j
      have := Finsupp.mapDomain_apply neg_injective Δ.coeff (-j)
      rw [neg_neg] at this
      rw [this, hsymm]
    have h' : Δ.coeff.sum (fun j a => (a : ℚ) * (j : ℚ)) =
        Δ.coeff.sum fun j a => (a : ℚ) * ((-j : ℤ) : ℚ) := by
      conv_lhs => rw [← e]
      exact Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring
    simp only [Int.cast_neg, mul_neg, Finsupp.sum, sum_neg_distrib] at h' ⊢
    linarith
  have hone' : Δ.coeff.sum (fun _ a => (a : ℚ)) = 1 := by
    rw [Finsupp.sum, ← Int.cast_sum]
    exact_mod_cast hone
  rw [Casson.IsWalkerInvariant.gamma, hlin, hone']
  simp only [zero_pow two_ne_zero, mul_zero, sub_zero, div_one] at h ⊢
  rw [← Int.cast_sum]
  have h' := congrArg (fun t : ℤ => (t : ℚ)) h
  simp only [Finsupp.sum] at h' ⊢
  push_cast at h' ⊢
  linarith

end FarFloer.LensSpace
