import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction

/-!
# Invariant forms on Serre's Lie algebra are determined on the generators

In finite type two invariant symmetric forms on Serre's Lie algebra with the same values on the
pairs `(e i, f i)` are equal: the kernel of their difference is an ideal with every `f i` in it.

## Main results

* `Bridge.FormalRep.form_ext_gen`
-/

noncomputable section

namespace Bridge.FormalRep

open Canon.SerreAlgebra Finsupp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] {D : Canon.CartanDatum I} {k : Type*} [Field k] [CharZero k]

/-- An invariant symmetric form that vanishes on the pairs `(e i, f i)` is zero. -/
theorem form_eq_zero_of_gen (hD : D.IsFiniteType)
    {F : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k} (hsymm : ∀ x y, F x y = F y x)
    (hinv : ∀ x y z, F ⁅x, y⁆ z = F x ⁅y, z⁆)
    (hgen : ∀ i, F (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = 0) : F = 0 := by
  classical
  have hlie : ∀ a x, F x = 0 → F ⁅a, x⁆ = 0 := fun a x hx => LinearMap.ext fun y => by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv, hx]
    simp
  let K : LieSubalgebra k (D.lieAlgebra k) :=
    { LinearMap.ker F with lie_mem' := fun {a b} _ hb => hlie a b hb }
  have hf : ∀ i, F (genF k (Matrix.of D.a) i) = 0 := fun i => by
    refine LinearMap.ext fun y => ?_
    have hy : y ∈ ⨆ γ, piece D k γ := (iSup_piece (D := D) (k := k)).symm ▸ Submodule.mem_top
    refine (iSup_le fun δ z hz => ?_ :
      (⨆ γ, piece D k γ) ≤ LinearMap.ker (F (genF k (Matrix.of D.a) i))) hy
    rw [LinearMap.mem_ker]
    by_cases hδ : δ = single i 1
    · subst hδ
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ((piece_single_le i one_pos).1 hz)
      rw [map_smul, hsymm, hgen, smul_zero]
    · refine form_eq_zero_of_add_ne_zero hD hinv (genF_mem i) hz fun e => hδ ?_
      exact neg_add_eq_zero.1 e |>.symm
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  have hh : ∀ i, F (genH k (Matrix.of D.a) i) = 0 := fun i => by
    rw [← hs.lie_E_F_self i]
    exact hlie _ _ (hf i)
  have he : ∀ i, F (genE k (Matrix.of D.a) i) = 0 := fun i => by
    have e := hlie (genE k (Matrix.of D.a) i) _ (hh i)
    rw [← lie_skew, hs.lie_H_E, Matrix.of_apply, D.a_self, ← Int.cast_smul_eq_zsmul k, map_neg,
      map_smul, neg_eq_zero, smul_eq_zero] at e
    exact e.resolve_left (by norm_num)
  exact LinearMap.ext fun x => eq_top_of_genE_genF_mem (Matrix.of D.a) K he hf x

/-- Invariant symmetric forms that agree on the pairs `(e i, f i)` are equal. -/
theorem form_ext_gen (hD : D.IsFiniteType)
    {F F' : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k} (hsymm : ∀ x y, F x y = F y x)
    (hinv : ∀ x y z, F ⁅x, y⁆ z = F x ⁅y, z⁆) (hsymm' : ∀ x y, F' x y = F' y x)
    (hinv' : ∀ x y z, F' ⁅x, y⁆ z = F' x ⁅y, z⁆)
    (hgen : ∀ i, F (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) =
      F' (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i)) : F = F' :=
  sub_eq_zero.1 <| form_eq_zero_of_gen hD (fun x y => by simp [hsymm x y, hsymm' x y])
    (fun x y z => by simp [hinv, hinv']) fun i => by simp [hgen i]

end Bridge.FormalRep

end
