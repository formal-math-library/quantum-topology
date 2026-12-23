/-
Removing a circle with framing one coloured by a Kirby colour, for weight modules of the unrolled
quantum group of `sl(2)`.
-/
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.RelativeModular.UnrolledStabilisation
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The constants `Δ₊`, `Δ₋` and the Kirby colours, from circles around a strand

A circle with framing `-1` coloured by a Kirby colour `Ω_α`, `α` not an integer, is put around a
strand coloured by a weight module `V ≠ 0` of the degree of `α`. It acts on the strand as a
multiple of the twist of `V`, and the factor is `Δ₋`, whatever `V` is. With framing `+1` it acts as
`Δ₊` times the inverse of the twist. So the two constants are the numbers read off from these
pictures, not only numbers given by closed formulas.

The operator depends on the degree of the Kirby colour alone. For odd `r` the coefficients
`d(α + k)` of the Kirby colour are the only ones for which a combination of the modules `V_(α + k)`
has this property.

## Main definitions

* `Checks.UnrolledSl2.circleMinus V U`, `Checks.UnrolledSl2.circlePlus V U`: a circle coloured `U`
  with framing `-1` or `+1` around a strand coloured `V`.

## Main results

* `Checks.UnrolledSl2.sum_circleMinus_eq_smul_iff`, `Checks.UnrolledSl2.sum_circlePlus_eq_smul_iff`:
  the factors are `Δ₋` and `Δ₊`.
* `Checks.UnrolledSl2.sum_circleMinus_congr`: Kirby colours of one degree act in the same way.
* `Checks.UnrolledSl2.eq_modifiedDim_of_sum_circleMinus`: the coefficients of the Kirby colour.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2

namespace Checks.UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- A circle coloured by `U` with framing `-1` around a strand coloured by `V`, as an endomorphism
of `V`. -/
noncomputable def circleMinus (V U : WeightModuleB r) : V ⟶ V :=
  ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) U
    ((β_ V U).hom ≫ (β_ U V).hom ≫ V ◁ (WeightModuleB.twist r).inv.app U)

/-- A circle coloured by `U` with framing `+1` around a strand coloured by `V`, the mirror image of
`circleMinus V U`, as an endomorphism of `V`. -/
noncomputable def circlePlus (V U : WeightModuleB r) : V ⟶ V :=
  ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) U
    ((β_ U V).inv ≫ (β_ V U).inv ≫ V ◁ (WeightModuleB.twist r).hom.app U)

omit [NeZero r] in
/-- A sum over the modules in a Kirby colour. -/
theorem sum_kirbyColor_smul {M : Type*} [AddCommMonoid M] [Module ℂ M] (α : ℂ)
    (f : WeightModuleB r → M) : ((CGP.kirbyColor r α).sum fun U d => d • f U) =
      ∑ k ∈ CGP.weightSet r, CGP.modifiedDim r (α + k) • f (typicalModule r (α + k)) :=
  CGP.kirbyColor_sum α (fun U d => d • f U) (fun _ => zero_smul ℂ _) fun _ _ _ => add_smul _ _ _

omit [NeZero r] in
/-- Multiples of an isomorphism between non-zero weight modules are equal only if their factors
are. -/
theorem smul_left_injective_of_isIso {V W : WeightModuleB r} [Nontrivial V.obj.V] (f : V ⟶ W)
    [IsIso f] {c c' : ℂ} (h : c • f = c' • f) : c = c' := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj.V)
  have h1 : c • 𝟙 V = c' • 𝟙 V := by
    rw [← IsIso.hom_inv_id f, ← Linear.smul_comp, ← Linear.smul_comp, h]
  exact smul_left_injective ℂ hx (congrArg (fun g : V ⟶ V => g.hom.1 x) h1)

/-- **The constant `Δ₋`.** For `α` not an integer and a weight module `V ≠ 0` of the degree of `α`,
a circle with framing `-1` coloured by `Ω_α` acts on `V` as `c` times the twist exactly for
`c = Δ₋`. -/
theorem sum_circleMinus_eq_smul_iff {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {V : WeightModuleB r}
    [Nontrivial V.obj.V] (hV : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) V) (c : ℂ) :
    ((CGP.kirbyColor r α).sum fun U d => d • circleMinus V U) =
        c • (WeightModuleB.twist r).hom.app V ↔ c = CGP.deltaMinus r := by
  rw [sum_kirbyColor_smul]
  have h := WeightModuleB.sum_weightSet_smul_rightPartialTrace_hom _ CGP.ribbonSum_twist hα hV
  refine ⟨fun h1 => ?_, fun h1 => h1 ▸ h⟩
  exact smul_left_injective_of_isIso (V := V) ((WeightModuleB.twist r).hom.app V)
    (h1.symm.trans h)

/-- **The constant `Δ₊`.** For `α` not an integer and a weight module `V ≠ 0` of the degree of `α`,
a circle with framing `+1` coloured by `Ω_α` acts on `V` as `c` times the inverse of the twist
exactly for `c = Δ₊`. -/
theorem sum_circlePlus_eq_smul_iff {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {V : WeightModuleB r}
    [Nontrivial V.obj.V] (hV : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) V) (c : ℂ) :
    ((CGP.kirbyColor r α).sum fun U d => d • circlePlus V U) =
        c • (WeightModuleB.twist r).inv.app V ↔ c = CGP.deltaPlus r := by
  rw [sum_kirbyColor_smul]
  have h := WeightModuleB.sum_weightSet_smul_rightPartialTrace_inv _ CGP.ribbonSum_twist hα hV
  refine ⟨fun h1 => ?_, fun h1 => h1 ▸ h⟩
  exact smul_left_injective_of_isIso (V := V) ((WeightModuleB.twist r).inv.app V)
    (h1.symm.trans h)

/-- Kirby colours `Ω_α` and `Ω_(α + 2 m)` of one degree give the same operator on every weight
module of that degree. -/
theorem sum_circleMinus_congr {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (m : ℤ) {V : WeightModuleB r}
    (hV : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) V) :
    ((CGP.kirbyColor r (α + 2 * m)).sum fun U d => d • circleMinus V U) =
      (CGP.kirbyColor r α).sum fun U d => d • circleMinus V U := by
  have h1 : (QuotientAddGroup.mk (α + 2 * m) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      QuotientAddGroup.mk α := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-m, by rw [zsmul_eq_mul]; push_cast; ring⟩
  have h2 : ∀ n : ℤ, α + 2 * m ≠ n := fun n hn => hα (n - 2 * m) (by
    push_cast
    linear_combination hn)
  rw [sum_kirbyColor_smul, sum_kirbyColor_smul]
  exact (WeightModuleB.sum_weightSet_smul_rightPartialTrace_hom _ CGP.ribbonSum_twist h2
    (h1 ▸ hV)).trans
      (WeightModuleB.sum_weightSet_smul_rightPartialTrace_hom _ CGP.ribbonSum_twist hα hV).symm

/-- **The coefficients of the Kirby colour.** For odd `r` and `α` not an integer let a combination
`∑ c_k V_(α + k)` over `k` in `H_r` have the property of the Kirby colour: as the colour of a circle
with framing `-1` around a strand `V_β` of the degree of `α` it acts as `Δ₋` times the twist. Then
`c_k = d(α + k)` for all `k`. -/
theorem eq_modifiedDim_of_sum_circleMinus (hr : Odd r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {c : ℤ → ℂ}
    (hc : ∀ β : ℂ, WeightModuleB.hasDegree r (QuotientAddGroup.mk α) (typicalModule r β) →
      ∑ k ∈ CGP.weightSet r, c k • circleMinus (typicalModule r β) (typicalModule r (α + k)) =
        CGP.deltaMinus r • (WeightModuleB.twist r).hom.app (typicalModule r β)) {k : ℤ}
    (hk : k ∈ CGP.weightSet r) : c k = CGP.modifiedDim r (α + k) := by
  have hr0 : r ≠ 0 := NeZero.ne r
  -- the difference of the two families of coefficients, with the powers of `q` that occur
  let f : Fin r → ℂ := fun i => CGP.qPow r (2 * (α + (1 - r + 2 * (i : ℕ))))
  let v : Fin r → ℂ := fun i =>
    (c (1 - r + 2 * (i : ℕ)) - CGP.modifiedDim r (α + ((1 - r + 2 * (i : ℕ) : ℤ) : ℂ))) *
      CGP.qPow r (((r - 1) ^ 2 - (α + (1 - r + 2 * (i : ℕ))) ^ 2) / 2 +
        (α + 1 - r) * (α + (1 - r + 2 * (i : ℕ))))
  have hf : Function.Injective f := by
    intro i j hij
    have h1 : CGP.qBrace r (2 * ((i : ℕ) - (j : ℕ))) = 0 := by
      have h2 : CGP.qBrace r (2 * ((i : ℕ) - (j : ℕ))) =
          (f i - f j) * CGP.qPow r (-(2 * (α + (1 - r + (i : ℕ) + (j : ℕ))))) := by
        simp only [f, CGP.qBrace, sub_mul, ← CGP.QPow.add]
        ring_nf
      rw [h2, hij, sub_self, zero_mul]
    obtain ⟨n, hn⟩ := (CGP.QBrace.eq_zero_iff hr0 _).mp h1
    have h3 : 2 * (((i : ℕ) : ℤ) - (j : ℕ)) = n * r := by exact_mod_cast hn
    have h4 : (r : ℤ) ∣ ((i : ℕ) : ℤ) - (j : ℕ) :=
      IsCoprime.dvd_of_dvd_mul_left (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hr))
        ⟨n, h3.trans (mul_comm _ _)⟩
    have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; omega)
    exact Fin.ext (by omega)
  have hv : v = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf fun m => ?_
    obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = α + (1 - r + 2 * (m : ℕ)) := ⟨_, rfl⟩
    have hdeg : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) (typicalModule r β) := by
      rw [WeightModuleB.hasDegree_typicalModule_iff, QuotientAddGroup.eq,
        AddSubgroup.mem_zmultiples_iff]
      exact ⟨-(m : ℕ), by rw [zsmul_eq_mul, hβ]; push_cast; ring⟩
    have hT : ∑ j ∈ Finset.range r, CGP.qPow r (β * (r - 1 - 2 * j)) ≠ 0 :=
      WeightModuleB.sum_qPow_ne_zero hr0 (Or.inl fun n hn => hα (n - (1 - r + 2 * (m : ℕ))) (by
        push_cast
        rw [← hn, hβ]
        ring))
    have h1 := (hc β hdeg).trans
      (WeightModuleB.sum_weightSet_smul_rightPartialTrace_hom _ CGP.ribbonSum_twist hα hdeg).symm
    have hS := fun k : ℤ => WeightModuleB.rightPartialTrace_monodromy_comp_inv_typicalModule _
      (CGP.ribbonSum_twist (r := r)) β (α + k)
    simp only [circleMinus, hS, smul_smul, ← Finset.sum_smul] at h1
    have : Nonempty (Fin r) := ⟨m⟩
    have : Nontrivial (typicalModule r β).obj.V := inferInstanceAs (Nontrivial (Fin r → ℂ))
    have h2 := sub_eq_zero.mpr (smul_left_injective_of_isIso _ h1)
    refine (mul_eq_zero.mp (Eq.trans ?_ h2)).resolve_right hT
    rw [← Finset.sum_sub_distrib, CGP.sum_weightSet, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
      (fun i : ℕ => c (1 - r + 2 * i) * _ - CGP.modifiedDim r (α + ((1 - r + 2 * i : ℤ) : ℂ)) * _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : CGP.qPow r (((r - 1) ^ 2 - (α + (1 - r + 2 * (i : ℕ))) ^ 2) / 2 +
          (α + 1 - r) * (α + (1 - r + 2 * (i : ℕ)))) *
        CGP.qPow r (2 * (α + (1 - r + 2 * (i : ℕ)))) ^ (m : ℕ) =
      CGP.qPow r (((r - 1) ^ 2 - (α + ((1 - r + 2 * (i : ℕ) : ℤ) : ℂ)) ^ 2) / 2) *
        CGP.qPow r (β * (α + ((1 - r + 2 * (i : ℕ) : ℤ) : ℂ))) := by
      rw [← CGP.QPow.natCast_mul, ← CGP.QPow.add, ← CGP.QPow.add, hβ]
      apply CGP.QPow.congr
      push_cast
      ring
    rw [WeightModuleB.sum_qPow_mul_add_eq, ← mul_assoc (CGP.qPow r _) (CGP.qPow r _), ← h3]
    ring
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  have h1 := congrFun hv ⟨i, Finset.mem_range.mp hi⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (CGP.QPow.ne_zero r _))

end Checks.UnrolledSl2
