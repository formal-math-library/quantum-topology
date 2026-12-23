/-
The height of the bottom row of an invertible matrix over the finite adèles.
-/
import Canon.NumberTheory.NumberField.IdeleGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Heights over the finite adèles

The height of a row `(x, y)` of finite adèles is the product of the `max (‖x_v‖, ‖y_v‖)`. For the
bottom row of an invertible matrix almost all factors are one. The height is multiplied by `‖d‖`
when the row is multiplied by an idèle `d`, and it does not change under the open subgroup of the
matrices that are integral with their inverses.

## Main definitions

* `ComplementaryLemmas.SphericalVector.finiteHeight`: the height of the bottom row.
* `ComplementaryLemmas.SphericalVector.integralSubgroup`: the open subgroup.
-/

open NumberField IsDedekindDomain HeightOneSpectrum Matrix

noncomputable section

namespace ComplementaryLemmas.SphericalVector

variable {F : Type*} [Field F] [NumberField F]

variable (F) in
/-- The matrices with integral entries. -/
def integralOrder (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) where
  carrier := {a | ∀ i j v, a i j v ∈ v.adicCompletionIntegers F}
  one_mem' i j v := by
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  mul_mem' {a b} ha hb i j v := by
    have h : (a * b) i j v = ∑ l, a i l v * b l j v := by
      rw [Matrix.mul_apply]
      exact map_sum (RestrictedProduct.evalRingHom _ v) _ _
    rw [h]
    exact sum_mem fun l _ => mul_mem (ha i l v) (hb l j v)

variable (F) in
/-- The group of the matrices that are integral with their inverses. -/
def integralSubgroup (n : ℕ) : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
  (integralOrder F n).units

theorem isOpen_integralSubgroup (n : ℕ) :
    IsOpen (integralSubgroup F n : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) := by
  have h : IsOpen {x : FiniteAdeleRing (𝓞 F) F | ∀ v, x v ∈ v.adicCompletionIntegers F} :=
    RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _
  have h' : IsOpen (integralOrder F n).carrier := by
    rw [show (integralOrder F n).carrier = ⋂ i, ⋂ j, (fun a => a i j) ⁻¹'
        {x | ∀ v, x v ∈ v.adicCompletionIntegers F} by ext a; simp [integralOrder]]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      h.preimage (continuous_id.matrix_elem i j)
  exact (h'.preimage Units.continuous_val).inter (h'.preimage Units.continuous_coe_inv)

/-- The height of the bottom row of a matrix at a finite place. -/
def localHeight (b : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F))
    (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  max ‖b 1 0 v‖ ‖b 1 1 v‖

/-- The height of the bottom row of a matrix over the finite adèles. -/
def finiteHeight (b : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) : ℝ :=
  ∏ᶠ v, localHeight b v

variable {v : HeightOneSpectrum (𝓞 F)}

theorem mul_apply_apply (a b : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) (i j : Fin 2) :
    (a * b) i j v = a i 0 v * b 0 j v + a i 1 v * b 1 j v := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rfl

theorem norm_le_one_of_mem {x : v.adicCompletion F} (hx : x ∈ v.adicCompletionIntegers F) :
    ‖x‖ ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff.2 hx

theorem localHeight_mul_le (b : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F))
    {k : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)}
    (hk : ∀ i j, k i j v ∈ v.adicCompletionIntegers F) :
    localHeight (b * k) v ≤ localHeight b v := by
  have h (j : Fin 2) : ‖(b * k) 1 j v‖ ≤ localHeight b v := by
    rw [mul_apply_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_) <;> rw [norm_mul]
    exacts [mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem (hk 0 j)),
      mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem (hk 1 j))]
  exact max_le (h 0) (h 1)

theorem localHeight_mul (b : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F))
    {k : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)}
    (hk : ∀ i j, k.1 i j v ∈ v.adicCompletionIntegers F)
    (hk' : ∀ i j, (k⁻¹).1 i j v ∈ v.adicCompletionIntegers F) :
    localHeight (b * k.1) v = localHeight b v := by
  refine le_antisymm (localHeight_mul_le b hk) ?_
  have := localHeight_mul_le (b * k.1) hk'
  rwa [mul_assoc, Units.mul_inv, mul_one] at this

theorem localHeight_one : localHeight (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) v =
    1 := by
  have h (x : FiniteAdeleRing (𝓞 F) F) (hx : x = 0) : ‖x v‖ = 0 := norm_eq_zero.2 (hx ▸ rfl)
  have h' (x : FiniteAdeleRing (𝓞 F) F) (hx : x = 1) : ‖x v‖ = 1 :=
    (congrArg norm (hx ▸ rfl : x v = 1)).trans norm_one
  rw [localHeight, h _ (one_apply_ne (by decide)), h' _ (one_apply_eq 1)]
  exact max_eq_right zero_le_one

theorem localHeight_pos (b : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) : 0 < localHeight b.1 v := by
  by_contra h
  obtain ⟨h0, h1⟩ := max_le_iff.1 (not_lt.1 h)
  have h2 := congrArg (fun a : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F) => a 1 1 v) b.3
  rw [mul_apply_apply, norm_le_zero_iff.1 h0, norm_le_zero_iff.1 h1, zero_mul, zero_mul,
    add_zero] at h2
  exact zero_ne_one (h2.trans (congrArg (fun x : FiniteAdeleRing (𝓞 F) F => x v) (one_apply_eq 1)))

/-- Almost all the factors of the height are one. -/
theorem hasFiniteMulSupport_localHeight (b : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) :
    Function.HasFiniteMulSupport (localHeight b.1) := by
  have h (a : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) :
      ∀ᶠ v in Filter.cofinite, ∀ i j, a i j v ∈ v.adicCompletionIntegers F :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (a i j).2
  refine (Filter.eventually_cofinite.1 ((h b.1).and (h (b⁻¹).1))).subset fun v hv hb => hv ?_
  rw [← one_mul b.1, localHeight_mul 1 hb.1 hb.2, localHeight_one]

theorem finiteHeight_pos (b : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) : 0 < finiteHeight b.1 :=
  finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun _ => localHeight_pos b

/-- The height does not change under the integral matrices. -/
theorem finiteHeight_mul (b : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F))
    {k : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)} (hk : k ∈ integralSubgroup F 2) :
    finiteHeight (b * k.1) = finiteHeight b :=
  finprod_congr fun v => localHeight_mul b (fun i j => hk.1 i j v) fun i j => hk.2 i j v

/-- The determinant of an integral matrix with integral inverse is a unit at every place. -/
theorem norm_det_eq_one {k : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)}
    (hk : k ∈ integralSubgroup F 2) : ‖(k.1.det : FiniteAdeleRing (𝓞 F) F) v‖ = 1 := by
  have h {a : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)} (ha : a ∈ integralOrder F 2) :
      ‖(a.det : FiniteAdeleRing (𝓞 F) F) v‖ ≤ 1 := by
    rw [det_fin_two]
    exact norm_le_one_of_mem (sub_mem (mul_mem (ha 0 0 v) (ha 1 1 v))
      (mul_mem (ha 0 1 v) (ha 1 0 v)))
  have h1 : (k.1.det * (k⁻¹).1.det : FiniteAdeleRing (𝓞 F) F) = 1 := by
    rw [← det_mul, Units.mul_inv, det_one]
  have h2 : ‖(k.1.det : FiniteAdeleRing (𝓞 F) F) v‖ *
      ‖((k⁻¹).1.det : FiniteAdeleRing (𝓞 F) F) v‖ = 1 := by
    rw [← norm_mul]
    exact (congrArg (fun x : FiniteAdeleRing (𝓞 F) F => ‖x v‖) h1).trans norm_one
  refine le_antisymm (h hk.1) ?_
  rw [← h2]
  exact mul_le_of_le_one_right (norm_nonneg _) (h hk.2)

/-- The height of a row multiplied by an idèle `d`. -/
theorem finiteHeight_eq_mul (b : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F))
    {b' : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)} (d : (FiniteAdeleRing (𝓞 F) F)ˣ)
    (h : ∀ j, b' 1 j = d * b.1 1 j) : finiteHeight b' = (∏ᶠ v, ‖d.1 v‖) * finiteHeight b.1 := by
  have hd : Function.HasFiniteMulSupport fun v => ‖d.1 v‖ :=
    (Filter.eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 d.isUnit).2).subset fun v hv h =>
      hv (show ‖d.1 v‖ = 1 by rw [FinitePlace.norm_def, h, map_one, NNReal.coe_one])
  rw [finiteHeight, finiteHeight, ← finprod_mul_distrib hd (hasFiniteMulSupport_localHeight b)]
  refine finprod_congr fun v => ?_
  have h' (j : Fin 2) : ‖b' 1 j v‖ = ‖d.1 v‖ * ‖b.1 1 j v‖ := by
    rw [h j, ← norm_mul]
    rfl
  rw [localHeight, localHeight, h', h', mul_max_of_nonneg _ _ (norm_nonneg _)]

end ComplementaryLemmas.SphericalVector

end
