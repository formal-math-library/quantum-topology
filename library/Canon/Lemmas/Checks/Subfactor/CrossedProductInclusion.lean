import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Factor
import Mathlib.Algebra.SkewMonoidAlgebra.Basic

/-!
# The crossed products of a group–subgroup subfactor

The source builds subfactors of index `[G : S]` as the inclusions `R ⋊ S ⊆ R ⋊ G` of crossed
products (p. 3), while `Subfactor.IsGroupSubgroupSubfactor` is stated for the fixed points
`R ^ G ⊆ R ^ S`. Both are the same data, seen from the two sides of the Hilbert space: when the
outer action on `R` is implemented by unitaries, the commutants of the fixed points are the crossed
products of the commutant `R'`. So the inclusion of the commutants, which is that of the basic
construction, is `R' ⋊ S ⊆ R' ⋊ G`.

## Main definitions

* `Checks.GroupSubgroup.conjAction`: the action of the unitaries on the commutant of `R`.
* `Checks.GroupSubgroup.sumHom`: the operator `∑ a g * W g` of a formal sum `∑ a g * u g`.

## Main results

* `Checks.GroupSubgroup.sumHom_injective`: the formal sums are operators.
* `Checks.GroupSubgroup.mem_commutant_iff_exists`: the operators that commute with the fixed points
  of a subgroup `S` are the sums over `S`.
-/

universe u v

namespace Checks.GroupSubgroup

open Subfactor SmallIndexSubfactors VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R Q : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)} {W : G →* (H →L[ℂ] H)}

/-- The operators that implement an action on `R` move the commutant of `R`. -/
theorem conj_mem_commutant (hW : ∀ g (x : R.toStarSubalgebra), W g * x = α g x * W g) (g : G)
    {a : H →L[ℂ] H} (ha : a ∈ R.commutant) : W g * a * W g⁻¹ ∈ R.commutant := by
  rw [mem_commutant_iff] at ha ⊢
  intro x hx
  let y := α g⁻¹ ⟨x, hx⟩
  have hy : α g y = ⟨x, hx⟩ := by rw [← action_mul_apply, mul_inv_cancel, action_one_apply]
  have h₁ : x * W g = W g * y := by rw [hW, hy]
  have h₂ : W g⁻¹ * x = y * W g⁻¹ := hW g⁻¹ ⟨x, hx⟩
  rw [mul_assoc _ _ x, h₂, ← mul_assoc, ← mul_assoc, h₁, mul_assoc _ _ a, ha y y.2]
  simp only [mul_assoc]

/-- The action on the commutant of `R` by the operators that implement an action on `R`. -/
@[reducible] noncomputable def conjAction
    (hW : ∀ g (x : R.toStarSubalgebra), W g * x = α g x * W g) :
    MulSemiringAction G R.commutant.toStarSubalgebra where
  smul g a := ⟨W g * a * W g⁻¹, conj_mem_commutant hW g a.2⟩
  one_smul a := Subtype.ext (by
    show W 1 * a * W 1⁻¹ = a
    simp)
  mul_smul g h a := Subtype.ext (by
    show W (g * h) * a * W (g * h)⁻¹ = W g * (W h * a * W h⁻¹) * W g⁻¹
    simp [mul_assoc])
  smul_zero g := Subtype.ext (by
    show W g * 0 * W g⁻¹ = 0
    simp)
  smul_add g a b := Subtype.ext (by
    show W g * (a + b) * W g⁻¹ = W g * a * W g⁻¹ + W g * b * W g⁻¹
    simp [mul_add, add_mul])
  smul_one g := Subtype.ext (by
    show W g * 1 * W g⁻¹ = 1
    rw [mul_one, ← map_mul, mul_inv_cancel, map_one])
  smul_mul g a b := Subtype.ext (by
    show W g * (a * b) * W g⁻¹ = W g * a * W g⁻¹ * (W g * b * W g⁻¹)
    have h : W g⁻¹ * W g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp only [mul_assoc]
    rw [← mul_assoc (W g⁻¹) (W g), h, one_mul])

/-- The operator `∑ a g * W g` of an element `∑ a g * u g` of the crossed product. -/
noncomputable def sumHom (hW : ∀ g (x : R.toStarSubalgebra), W g * x = α g x * W g) :
    letI := conjAction hW
    SkewMonoidAlgebra R.commutant.toStarSubalgebra G →+* (H →L[ℂ] H) :=
  letI := conjAction hW
  SkewMonoidAlgebra.liftNCRingHom R.commutant.toStarSubalgebra.toSubalgebra.val.toRingHom W
    fun {a g} => by
      show W g * a * W g⁻¹ * W g = W g * a
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

variable (hW : ∀ g (x : R.toStarSubalgebra), W g * x = α g x * W g)

/-- The operator of a formal sum over a finite group. -/
theorem sumHom_apply [Fintype G]
    (z : letI := conjAction hW; SkewMonoidAlgebra R.commutant.toStarSubalgebra G) :
    sumHom hW z = ∑ g, (z.coeff g : H →L[ℂ] H) * W g :=
  Finsupp.sum_fintype _ _ fun _ => zero_mul _

section Coordinates

variable [Fintype G] [DecidableEq G] {n : ℕ} {u v : Fin n → R.toStarSubalgebra}
  (huv : ∀ g, ∑ i, α g (v i) * u i = if g = 1 then 1 else 0)
include huv

omit [Fintype G] in
/-- The coordinates of an outer action separate the elements of the group. -/
theorem sum_coordinates (g h : G) : ∑ i, α g (v i) * α h (u i) = if g = h then 1 else 0 := by
  have e := congrArg (α h) (huv (h⁻¹ * g))
  simp only [map_sum, ← action_mul_apply, mul_inv_cancel_left, apply_ite (α h), map_one, map_zero,
    inv_mul_eq_one, map_mul (α h)] at e
  simpa only [eq_comm] using e

/-- An element of `R` from its coordinates. -/
theorem sum_mul_coordinates (y : R.toStarSubalgebra) :
    ∑ j, (∑ h, α h (y * v j)) * u j = y := by
  calc _ = ∑ h, α h y * ∑ j, α h (v j) * u j := by
        simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
        exact Finset.sum_comm
    _ = y := by simp [huv]

include hW in
omit [Fintype G] in
/-- The coordinates of one term `a * W h`. -/
theorem sum_mul_term_mul {a : H →L[ℂ] H} (ha : a ∈ R.commutant) (g h : G) :
    ∑ i, (α g (v i) : H →L[ℂ] H) * (a * W h) * u i = if g = h then a * W h else 0 := by
  have h₁ : ∀ i, (α g (v i) : H →L[ℂ] H) * (a * W h) * u i =
      a * (α g (v i) * α h (u i) : R.toStarSubalgebra) * W h := fun i => by
    rw [mul_assoc, mul_assoc a, hW, ← mul_assoc, ← mul_assoc,
      mem_commutant_iff.1 ha _ (α g (v i)).2]
    simp only [mul_assoc]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h₁ i, ← Finset.sum_mul, ← Finset.mul_sum,
    ← AddSubmonoidClass.coe_finsetSum, sum_coordinates huv]
  split_ifs <;> simp

include hW in
/-- The coordinates of a sum `∑ a h * W h`. -/
theorem sum_mul_sum_mul {a : G → H →L[ℂ] H} (ha : ∀ h, a h ∈ R.commutant) (g : G) :
    ∑ i, (α g (v i) : H →L[ℂ] H) * (∑ h, a h * W h) * u i = a g * W g := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun h _ => sum_mul_term_mul hW huv (ha h) g h,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ g)]

/-- The coordinates of an operator that commutes with the fixed points intertwine the action. -/
theorem sum_mul_mul_comm {T : H →L[ℂ] H}
    (hT : ∀ y, T * (∑ h, α h y : R.toStarSubalgebra) = (∑ h, α h y : R.toStarSubalgebra) * T)
    (g : G) (x : R.toStarSubalgebra) :
    (∑ i, (α g (v i) : H →L[ℂ] H) * T * u i) * x =
      α g x * ∑ i, (α g (v i) : H →L[ℂ] H) * T * u i := by
  have h₁ (j) : ∑ i, α g (v i) * ∑ h, α h (u i * x * v j) = α g x * α g (v j) := by
    simp only [Finset.mul_sum, map_mul, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_coordinates huv, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h₂ (i j) : (α g (v i) : H →L[ℂ] H) * T *
      ((∑ h, α h (u i * x * v j)) * u j : R.toStarSubalgebra) =
        (α g (v i) * ∑ h, α h (u i * x * v j) : R.toStarSubalgebra) * T * u j := by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, mul_assoc, ← mul_assoc T, hT]
    simp only [mul_assoc]
  calc _ = ∑ i, (α g (v i) : H →L[ℂ] H) * T * (u i * x : R.toStarSubalgebra) := by
        simp only [Finset.sum_mul, mul_assoc]
        rfl
    _ = ∑ i, ∑ j, (α g (v i) * ∑ h, α h (u i * x * v j) : R.toStarSubalgebra) * T * u j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← h₂]
        rw [← Finset.mul_sum, ← AddSubmonoidClass.coe_finsetSum, sum_mul_coordinates huv]
    _ = ∑ j, ((α g x * α g (v j) : R.toStarSubalgebra) : H →L[ℂ] H) * T * u j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← AddSubmonoidClass.coe_finsetSum, h₁]
    _ = _ := by
        simp only [Finset.mul_sum, MulMemClass.coe_mul, mul_assoc]

end Coordinates

/-- **The formal sums are operators:** the crossed product of the commutant acts faithfully. -/
theorem sumHom_injective [Finite G] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) :
    Function.Injective (sumHom hW) := by
  classical
  have := Fintype.ofFinite G
  let _ := conjAction hW
  obtain ⟨n, u, v, huv⟩ := exists_groupCoordinates hα hR
  refine (injective_iff_map_eq_zero _).2 fun z hz => SkewMonoidAlgebra.ext fun g => ?_
  rw [sumHom_apply] at hz
  have h := sum_mul_sum_mul hW huv (fun h => (z.coeff h).2) g
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero] at h
  refine Subtype.ext ?_
  calc (z.coeff g : H →L[ℂ] H) = z.coeff g * W g * W g⁻¹ := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = 0 := by rw [← h, zero_mul]

/-- **The commutants of the fixed points are the crossed products of the commutant.** Let an outer
action of a finite group `G` on a factor `R` of type II₁ be implemented by operators `W g`, and let
`Q` be the fixed points of a subgroup `S`. An operator commutes with `Q` exactly when it is a sum
`∑ a g * W g` over `S` with coefficients that commute with `R`. -/
theorem mem_commutant_iff_exists [Finite G] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    {S : Subgroup G} (hQ : IsFixedPointAlgebra R α (S : Set G) Q) (T : H →L[ℂ] H) :
    T ∈ Q.commutant ↔ letI := conjAction hW
      ∃ z : SkewMonoidAlgebra R.commutant.toStarSubalgebra G,
        (∀ g ∉ S, z.coeff g = 0) ∧ sumHom hW z = T := by
  classical
  have := Fintype.ofFinite G
  let _ := conjAction hW
  obtain ⟨n, u, v, huv⟩ := exists_groupCoordinates hα hR
  have hcomm : T ∈ Q.commutant → ∀ y : R.toStarSubalgebra, (y : H →L[ℂ] H) ∈ Q →
      T * y = y * T := fun hT y hy => (mem_commutant_iff.1 hT y hy).symm
  refine ⟨fun hT => ?_, fun ⟨z, hz, hzT⟩ => mem_commutant_iff.2 fun x hx => ?_⟩
  · let c (g : G) : H →L[ℂ] H := ∑ i, (α g (v i) : H →L[ℂ] H) * T * u i
    have hc (g : G) : c g * W g⁻¹ ∈ R.commutant := mem_commutant_iff.2 fun x hx => by
      have h := sum_mul_mul_comm huv (fun y => hcomm hT _ ((hQ.2 _).2 fun g _ =>
        action_sum_univ y g)) g (α g⁻¹ ⟨x, hx⟩)
      rw [← action_mul_apply, mul_inv_cancel, action_one_apply] at h
      rw [← mul_assoc, mul_assoc (c g), hW g⁻¹ ⟨x, hx⟩, ← mul_assoc]
      exact congrArg (· * W g⁻¹) h.symm
    have hsum : ∑ s : S, c s = T := by
      have h₁ (i) : ∑ s : S, (α s (v i) : H →L[ℂ] H) * T * u i =
          T * ((∑ s : S, α s (v i)) * u i : R.toStarSubalgebra) := by
        rw [MulMemClass.coe_mul, ← mul_assoc, hcomm hT _ ((hQ.2 _).2 (action_sum_subgroup S (v i))),
          AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.sum_mul]
      have h₂ : ∑ i, (∑ s : S, α s (v i)) * u i = 1 := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp [huv]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => h₁ i, ← Finset.mul_sum,
        ← AddSubmonoidClass.coe_finsetSum, h₂]
      exact mul_one T
    refine ⟨⟨Finsupp.equivFunOnFinite.symm fun g => if g ∈ S then ⟨_, hc g⟩ else 0⟩,
      fun g hg => if_neg hg, ?_⟩
    rw [sumHom_apply, ← hsum, ← Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (by simp) c,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    show ((if g ∈ S then ⟨_, hc g⟩ else 0 : R.commutant.toStarSubalgebra) : H →L[ℂ] H) * W g = _
    split_ifs
    · rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    · exact zero_mul _
  · rw [← hzT, sumHom_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ S
    · have h := hW g ⟨x, hQ.1 hx⟩
      rw [(hQ.2 ⟨x, hQ.1 hx⟩).1 hx g hg] at h
      rw [mul_assoc, h, ← mul_assoc, ← mul_assoc, mem_commutant_iff.1 (z.coeff g).2 x (hQ.1 hx)]
    · rw [hz g hg]
      simp

end Checks.GroupSubgroup
