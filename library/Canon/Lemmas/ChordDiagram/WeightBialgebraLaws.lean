/-
Values and laws of the structure maps of the bialgebra of framed weight systems.
-/
import Canon.Lemmas.ChordDiagram.WeightBialgebra
import Canon.Lemmas.ChordDiagram.CoproductLaws
import Canon.Lemmas.ChordDiagram.OrderCount

/-!
# Values and laws of the bialgebra of framed weight systems

* `ChordDiagram.orderWeight K n`: the weight system `I_n` as a framed weight system.
* `ChordDiagram.weightProduct_orderWeight`: `I_m · I_n = (m + n choose m) I_{m + n}`.
* `ChordDiagram.weightProduct_comm`, `ChordDiagram.weightProduct_unit_tmul`: the product is
  commutative and `I_0` is its unit.
* `ChordDiagram.weightCoproduct_orderWeight`: `δ I_n = ∑ I_p ⊗ I_{n - p}`.
* `ChordDiagram.comm_weightCoproduct`, `ChordDiagram.lid_rTensor_weightCounit_weightCoproduct`:
  the coproduct is cocommutative and the evaluation at the empty diagram is its counit.
* `ChordDiagram.weightCounit_weightProduct_tmul`, `ChordDiagram.weightCoproduct_weightUnit`: the
  counit is multiplicative and the unit is group-like.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (K : Type*) [Field K]

/-! ### The weight systems `I_n` -/

/-- The weight system `I_n` as a framed weight system: the functional whose value at the class
of a chord diagram is `1` when the diagram has `n` chords and `0` otherwise. -/
def orderWeight (n : ℕ) : ↥(gradedWeightSystems K) :=
  ⟨Space.orderCount K 1 n, mem_gradedWeightSystems_iff.mpr ⟨n + 1, fun m hm _ hx =>
    Space.eq_zero_of_mem_degree (fun D hD => by
      rw [Space.orderCount_of, if_neg (by omega)]) hx⟩⟩

variable {K}

/-- The value of `orderWeight K n` at the class of a chord diagram is `1` if the diagram has `n`
chords and `0` otherwise. -/
theorem orderWeight_apply_of (n : ℕ) (D : OnCircles 1) :
    (orderWeight K n).1 (Space.of K D) = if D.order = n then 1 else 0 :=
  Space.orderCount_of K n D

/-- Two framed weight systems with the same values at the classes of the diagrams are equal. -/
theorem gradedWeightSystems_ext {w w' : gradedWeightSystems K}
    (h : ∀ D : OnCircles 1, w.1 (Space.of K D) = w'.1 (Space.of K D)) : w = w' :=
  Subtype.ext (Space.hom_ext h)

/-- The unit of the bialgebra of framed weight systems is `I_0`. -/
theorem weightUnit_eq_orderWeight : weightUnit K = orderWeight K 0 :=
  gradedWeightSystems_ext fun D => by
    rw [orderWeight_apply_of]
    exact Space.unitCounit_snd_of K D

/-- A functional whose value at the class of every diagram is `1` is not a framed weight
system. -/
theorem not_mem_gradedWeightSystems_of_forall_eq_one {w : Module.Dual K (Space K 1)}
    (h : ∀ D : OnCircles 1, w (Space.of K D) = 1) : w ∉ gradedWeightSystems K := by
  intro hw
  obtain ⟨N, hN⟩ := mem_gradedWeightSystems_iff.mp hw
  obtain ⟨D, hD⟩ := OnCircles.exists_order_eq N
  have h1 := hN N le_rfl (Space.of K D) (hD ▸ Space.of_mem_degree K D)
  rw [h D] at h1
  exact one_ne_zero h1

/-! ### The product -/

/-- The value of the product of two framed weight systems at the class of a chord diagram with
Gauss code `w`: the sum, over the sets `J` of chords, of the value of the first at the diagram
that keeps `J` times the value of the second at the diagram that keeps the other chords. -/
theorem weightProduct_tmul_apply_of_mk (w₁ w₂ : gradedWeightSystems K) {w : Fin 1 → List ℕ}
    (hw : IsCode w) :
    (weightProduct K (w₁ ⊗ₜ[K] w₂)).1 (Space.of K (OnCircles.mk w hw))
      = ∑ J ∈ (flat w).toFinset.powerset,
          w₁.1 (Space.of K (OnCircles.mk (restrict w J) (hw.restrict J)))
            * w₂.1 (Space.of K
              (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _))) := by
  rw [weightProduct_apply, comul_of_mk K hw, map_sum]
  rfl

/-- `I_m · I_n = (m + n choose m) I_{m + n}`: a diagram with `m + n` chords has `m + n choose m`
sets of `m` chords. -/
theorem weightProduct_orderWeight (m n : ℕ) :
    weightProduct K (orderWeight K m ⊗ₜ[K] orderWeight K n)
      = ((m + n).choose m : K) • orderWeight K (m + n) := by
  refine gradedWeightSystems_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [weightProduct_tmul_apply_of_mk, Submodule.coe_smul, LinearMap.smul_apply,
    orderWeight_apply_of, OnCircles.order_mk_eq_card hw]
  have hterm : ∀ J ∈ (flat w).toFinset.powerset,
      (orderWeight K m).1 (Space.of K (OnCircles.mk (restrict w J) (hw.restrict J)))
        * (orderWeight K n).1 (Space.of K
          (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _)))
        = if J.card = m ∧ (flat w).toFinset.card = m + n then (1 : K) else 0 := by
    intro J hJ
    have hJ' := Finset.mem_powerset.mp hJ
    have hcard := Finset.card_le_card hJ'
    rw [orderWeight_apply_of, orderWeight_apply_of, OnCircles.order_mk_restrict hw hJ',
      OnCircles.order_mk_restrict hw Finset.sdiff_subset, Finset.card_sdiff_of_subset hJ']
    by_cases h1 : J.card = m
    · by_cases h2 : (flat w).toFinset.card = m + n
      · rw [if_pos h1, if_pos (by omega), if_pos ⟨h1, h2⟩, mul_one]
      · rw [if_pos h1, if_neg (by omega), if_neg (fun h => h2 h.2), mul_zero]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
  rw [Finset.sum_congr rfl hterm]
  by_cases h2 : (flat w).toFinset.card = m + n
  · simp only [h2, and_true, if_true]
    rw [Finset.sum_boole, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, h2,
      smul_eq_mul, mul_one]
  · simp only [h2, and_false, if_false]
    rw [Finset.sum_const_zero, smul_zero]

/-- The tensor of two framed weight systems in the other order acts through the exchange of the
two factors. -/
theorem weightTensor_tmul_comm (w₁ w₂ : gradedWeightSystems K) (z : Space K 1 ⊗[K] Space K 1) :
    weightTensor K (w₂ ⊗ₜ[K] w₁) z
      = weightTensor K (w₁ ⊗ₜ[K] w₂) (TensorProduct.comm K (Space K 1) (Space K 1) z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul a b => rw [TensorProduct.comm_tmul, weightTensor_tmul, weightTensor_tmul, mul_comm]

/-- The product of framed weight systems is commutative. -/
theorem weightProduct_comm (w₁ w₂ : gradedWeightSystems K) :
    weightProduct K (w₂ ⊗ₜ[K] w₁) = weightProduct K (w₁ ⊗ₜ[K] w₂) :=
  Subtype.ext (LinearMap.ext fun x => by
    rw [weightProduct_apply, weightProduct_apply, weightTensor_tmul_comm, comm_comul])

/-- The tensor of `I_0` and a framed weight system `w` acts by applying the counit to the first
factor and `w` to the result. -/
theorem weightTensor_weightUnit_tmul (w : gradedWeightSystems K)
    (z : Space K 1 ⊗[K] Space K 1) :
    weightTensor K (weightUnit K ⊗ₜ[K] w) z
      = w.1 (TensorProduct.lid K (Space K 1)
        (LinearMap.rTensor (Space K 1) (Space.unitCounit K).2 z)) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
    rfl

/-- `I_0` is a left unit of the product of framed weight systems. -/
theorem weightProduct_unit_tmul (w : gradedWeightSystems K) :
    weightProduct K (weightUnit K ⊗ₜ[K] w) = w :=
  Subtype.ext (LinearMap.ext fun x => by
    rw [weightProduct_apply, weightTensor_weightUnit_tmul, lid_rTensor_counit_comul])

/-- `I_0` is a right unit of the product of framed weight systems. -/
theorem weightProduct_tmul_unit (w : gradedWeightSystems K) :
    weightProduct K (w ⊗ₜ[K] weightUnit K) = w := by
  rw [weightProduct_comm, weightProduct_unit_tmul]

/-! ### The coproduct -/

/-- `δ I_n = ∑ I_p ⊗ I_{n - p}`: the order of a product of two diagrams is the sum of the
orders. -/
theorem weightCoproduct_orderWeight (n : ℕ) :
    weightCoproduct K (orderWeight K n)
      = ∑ p ∈ Finset.range (n + 1), orderWeight K p ⊗ₜ[K] orderWeight K (n - p) := by
  refine weightCoproduct_eq fun x y => ?_
  have key : (TensorProduct.mk K (Space K 1) (Space K 1)).compr₂
      (weightTensor K (∑ p ∈ Finset.range (n + 1), orderWeight K p ⊗ₜ[K] orderWeight K (n - p)))
        = (LinearMap.mul K (Space K 1)).compr₂ (orderWeight K n).1 := by
    refine Space.hom_ext₂ fun D E => ?_
    obtain ⟨F, hF, hFo⟩ := Space.exists_of_mul_of K D E
    rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
      LinearMap.mul_apply', hF, orderWeight_apply_of, hFo, map_sum, LinearMap.sum_apply]
    simp only [weightTensor_tmul, orderWeight_apply_of]
    by_cases h : D.order + E.order = n
    · rw [if_pos h, Finset.sum_eq_single D.order]
      · rw [if_pos rfl, if_pos (by omega), mul_one]
      · intro p _ hp
        rw [if_neg (Ne.symm hp), zero_mul]
      · intro hD
        exact absurd (Finset.mem_range.mpr (by omega)) hD
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_range.mp hp
      by_cases h1 : D.order = p
      · rw [if_pos h1, if_neg (by omega), mul_zero]
      · rw [if_neg h1, zero_mul]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- A tensor of framed weight systems with its factors exchanged acts through the exchange of
the two arguments. -/
theorem weightTensor_comm (t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K))
    (x y : Space K 1) :
    weightTensor K (TensorProduct.comm K _ _ t) (x ⊗ₜ[K] y) = weightTensor K t (y ⊗ₜ[K] x) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb]
  | tmul w₁ w₂ => rw [TensorProduct.comm_tmul, weightTensor_tmul, weightTensor_tmul, mul_comm]

/-- The coproduct of framed weight systems is cocommutative. -/
theorem comm_weightCoproduct (w : gradedWeightSystems K) :
    TensorProduct.comm K _ _ (weightCoproduct K w) = weightCoproduct K w :=
  (weightCoproduct_eq fun x y => by
    rw [weightTensor_comm, weightTensor_weightCoproduct, mul_comm]).symm

/-- Applying the counit to the first factor of a tensor of framed weight systems gives the
functional `x ↦ t (1 ⊗ x)`. -/
theorem lid_rTensor_weightCounit_apply
    (t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K)) (x : Space K 1) :
    (TensorProduct.lid K ↥(gradedWeightSystems K)
      (LinearMap.rTensor ↥(gradedWeightSystems K) (weightCounit K) t)).1 x
        = weightTensor K t ((1 : Space K 1) ⊗ₜ[K] x) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, ← ha, ← hb]
    rfl
  | tmul w₁ w₂ =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, weightTensor_tmul]
    rfl

/-- The counit law: applying the counit to the first factor of the coproduct of a framed weight
system gives the framed weight system back. -/
theorem lid_rTensor_weightCounit_weightCoproduct (w : gradedWeightSystems K) :
    TensorProduct.lid K ↥(gradedWeightSystems K)
      (LinearMap.rTensor ↥(gradedWeightSystems K) (weightCounit K) (weightCoproduct K w)) = w :=
  Subtype.ext (LinearMap.ext fun x => by
    rw [lid_rTensor_weightCounit_apply, weightTensor_weightCoproduct, one_mul])

/-! ### The unit and the counit -/

/-- The counit of a framed weight system is its value at the unit of the algebra of chord
diagrams. -/
theorem weightCounit_apply (w : gradedWeightSystems K) : weightCounit K w = w.1 1 :=
  rfl

/-- The counit sends the unit to `1`. -/
theorem weightCounit_weightUnit : weightCounit K (weightUnit K) = 1 :=
  Space.unitCounit_snd_one K

/-- The counit of a product is the product of the counits. -/
theorem weightCounit_weightProduct_tmul (w₁ w₂ : gradedWeightSystems K) :
    weightCounit K (weightProduct K (w₁ ⊗ₜ[K] w₂)) = weightCounit K w₁ * weightCounit K w₂ := by
  rw [weightCounit_apply, weightProduct_apply, comul_one, weightTensor_tmul]
  rfl

/-- The unit is group-like: `δ I_0 = I_0 ⊗ I_0`. -/
theorem weightCoproduct_weightUnit :
    weightCoproduct K (weightUnit K) = weightUnit K ⊗ₜ[K] weightUnit K :=
  weightCoproduct_eq fun x y => by
    rw [weightTensor_tmul]
    exact (Space.unitCounit_snd_mul K x y).symm

end ChordDiagram

end
