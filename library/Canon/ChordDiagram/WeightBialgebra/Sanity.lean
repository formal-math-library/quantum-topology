import Canon.ChordDiagram.WeightBialgebra
import Canon.ChordDiagram.WeightSpaces
import Canon.Lemmas.ChordDiagram.WeightBialgebraStructure
import Canon.Lemmas.ChordDiagram.WeightBialgebraGrading

/-!
# Tests for the bialgebra of framed weight systems

The bialgebra `weightBialgebra K` is a space with four structure maps. The tests name its five
components: the space `(weightBialgebra K).1`, the product `(weightBialgebra K).2.1`, the
coproduct `(weightBialgebra K).2.2.1`, the unit `(weightBialgebra K).2.2.2.1` and the counit
`(weightBialgebra K).2.2.2.2`. The space is the graded dual of the space of chord diagrams: the
direct sum of the duals of its parts, a proper subspace of the dual. The product and the
coproduct obey the two formulas of the source, the zero defaults of the definitions are never
taken, and the four structure maps satisfy the laws of a commutative and cocommutative
bialgebra; they are the operations of a bialgebra structure in the sense of Mathlib
(`eq_bialgebra`, `bialgebra_mul`, `bialgebra_one`, `bialgebra_comul`, `bialgebra_counit`). The
values computed are those of the weight systems `I_n`, which are `1` on the diagrams with `n`
chords and `0` on the others: `I_m · I_n = (m + n choose m) I_{m + n}` and
`δ I_n = ∑ I_p ⊗ I_{n - p}`, and the example of the source, `(w₁ · w₂) (D) = 2ab` for a diagram
`D` with two chords.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

namespace WeightBialgebraSanity

variable (K : Type*) [Field K]

/-! ### The space of framed weight systems -/

/-- A functional is a framed weight system exactly when it vanishes on the parts of all degrees
from some degree on. -/
theorem mem_iff_exists_bound {w : Module.Dual K (Space K 1)} :
    w ∈ (weightBialgebra K).1 ↔ ∃ N, ∀ n, N ≤ n → ∀ x ∈ Space.degree K 1 n, w x = 0 :=
  mem_gradedWeightSystems_iff

/-- A functional is a framed weight system exactly when it vanishes at the classes of all chord
diagrams with at least `N` chords, for some `N`. -/
theorem mem_iff_exists_bound_of {w : Module.Dual K (Space K 1)} :
    w ∈ (weightBialgebra K).1 ↔ ∃ N, ∀ D : OnCircles 1, N ≤ D.order → w (Space.of K D) = 0 := by
  change w ∈ gradedWeightSystems K ↔ _
  rw [mem_gradedWeightSystems_iff]
  refine exists_congr fun N => ⟨fun h D hD => h _ hD _ (Space.of_mem_degree K D),
    fun h n hn x hx => Space.eq_zero_of_mem_degree (fun D hD => h D (hD ▸ hn)) hx⟩

/-- The graded dual: the space of framed weight systems is the sum, inside the dual of the space
of chord diagrams, of the spaces `W_n` of the functionals that vanish on the parts of all degrees
other than `n`. -/
theorem eq_iSup_degreeDual :
    (weightBialgebra K).1
      = ⨆ n : ℕ, ⨅ (m : ℕ) (_ : m ≠ n), (Space.degree K 1 m).dualAnnihilator :=
  gradedWeightSystems_eq_iSup K

/-- The sum of the spaces `W_n` is direct. -/
theorem iSupIndep_degreeDual :
    iSupIndep fun n : ℕ => ⨅ (m : ℕ) (_ : m ≠ n), (Space.degree K 1 m).dualAnnihilator :=
  Space.iSupIndep_iInf_dualAnnihilator_degree

/-- The space `W_n` is the dual of the part of degree `n`: a functional on the part of degree `n`
extends in exactly one way to a functional on the space of chord diagrams that vanishes on the
parts of the other degrees. -/
theorem existsUnique_extension (n : ℕ) (f : Module.Dual K (Space.degree K 1 n)) :
    ∃! w : Module.Dual K (Space K 1),
      (∀ m, m ≠ n → ∀ x ∈ Space.degree K 1 m, w x = 0) ∧ ∀ x : Space.degree K 1 n, w x = f x :=
  Space.existsUnique_dual_extension n f

/-- A functional that vanishes on the parts of all degrees other than `n` is a framed weight
system. -/
theorem mem_of_vanishes_off_degree {n : ℕ} {w : Module.Dual K (Space K 1)}
    (h : ∀ m, m ≠ n → ∀ x ∈ Space.degree K 1 m, w x = 0) : w ∈ (weightBialgebra K).1 :=
  mem_gradedWeightSystems_iff.mpr ⟨n + 1, fun m hm x hx => h m (by omega) x hx⟩

/-- Example: the weight system `I_n` of `ChordDiagram.orderIndicator`, extended linearly, is a
framed weight system. -/
theorem exists_orderIndicator (n : ℕ) :
    ∃ w : (weightBialgebra K).1, ∀ D : OnCircles 1,
      w.1 (Space.of K D) = (orderIndicator K n).1 D :=
  ⟨orderWeight K n, fun D => orderWeight_apply_of n D⟩

/-- A framed weight system is determined by its values at the classes of the chord diagrams. -/
theorem ext_of {w w' : (weightBialgebra K).1}
    (h : ∀ D : OnCircles 1, w.1 (Space.of K D) = w'.1 (Space.of K D)) : w = w' :=
  gradedWeightSystems_ext h

/-- Non-example: there is a functional whose value at every chord diagram is `1`, and it is not
a framed weight system. -/
theorem exists_not_mem :
    ∃ w : Module.Dual K (Space K 1),
      (∀ D : OnCircles 1, w (Space.of K D) = 1) ∧ w ∉ (weightBialgebra K).1 := by
  have h : ∀ D : OnCircles 1, (fourTerm K 1).liftQ
      (Finsupp.linearCombination K fun _ : OnCircles 1 => (1 : K))
      (fourTerm_le_ker_linearCombination_order K 1 fun _ => (1 : K)) (Space.of K D) = 1 :=
    fun D => by
      change Finsupp.linearCombination K (fun _ : OnCircles 1 => (1 : K)) (Finsupp.single D 1) = 1
      rw [Finsupp.linearCombination_single, one_smul]
  exact ⟨_, h, not_mem_gradedWeightSystems_of_forall_eq_one h⟩

/-- The space of framed weight systems is a proper subspace of the dual of the space of chord
diagrams. -/
theorem ne_top : (weightBialgebra K).1 ≠ ⊤ := by
  obtain ⟨w, -, hw⟩ := exists_not_mem K
  exact fun h => hw (h ▸ Submodule.mem_top)

/-! ### The product -/

/-- The formula of the source: `(w₁ · w₂) (x) = (w₁ ⊗ w₂) (δ x)`, where `w₁ ⊗ w₂` sends `y ⊗ z`
to `w₁ y * w₂ z`. -/
theorem product_apply (w₁ w₂ : (weightBialgebra K).1) (x : Space K 1) :
    ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂)).1 x
      = TensorProduct.dualDistrib K (Space K 1) (Space K 1) (w₁.1 ⊗ₜ[K] w₂.1) (comul K 1 x) :=
  weightProduct_apply (w₁ ⊗ₜ[K] w₂) x

/-- The zero default of the product is not taken: the transpose of the coproduct of chord
diagrams sends the functional that a tensor of framed weight systems gives on the tensor square
of the space of chord diagrams to a framed weight system. -/
theorem product_default_not_taken (t : ↥(weightBialgebra K).1 ⊗[K] ↥(weightBialgebra K).1) :
    (comul K 1).dualMap (TensorProduct.dualDistrib K (Space K 1) (Space K 1)
        (TensorProduct.map (weightBialgebra K).1.subtype (weightBialgebra K).1.subtype t))
      ∈ (weightBialgebra K).1 :=
  dualMap_comul_weightTensor_mem K t

/-- The value of a product at a chord diagram with Gauss code `w`: the sum over the sets `J` of
chords of the value of the first factor at the diagram that keeps the chords of `J` times the
value of the second factor at the diagram that keeps the other chords. -/
theorem product_apply_of_mk (w₁ w₂ : (weightBialgebra K).1) {w : Fin 1 → List ℕ}
    (hw : IsCode w) :
    ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂)).1 (Space.of K (OnCircles.mk w hw))
      = ∑ J ∈ (flat w).toFinset.powerset,
          w₁.1 (Space.of K (OnCircles.mk (restrict w J) (hw.restrict J)))
            * w₂.1 (Space.of K
              (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _))) :=
  weightProduct_tmul_apply_of_mk w₁ w₂ hw

/-- `I_m · I_n = (m + n choose m) I_{m + n}`, in values: for framed weight systems `w₁` and `w₂`
with the values of `I_m` and of `I_n`, the value of the product at a diagram `D` is the binomial
coefficient when `D` has `m + n` chords, and `0` otherwise. -/
theorem product_orderIndicator (m n : ℕ) (w₁ w₂ : (weightBialgebra K).1)
    (h₁ : ∀ D : OnCircles 1, w₁.1 (Space.of K D) = (orderIndicator K m).1 D)
    (h₂ : ∀ D : OnCircles 1, w₂.1 (Space.of K D) = (orderIndicator K n).1 D) (D : OnCircles 1) :
    ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂)).1 (Space.of K D)
      = ((m + n).choose m : K) * (orderIndicator K (m + n)).1 D := by
  have e₁ : w₁ = orderWeight K m :=
    gradedWeightSystems_ext fun D => (h₁ D).trans (orderWeight_apply_of m D).symm
  have e₂ : w₂ = orderWeight K n :=
    gradedWeightSystems_ext fun D => (h₂ D).trans (orderWeight_apply_of n D).symm
  rw [e₁, e₂]
  change (weightProduct K (orderWeight K m ⊗ₜ[K] orderWeight K n)).1 (Space.of K D) = _
  rw [weightProduct_orderWeight]
  change ((m + n).choose m : K) • (orderWeight K (m + n)).1 (Space.of K D) = _
  rw [orderWeight_apply_of, smul_eq_mul]
  rfl

/-- The example of the source: if `w₁` takes the value `a` at the diagram with one chord and `0`
at all other diagrams, and `w₂` takes the value `b` at the diagram with one chord and `0` at all
other diagrams, then the value of `w₁ · w₂` at a diagram with two chords is `2ab`. -/
theorem product_example (a b : K) (w₁ w₂ : (weightBialgebra K).1)
    (h₁ : ∀ D : OnCircles 1, w₁.1 (Space.of K D) = if D.order = 1 then a else 0)
    (h₂ : ∀ D : OnCircles 1, w₂.1 (Space.of K D) = if D.order = 1 then b else 0)
    (D : OnCircles 1) (hD : D.order = 2) :
    ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂)).1 (Space.of K D) = 2 * a * b := by
  have e₁ : w₁ = a • orderWeight K 1 := gradedWeightSystems_ext fun D => by
    change _ = a • (orderWeight K 1).1 (Space.of K D)
    rw [h₁, orderWeight_apply_of, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have e₂ : w₂ = b • orderWeight K 1 := gradedWeightSystems_ext fun D => by
    change _ = b • (orderWeight K 1).1 (Space.of K D)
    rw [h₂, orderWeight_apply_of, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [e₁, e₂]
  change (weightProduct K ((a • orderWeight K 1) ⊗ₜ[K] (b • orderWeight K 1))).1
    (Space.of K D) = _
  rw [TensorProduct.smul_tmul_smul, map_smul, weightProduct_orderWeight]
  change (a * b) • (((1 + 1).choose 1 : ℕ) : K) • (orderWeight K (1 + 1)).1 (Space.of K D) = _
  rw [orderWeight_apply_of, if_pos hD, smul_eq_mul, smul_eq_mul, mul_one]
  have h2 : (((1 + 1).choose 1 : ℕ) : K) = 2 := by norm_num
  rw [h2]
  ring

/-- The example of the source at the diagram with two crossing chords. -/
theorem product_example_cross (a b : K) (w₁ w₂ : (weightBialgebra K).1)
    (h₁ : ∀ D : OnCircles 1, w₁.1 (Space.of K D) = if D.order = 1 then a else 0)
    (h₂ : ∀ D : OnCircles 1, w₂.1 (Space.of K D) = if D.order = 1 then b else 0) :
    ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂)).1
        (Space.of K (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
      = 2 * a * b :=
  product_example K a b w₁ w₂ h₁ h₂ _ (by decide)

/-- The product is commutative. -/
theorem product_comm (w₁ w₂ : (weightBialgebra K).1) :
    (weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂) = (weightBialgebra K).2.1 (w₂ ⊗ₜ[K] w₁) :=
  weightProduct_comm w₂ w₁

/-- The product is associative. -/
theorem product_assoc (w₁ w₂ w₃ : (weightBialgebra K).1) :
    (weightBialgebra K).2.1 ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂) ⊗ₜ[K] w₃)
      = (weightBialgebra K).2.1 (w₁ ⊗ₜ[K] (weightBialgebra K).2.1 (w₂ ⊗ₜ[K] w₃)) :=
  weightProduct_assoc w₁ w₂ w₃

/-- Link: the product is the convolution product of Mathlib, for the linear maps from the
coalgebra of chord diagrams to the ground field. -/
theorem product_eq_convolution (w₁ w₂ : (weightBialgebra K).1) :
    ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂)).1
      = (WithConv.toConv w₁.1 * WithConv.toConv w₂.1).ofConv :=
  coe_weightProduct_tmul w₁ w₂

/-! ### The unit -/

/-- The unit is `I_0`: its value is `1` at the diagram without chords and `0` at the diagrams
with chords. -/
theorem unit_apply_of (D : OnCircles 1) :
    (weightBialgebra K).2.2.2.1.1 (Space.of K D) = if D.order = 0 then 1 else 0 :=
  Space.unitCounit_snd_of K D

/-- The unit has the values of the weight system `I_0` of `ChordDiagram.orderIndicator`. -/
theorem unit_apply_of_eq_orderIndicator (D : OnCircles 1) :
    (weightBialgebra K).2.2.2.1.1 (Space.of K D) = (orderIndicator K 0).1 D :=
  Space.unitCounit_snd_of K D

/-- Link: the unit is the counit of the coalgebra of chord diagrams. -/
theorem unit_eq_counit : (weightBialgebra K).2.2.2.1.1 = (Coalgebra.counit : Space K 1 →ₗ[K] K) :=
  rfl

/-- The value of the unit at the diagram without chords is `1`. -/
theorem unit_apply_empty :
    (weightBialgebra K).2.2.2.1.1 (Space.of K (OnCircles.mk (fun _ => []) isCode_empty)) = 1 := by
  rw [unit_apply_of, if_pos OnCircles.order_mk_empty]

/-- The value of the unit at the diagram with one chord is `0`. -/
theorem unit_apply_chord :
    (weightBialgebra K).2.2.2.1.1 (Space.of K (OnCircles.mk ![[0, 0]] (by decide))) = 0 := by
  rw [unit_apply_of, if_neg (by decide)]

/-- The unit is a left unit of the product. -/
theorem unit_product (w : (weightBialgebra K).1) :
    (weightBialgebra K).2.1 ((weightBialgebra K).2.2.2.1 ⊗ₜ[K] w) = w :=
  weightProduct_unit_tmul w

/-- The unit is a right unit of the product. -/
theorem product_unit (w : (weightBialgebra K).1) :
    (weightBialgebra K).2.1 (w ⊗ₜ[K] (weightBialgebra K).2.2.2.1) = w :=
  weightProduct_tmul_unit w

/-! ### The coproduct -/

/-- A tensor of framed weight systems is determined by the functional that it gives on the
tensor square of the space of chord diagrams, so that the formula of the source determines the
coproduct. -/
theorem tensor_action_injective :
    Function.Injective (TensorProduct.dualDistrib K (Space K 1) (Space K 1) ∘ₗ
      TensorProduct.map (weightBialgebra K).1.subtype (weightBialgebra K).1.subtype) :=
  weightTensor_injective K

/-- The formula of the source: `(δ w) (x ⊗ y) = w (x · y)`, where a tensor `∑ uᵢ ⊗ vᵢ` of framed
weight systems sends `x ⊗ y` to `∑ uᵢ x * vᵢ y`. -/
theorem coproduct_apply (w : (weightBialgebra K).1) (x y : Space K 1) :
    TensorProduct.dualDistrib K (Space K 1) (Space K 1)
        (TensorProduct.map (weightBialgebra K).1.subtype (weightBialgebra K).1.subtype
          ((weightBialgebra K).2.2.1 w)) (x ⊗ₜ[K] y)
      = w.1 (x * y) :=
  weightTensor_weightCoproduct w x y

/-- The zero default of the coproduct is not taken: for a framed weight system `w` the
functional `x ⊗ y ↦ w (x · y)` is given by a tensor of framed weight systems. -/
theorem coproduct_default_not_taken (w : (weightBialgebra K).1) :
    ∃ t : ↥(weightBialgebra K).1 ⊗[K] ↥(weightBialgebra K).1, ∀ x y : Space K 1,
      TensorProduct.dualDistrib K (Space K 1) (Space K 1)
          (TensorProduct.map (weightBialgebra K).1.subtype (weightBialgebra K).1.subtype t)
          (x ⊗ₜ[K] y)
        = w.1 (x * y) := by
  obtain ⟨t, ht⟩ := dualMap_mul'_mem_range K w
  exact ⟨t, fun x y => LinearMap.congr_fun ht (x ⊗ₜ[K] y)⟩

/-- The coproduct of `w` is the only tensor of framed weight systems that acts as
`x ⊗ y ↦ w (x · y)`. -/
theorem coproduct_unique {w : (weightBialgebra K).1}
    {t : ↥(weightBialgebra K).1 ⊗[K] ↥(weightBialgebra K).1}
    (h : ∀ x y : Space K 1,
      TensorProduct.dualDistrib K (Space K 1) (Space K 1)
          (TensorProduct.map (weightBialgebra K).1.subtype (weightBialgebra K).1.subtype t)
          (x ⊗ₜ[K] y)
        = w.1 (x * y)) :
    (weightBialgebra K).2.2.1 w = t :=
  weightCoproduct_eq h

/-- `δ I_n = ∑ I_p ⊗ I_{n - p}`, for framed weight systems `u p` with the values of `I_p`. -/
theorem coproduct_orderIndicator (n : ℕ) (u : ℕ → (weightBialgebra K).1)
    (hu : ∀ (p : ℕ) (D : OnCircles 1), (u p).1 (Space.of K D) = (orderIndicator K p).1 D) :
    (weightBialgebra K).2.2.1 (u n) = ∑ p ∈ Finset.range (n + 1), u p ⊗ₜ[K] u (n - p) := by
  have e : u = orderWeight K := funext fun p =>
    gradedWeightSystems_ext fun D => (hu p D).trans (orderWeight_apply_of p D).symm
  rw [e]
  exact weightCoproduct_orderWeight n

/-- The unit is group-like: `δ I_0 = I_0 ⊗ I_0`. -/
theorem coproduct_unit :
    (weightBialgebra K).2.2.1 (weightBialgebra K).2.2.2.1
      = (weightBialgebra K).2.2.2.1 ⊗ₜ[K] (weightBialgebra K).2.2.2.1 :=
  weightCoproduct_weightUnit

/-- A framed weight system with the values of `I_1` is primitive:
`δ I_1 = I_0 ⊗ I_1 + I_1 ⊗ I_0`. -/
theorem coproduct_primitive (w : (weightBialgebra K).1)
    (hw : ∀ D : OnCircles 1, w.1 (Space.of K D) = (orderIndicator K 1).1 D) :
    (weightBialgebra K).2.2.1 w
      = (weightBialgebra K).2.2.2.1 ⊗ₜ[K] w + w ⊗ₜ[K] (weightBialgebra K).2.2.2.1 := by
  have e : w = orderWeight K 1 :=
    gradedWeightSystems_ext fun D => (hw D).trans (orderWeight_apply_of 1 D).symm
  rw [e]
  change weightCoproduct K (orderWeight K 1)
    = weightUnit K ⊗ₜ[K] orderWeight K 1 + orderWeight K 1 ⊗ₜ[K] weightUnit K
  rw [weightCoproduct_orderWeight, Finset.sum_range_succ, Finset.sum_range_one,
    weightUnit_eq_orderWeight]

/-- The coproduct is cocommutative. -/
theorem coproduct_cocomm (w : (weightBialgebra K).1) :
    TensorProduct.comm K _ _ ((weightBialgebra K).2.2.1 w) = (weightBialgebra K).2.2.1 w :=
  comm_weightCoproduct w

/-- The coproduct is coassociative. -/
theorem coproduct_coassoc (w : (weightBialgebra K).1) :
    TensorProduct.assoc K _ _ _
        (LinearMap.rTensor _ (weightBialgebra K).2.2.1 ((weightBialgebra K).2.2.1 w))
      = LinearMap.lTensor _ (weightBialgebra K).2.2.1 ((weightBialgebra K).2.2.1 w) :=
  weightCoproduct_coassoc w

/-! ### The counit -/

/-- The counit sends a framed weight system to its value at the chord diagram without
chords. -/
theorem counit_apply (w : (weightBialgebra K).1) :
    (weightBialgebra K).2.2.2.2 w = w.1 (Space.of K (OnCircles.mk (fun _ => []) isCode_empty)) :=
  rfl

/-- The counit of the unit is `1`. -/
theorem counit_unit : (weightBialgebra K).2.2.2.2 (weightBialgebra K).2.2.2.1 = 1 :=
  weightCounit_weightUnit

/-- The counit of a framed weight system with the values of `I_n` is `1` for `n = 0` and `0`
otherwise. -/
theorem counit_orderIndicator (n : ℕ) (w : (weightBialgebra K).1)
    (hw : ∀ D : OnCircles 1, w.1 (Space.of K D) = (orderIndicator K n).1 D) :
    (weightBialgebra K).2.2.2.2 w = if n = 0 then 1 else 0 := by
  rw [counit_apply, hw]
  change (if (OnCircles.mk (fun _ : Fin 1 => []) isCode_empty).order = n then (1 : K) else 0) = _
  rw [OnCircles.order_mk_empty]
  exact if_congr eq_comm rfl rfl

/-- The counit of a product is the product of the counits. -/
theorem counit_product (w₁ w₂ : (weightBialgebra K).1) :
    (weightBialgebra K).2.2.2.2 ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂))
      = (weightBialgebra K).2.2.2.2 w₁ * (weightBialgebra K).2.2.2.2 w₂ :=
  weightCounit_weightProduct_tmul w₁ w₂

/-- The counit law: applying the counit to the first factor of the coproduct of `w` gives
`w`. -/
theorem counit_coproduct (w : (weightBialgebra K).1) :
    TensorProduct.lid K ↥(weightBialgebra K).1
        (LinearMap.rTensor ↥(weightBialgebra K).1 (weightBialgebra K).2.2.2.2
          ((weightBialgebra K).2.2.1 w))
      = w :=
  lid_rTensor_weightCounit_weightCoproduct w

/-! ### The bialgebra -/

/-- The coproduct is multiplicative: `δ (w₁ · w₂) = δ w₁ · δ w₂`, where the product of
`a ⊗ b` and `c ⊗ d` in `W ⊗ W` is `(a · c) ⊗ (b · d)`; the middle factors are exchanged and the
product is applied to each pair. -/
theorem coproduct_product (w₁ w₂ : (weightBialgebra K).1) :
    (weightBialgebra K).2.2.1 ((weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂))
      = TensorProduct.map (weightBialgebra K).2.1 (weightBialgebra K).2.1
          (TensorProduct.tensorTensorTensorComm K _ _ _ _
            ((weightBialgebra K).2.2.1 w₁ ⊗ₜ[K] (weightBialgebra K).2.2.1 w₂)) := by
  have key : ∀ x y : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K),
      x * y = TensorProduct.map (weightProduct K) (weightProduct K)
        (TensorProduct.tensorTensorTensorComm K _ _ _ _ (x ⊗ₜ[K] y)) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => rw [zero_mul, TensorProduct.zero_tmul, LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => rw [mul_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
      | tmul c d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tensorTensorTensorComm_tmul,
          TensorProduct.map_tmul]
        rfl
      | add y₁ y₂ h₁ h₂ =>
        rw [mul_add, TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, h₁, h₂]
    | add x₁ x₂ h₁ h₂ =>
      rw [add_mul, TensorProduct.add_tmul, LinearEquiv.map_add, LinearMap.map_add, h₁, h₂]
  exact (weightCoproduct_mul w₁ w₂).trans (key _ _)

/-- The space and the four structure maps by name: the bialgebra of framed weight systems is
the space of framed weight systems with the product, the coproduct, the unit and the counit. -/
theorem structureMaps :
    weightBialgebra K
      = ⟨gradedWeightSystems K, weightProduct K, weightCoproduct K, weightUnit K,
          weightCounit K⟩ :=
  rfl

/-- Link: the structure maps of the bialgebra of framed weight systems are the multiplication,
the comultiplication, the unit element and the counit of the bialgebra structure of Mathlib on
the space of framed weight systems. -/
theorem eq_bialgebra :
    weightBialgebra K
      = ⟨gradedWeightSystems K, LinearMap.mul' K ↥(gradedWeightSystems K), Coalgebra.comul, 1,
          Coalgebra.counit⟩ :=
  congrArg (Sigma.mk (gradedWeightSystems K))
    (Prod.ext (TensorProduct.ext' fun _ _ => rfl) rfl)

/-- Link: the multiplication of the bialgebra structure of Mathlib on the space of framed weight
systems is the product. -/
theorem bialgebra_mul (w₁ w₂ : gradedWeightSystems K) :
    w₁ * w₂ = (weightBialgebra K).2.1 (w₁ ⊗ₜ[K] w₂) :=
  rfl

/-- Link: the unit element of the bialgebra structure of Mathlib is the unit. -/
theorem bialgebra_one : (1 : gradedWeightSystems K) = (weightBialgebra K).2.2.2.1 :=
  rfl

/-- Link: the comultiplication of the bialgebra structure of Mathlib is the coproduct. -/
theorem bialgebra_comul :
    (Coalgebra.comul : ↥(gradedWeightSystems K) →ₗ[K] _) = (weightBialgebra K).2.2.1 :=
  rfl

/-- Link: the counit of the bialgebra structure of Mathlib is the counit. -/
theorem bialgebra_counit :
    (Coalgebra.counit : ↥(gradedWeightSystems K) →ₗ[K] K) = (weightBialgebra K).2.2.2.2 :=
  rfl

/-- The ground field of the source: over the real numbers, the example of the source with
`a = 3` and `b = 5` gives the value `30`. -/
theorem real_product_example (w₁ w₂ : (weightBialgebra ℝ).1)
    (h₁ : ∀ D : OnCircles 1, w₁.1 (Space.of ℝ D) = if D.order = 1 then 3 else 0)
    (h₂ : ∀ D : OnCircles 1, w₂.1 (Space.of ℝ D) = if D.order = 1 then 5 else 0) :
    ((weightBialgebra ℝ).2.1 (w₁ ⊗ₜ[ℝ] w₂)).1
        (Space.of ℝ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)))
      = 30 := by
  rw [product_example ℝ 3 5 w₁ w₂ h₁ h₂ _ (by decide)]
  norm_num

end WeightBialgebraSanity

end ChordDiagram

end
