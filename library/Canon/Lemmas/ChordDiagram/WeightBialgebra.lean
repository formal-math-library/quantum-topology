/-
The structure maps of the bialgebra of framed weight systems: the zero defaults are not taken.
-/
import Canon.ChordDiagram.WeightBialgebra
import Canon.Lemmas.ChordDiagram.DegreeGE

/-!
# The structure maps of the bialgebra of framed weight systems

The definitions of `Canon.ChordDiagram.WeightBialgebra` ask for no proofs. This file supplies
them.

* `ChordDiagram.mem_gradedWeightSystems_iff`: a functional is a framed weight system when it
  vanishes on the parts of all degrees from some degree on.
* `ChordDiagram.weightTensor_injective`: a tensor of framed weight systems is determined by the
  functional that it gives on the tensor square of the space of chord diagrams.
* `ChordDiagram.weightProduct_apply`: the value of the product of framed weight systems.
* `ChordDiagram.weightTensor_weightCoproduct`: the coproduct of a framed weight system `w` acts
  as `D₁ ⊗ D₂ ↦ w (D₁ * D₂)`; `ChordDiagram.weightCoproduct_eq` says that this determines it.

The existence of the coproduct rests on the finiteness of the set of chord diagrams of a given
order: the part `ChordDiagram.Space.degreeGE K 1 N` of degrees at least `N` is an ideal of finite
codimension.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable (K : Type*) [Field K]

/-! ### Framed weight systems -/

variable {K} in
/-- A linear functional on the space of chord diagrams is a framed weight system exactly when it
vanishes on the parts of all degrees from some degree on. -/
theorem mem_gradedWeightSystems_iff {w : Module.Dual K (Space K 1)} :
    w ∈ gradedWeightSystems K ↔ ∃ N, ∀ n, N ≤ n → ∀ x ∈ Space.degree K 1 n, w x = 0 := by
  constructor
  · intro (h : {n : ℕ | ∃ x ∈ Space.degree K 1 n, w x ≠ 0}.Finite)
    obtain ⟨M, hM⟩ := h.bddAbove
    refine ⟨M + 1, fun n hn x hx => not_not.mp fun hne => ?_⟩
    have h1 : n ≤ M := hM ⟨x, hx, hne⟩
    omega
  · rintro ⟨N, hN⟩
    refine (Set.finite_lt_nat N).subset ?_
    rintro n ⟨x, hx, hne⟩
    exact not_le.mp fun hn => hne (hN n hn x hx)

variable {K} in
/-- A linear functional on the space of chord diagrams is a framed weight system exactly when it
vanishes on the part of degree at least `N` for some `N`. -/
theorem mem_gradedWeightSystems_iff_exists_mem_dualAnnihilator
    {w : Module.Dual K (Space K 1)} :
    w ∈ gradedWeightSystems K ↔ ∃ N, w ∈ (Space.degreeGE K 1 N).dualAnnihilator := by
  rw [mem_gradedWeightSystems_iff]
  exact exists_congr fun N => Space.mem_dualAnnihilator_degreeGE.symm

/-- The functionals that vanish on the part of degree at least `N` are framed weight systems. -/
theorem dualAnnihilator_degreeGE_le (N : ℕ) :
    (Space.degreeGE K 1 N).dualAnnihilator ≤ gradedWeightSystems K := fun _ hw =>
  mem_gradedWeightSystems_iff_exists_mem_dualAnnihilator.mpr ⟨N, hw⟩

/-! ### Tensors of framed weight systems -/

variable {K} in
/-- The tensor `w₁ ⊗ w₂` of two framed weight systems sends `x ⊗ y` to `w₁ x * w₂ y`. -/
theorem weightTensor_tmul (w₁ w₂ : gradedWeightSystems K) (x y : Space K 1) :
    weightTensor K (w₁ ⊗ₜ[K] w₂) (x ⊗ₜ[K] y) = w₁.1 x * w₂.1 y :=
  rfl

/-- A tensor of framed weight systems is determined by the functional that it gives on the
tensor square of the space of chord diagrams. -/
theorem weightTensor_injective : Function.Injective (weightTensor K) :=
  TensorProduct.dualDistrib_map_subtype_injective (gradedWeightSystems K) (gradedWeightSystems K)

/-! ### The product -/

/-- The transpose of the coproduct of chord diagrams sends the functional of a tensor of framed
weight systems to a framed weight system: the coproduct respects the grading. -/
theorem dualMap_comul_weightTensor_mem
    (t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K)) :
    (comul K 1).dualMap (weightTensor K t) ∈ gradedWeightSystems K := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add a b ha hb =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ ha hb
  | tmul w₁ w₂ =>
    obtain ⟨N₁, h₁⟩ := mem_gradedWeightSystems_iff.mp w₁.2
    obtain ⟨N₂, h₂⟩ := mem_gradedWeightSystems_iff.mp w₂.2
    refine mem_gradedWeightSystems_iff.mpr ⟨N₁ + N₂, fun n hn x hx => ?_⟩
    rw [LinearMap.dualMap_apply]
    have hle : (⨆ p : Fin (n + 1), LinearMap.range
        (TensorProduct.map (Space.degree K 1 p).subtype (Space.degree K 1 (n - p)).subtype))
          ≤ LinearMap.ker (weightTensor K (w₁ ⊗ₜ[K] w₂)) := by
      refine iSup_le fun p => ?_
      rintro _ ⟨s, rfl⟩
      rw [LinearMap.mem_ker]
      induction s using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | tmul a b =>
        rw [TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply,
          weightTensor_tmul]
        by_cases hp : N₁ ≤ (p : ℕ)
        · rw [h₁ p hp a.1 a.2, zero_mul]
        · rw [h₂ (n - p) (by omega) b.1 b.2, mul_zero]
    exact LinearMap.mem_ker.mp (hle (comul_mem_iSup_range_map K hx))

variable {K} in
/-- The product of framed weight systems is the transpose of the coproduct of chord diagrams:
the value of the product at `x` is the value of the tensor at the coproduct of `x`. -/
theorem weightProduct_apply (t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K))
    (x : Space K 1) : (weightProduct K t).1 x = weightTensor K t (comul K 1 x) :=
  LinearMap.congr_fun
    (LinearMap.coe_codRestrictOrZero_apply (dualMap_comul_weightTensor_mem K) t) x

/-! ### The coproduct -/

variable {K} in
/-- For a framed weight system `w`, the functional `x ⊗ y ↦ w (x * y)` is given by a tensor of
framed weight systems. -/
theorem exists_weightTensor_eq (w : gradedWeightSystems K) :
    ∃ t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K),
      ∀ x y : Space K 1, weightTensor K t (x ⊗ₜ[K] y) = w.1 (x * y) := by
  obtain ⟨N, hN⟩ := mem_gradedWeightSystems_iff_exists_mem_dualAnnihilator.mp w.2
  have hN' := (Submodule.mem_dualAnnihilator _).mp hN
  obtain ⟨t₀, ht₀⟩ := TensorProduct.exists_dualDistrib_eq (Space.degreeGE K 1 N)
    (Space.degreeGE K 1 N) ((LinearMap.mul K (Space K 1)).compr₂ w.1)
    (fun x hx => LinearMap.ext fun y => hN' _ (Space.mul_mem_degreeGE hx y))
    (fun x y hy => hN' _ (by
      change x * y ∈ Space.degreeGE K 1 N
      rw [mul_comm]
      exact Space.mul_mem_degreeGE hy x))
  refine ⟨TensorProduct.map (Submodule.inclusion (dualAnnihilator_degreeGE_le K N))
    (Submodule.inclusion (dualAnnihilator_degreeGE_le K N)) t₀, fun x y => ?_⟩
  have h1 : weightTensor K (TensorProduct.map
      (Submodule.inclusion (dualAnnihilator_degreeGE_le K N))
      (Submodule.inclusion (dualAnnihilator_degreeGE_le K N)) t₀)
        = TensorProduct.dualDistrib K (Space K 1) (Space K 1)
          (TensorProduct.map (Space.degreeGE K 1 N).dualAnnihilator.subtype
            (Space.degreeGE K 1 N).dualAnnihilator.subtype t₀) := by
    unfold weightTensor
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
      ← TensorProduct.map_comp, Submodule.subtype_comp_inclusion]
  rw [h1, ht₀]
  rfl

/-- The functional `x ⊗ y ↦ w (x * y)` of a framed weight system `w` is in the range of the
action of the tensors of framed weight systems. -/
theorem dualMap_mul'_mem_range (w : gradedWeightSystems K) :
    ((LinearMap.mul' K (Space K 1)).dualMap ∘ₗ (gradedWeightSystems K).subtype) w
      ∈ LinearMap.range (weightTensor K) := by
  obtain ⟨t, ht⟩ := exists_weightTensor_eq w
  exact ⟨t, TensorProduct.ext' fun x y => ht x y⟩

variable {K} in
/-- The coproduct of a framed weight system `w` acts on `x ⊗ y` as `w (x * y)`. -/
theorem weightTensor_weightCoproduct (w : gradedWeightSystems K) (x y : Space K 1) :
    weightTensor K (weightCoproduct K w) (x ⊗ₜ[K] y) = w.1 (x * y) :=
  LinearMap.congr_fun (LinearMap.apply_factorOrZero (weightTensor_injective K)
    (dualMap_mul'_mem_range K) w) (x ⊗ₜ[K] y)

variable {K} in
/-- The coproduct of a framed weight system `w` is the only tensor of framed weight systems that
acts on `x ⊗ y` as `w (x * y)`. -/
theorem weightCoproduct_eq {w : gradedWeightSystems K}
    {t : ↥(gradedWeightSystems K) ⊗[K] ↥(gradedWeightSystems K)}
    (h : ∀ x y : Space K 1, weightTensor K t (x ⊗ₜ[K] y) = w.1 (x * y)) :
    weightCoproduct K w = t :=
  weightTensor_injective K (TensorProduct.ext' fun x y =>
    (weightTensor_weightCoproduct w x y).trans (h x y).symm)

end ChordDiagram

end
