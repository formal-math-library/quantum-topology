/-
The trace of a modular category normalised by square roots of the dimensions of its factors.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.FactorNumerics
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Trace
import Canon.Lemmas.TensorCat.SplittingFamily

/-!
# The normalised trace of a modular category

Let `C` be a modular category whose unit object need not be simple and `ν` a choice, for every
factor, of a square root of its global dimension.  The trace of `θ`, read on each factor `s` and
divided by `ν s`, is a non-degenerate trace.  In the anomaly-free case `ν s` may be the Gauss sum.

* `RibbonWeights.exists_trace`: this trace, with values `weight` at the simple objects.
* `RibbonWeights.bubble_twist_div`, `RibbonWeights.bubble_twist`, `RibbonWeights.bubble_unit`: the
  identities of weights behind Modularity, the anomaly and Pivotality.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat
open CategoryTheory.Semisimple

namespace BordismPresentation

namespace RibbonWeights

open FactorScalars

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultifusion k C]

/-- The factor that preserves a class of simple objects. -/
noncomputable def factorOf (i : SimpleClass C) : UnitFactor C :=
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  (UnitFactor.existsUnique_mem_simples (unit_bicone k) i).choose

omit [IsAlgClosed k] in
/-- The factor of a class preserves it. -/
theorem mem_simples_factorOf (i : SimpleClass C) : i ∈ (factorOf k i).simples := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact (UnitFactor.existsUnique_mem_simples (unit_bicone k) i).choose_spec.1

omit [IsAlgClosed k] in
/-- A factor that preserves a class is the factor of the class. -/
theorem eq_factorOf {i : SimpleClass C} {s : UnitFactor C} (h : i ∈ s.simples) :
    s = factorOf k i := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact (UnitFactor.existsUnique_mem_simples (unit_bicone k) i).choose_spec.2 s h

variable [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

omit [IsAlgClosed k] [BraidedCategory C] [RightRigidCategory C] in
/-- A product of simple objects has no morphism to a simple object of another factor. -/
theorem finrank_tensor_eq_zero {i j l : SimpleClass C} (hi : i ∉ (factorOf k l).simples) :
    finrank k (l.out ⟶ i.out ⊗ j.out) = 0 := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : Subsingleton (l.out ⟶ i.out ⊗ j.out) := by
    refine subsingleton_of_forall_eq 0 fun f => ?_
    by_contra hf
    have hl := UnitFactor.nonempty_tensor_iso_of_hom_ne_zero (unit_bicone k) (factorOf k i)
      (mem_simples_factorOf k i) hf
    exact hi ((eq_factorOf k (i := l) (s := factorOf k i) hl) ▸ mem_simples_factorOf k i)
  exact finrank_zero_of_subsingleton

section Weights

variable [Fintype (UnitFactor C)] (ν : UnitFactor C → k)

/-- The sum over the factors of the scalars of an endomorphism of the unit object, each divided
by the value of `ν` at its factor. -/
noncomputable def normalisedScalar : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k where
  toFun f := ∑ s : UnitFactor C, (ν s)⁻¹ * s.scalar k f
  map_add' f g := by
    simp only [scalar_add k, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [scalar_smul k, RingHom.id_apply, Finset.mul_sum, smul_eq_mul, mul_left_comm]

/-- The weight of an object: its normalised dimension. -/
noncomputable def weight (X : C) : k :=
  normalisedScalar k ν (ribbonDim θ X)

/-- The weight of a simple object is its dimension on its factor divided by the value of `ν`. -/
theorem weight_out (i : SimpleClass C) :
    weight k θ ν i.out =
      (ν (factorOf k i))⁻¹ * dimAt k θ (factorOf k i) i.out := by
  refine Finset.sum_eq_single (factorOf k i) (fun s _ hs => ?_)
    (fun h => absurd (Finset.mem_univ _) h)
  have h : dimAt k θ s i.out = 0 :=
    dimAt_eq_zero_of_not_mem k θ s fun h => hs (eq_factorOf k h)
  rw [dimAt] at h
  rw [h, mul_zero]

end Weights

variable (ν : UnitFactor C → k) (hθ : IsRibbon θ)
  (hs : ∀ s : UnitFactor C, ∃ _ : Finite s.simples, (s.sMatrix k θ).Nondegenerate)
  [Fintype (SimpleClass C)] (hν : ∀ s : UnitFactor C, ν s ^ 2 = globalDim k θ s)

include hθ hs hν in
/-- A square root of the dimension of a factor is not zero. -/
theorem normaliser_ne_zero (s : UnitFactor C) : ν s ≠ 0 := fun h =>
  globalDim_ne_zero k θ s hθ (hs s) (by rw [← hν, h, sq, mul_zero])

variable [Fintype (UnitFactor C)]

include hθ hs hν in
/-- The weights of simple objects are not zero. -/
theorem weight_out_ne_zero (i : SimpleClass C) : weight k θ ν i.out ≠ 0 := by
  rw [weight_out]
  exact mul_ne_zero (inv_ne_zero (normaliser_ne_zero k θ ν hθ hs hν _))
    (dimAt_ne_zero k θ _ hθ (hs _) (mem_simples_factorOf k i))

include hθ hs hν in
/-- The normalised trace is a non-degenerate trace. -/
theorem exists_trace :
    ∃ t : LinearTrace k C, ∀ (x : C) (f : x ⟶ x),
      t.tr x f = normalisedScalar k ν (ribbonTrace θ f) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let tr : ∀ x : C, (x ⟶ x) →ₗ[k] k := fun x =>
    { toFun := fun f => normalisedScalar k ν (ribbonTrace θ f)
      map_add' := fun f g => by rw [ribbonTrace_add, map_add]
      map_smul' := fun a f => by rw [ribbonTrace_smul, map_smul, RingHom.id_apply] }
  refine ⟨⟨tr, fun f g => congrArg (normalisedScalar k ν) (ribbonTrace_comm θ f g),
    fun {x y} g hg => ?_⟩, fun x f => rfl⟩
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨DX⟩ := nonempty_decomposition_out k (C := C) x
  obtain ⟨DY⟩ := nonempty_decomposition_out k (C := C) y
  have hfam : ∀ (c d : SimpleClass C) (w : d.out ⟶ c.out),
      (∀ v : c.out ⟶ d.out, tr c.out (v ≫ w) = 0) → w = 0 := by
    intro c d w htr
    by_cases hcd : d = c
    · subst hcd
      obtain ⟨a, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k d.out inferInstance w
      have h := htr (𝟙 _)
      rw [Category.id_comp, map_smul, smul_eq_mul] at h
      rw [(mul_eq_zero.1 h).resolve_right (weight_out_ne_zero k θ ν hθ hs hν d), zero_smul]
    · exact SimpleClass.homOrthogonal_out.eq_zero hcd w
  have hblock : ∀ a b, DY.ι b ≫ g ≫ DX.π a = 0 := fun a b => hfam _ _ _ fun v => by
    refine Eq.trans ?_ (hg (DX.π a ≫ v ≫ DY.ι b))
    refine congrArg (normalisedScalar k ν) ?_
    rw [Category.assoc, Category.assoc, ribbonTrace_comm θ (DX.π a)]
    simp only [Category.assoc]
  calc g = (∑ b, DY.π b ≫ DY.ι b) ≫ g ≫ ∑ a, DX.π a ≫ DX.ι a := by
        rw [DX.total, DY.total, Category.comp_id, Category.id_comp]
    _ = ∑ a, ∑ b, DY.π b ≫ (DY.ι b ≫ g ≫ DX.π a) ≫ DX.ι a := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 0 := by simp [hblock]

/-- The sum of weights of a bubble with scalars `a`, `b` on its two sides, at a simple object. -/
noncomputable def bubbleSum (a b : SimpleClass C → k) (l : SimpleClass C) : k :=
  ∑ i : SimpleClass C, ∑ j : SimpleClass C,
    weight k θ ν i.out * weight k θ ν j.out * (a i * b j) *
      (finrank k (i.out ⊗ j.out ⟶ l.out) : k)

/-- A bubble may be read from either side. -/
theorem bubbleSum_comm (a b : SimpleClass C → k) (l : SimpleClass C) :
    bubbleSum k θ ν a b l = bubbleSum k θ ν b a l := by
  rw [bubbleSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(Linear.homCongr k (β_ j.out i.out) (Iso.refl l.out)).finrank_eq]
  ring

/-- A bubble sum only sees the factor of its simple object. -/
theorem bubbleSum_eq (a b : SimpleClass C → k) (l : SimpleClass C) :
    bubbleSum k θ ν a b l = (ν (factorOf k l))⁻¹ ^ 2 *
      ∑ i : SimpleClass C, ∑ j : SimpleClass C,
        dimAt k θ (factorOf k l) i.out * dimAt k θ (factorOf k l) j.out * (a i * b j) *
          (finrank k (i.out ⊗ j.out ⟶ l.out) : k) := by
  rw [bubbleSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finrank_hom_comm_multifusion k (i.out ⊗ j.out) l.out]
  by_cases hi : i ∈ (factorOf k l).simples
  swap
  · rw [finrank_tensor_eq_zero k hi, Nat.cast_zero, mul_zero, mul_zero, mul_zero]
  by_cases hj : j ∈ (factorOf k l).simples
  swap
  · rw [finrank_hom_tensor_comm k, finrank_tensor_eq_zero k hj, Nat.cast_zero, mul_zero,
      mul_zero, mul_zero]
  rw [weight_out, weight_out, ← eq_factorOf k hi, ← eq_factorOf k hj]
  ring

omit [Fintype (UnitFactor C)] in
include hθ in
/-- The multiplicity of a simple object in the unit object. -/
theorem finrank_unit_out [DecidableEq (SimpleClass C)] (l : SimpleClass C) :
    (finrank k (l.out ⟶ 𝟙_ C) : k) = if l = unitClass (factorOf k l) then 1 else 0 := by
  split_ifs with hl
  · conv_lhs => rw [hl]
    exact (dimAt_unitClass k θ _ hθ).2
  · by_contra h
    obtain ⟨s', rfl⟩ := exists_eq_unitClass k (w := l) fun h0 => h (by rw [h0, Nat.cast_zero])
    exact hl (congrArg unitClass (eq_factorOf k (unitClass_mem_simples k s')))

include hθ hs hν in
/-- The identity behind Modularity: the bubble of a twist and an inverse twist is the
multiplicity of the unit object. -/
theorem bubble_twist_div (l : SimpleClass C) :
    bubbleSum k θ ν (fun i => twistScalar k θ i.out) (fun j => (twistScalar k θ j.out)⁻¹) l =
      (finrank k (l.out ⟶ 𝟙_ C) : k) := by
  classical
  rw [bubbleSum_eq, sum_twist_div_bubble k θ _ hθ (hs _), finrank_unit_out k θ hθ l, ← hν]
  split_ifs
  · rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (normaliser_ne_zero k θ ν hθ hs hν _))]
  · rw [mul_zero]

include hθ hs hν in
/-- The identity behind the anomaly: on a factor the bubble of a twist is the positive Gauss sum
divided by the value of `ν`. -/
theorem bubble_twist (s : UnitFactor C) :
    bubbleSum k θ ν (fun i => twistScalar k θ i.out) (fun _ => 1) (unitClass s) =
      s.gaussSum k θ 1 / ν s * weight k θ ν (unitClass s).out := by
  rw [bubbleSum_eq, weight_out, ← eq_factorOf k (unitClass_mem_simples k s),
    (dimAt_unitClass k θ s hθ).1]
  simp only [mul_one]
  rw [sum_twist_bubble k θ s hθ]
  field_simp [normaliser_ne_zero k θ ν hθ hs hν s]

omit [Fintype (UnitFactor C)] [BraidedCategory C] [RightRigidCategory C] in
/-- Morphisms out of a product with a fixed simple object are counted on the summands of the
first factor. -/
theorem sum_finrank_unit_tensor (j l : SimpleClass C) :
    ∑ i : SimpleClass C, finrank k (i.out ⟶ 𝟙_ C) * finrank k (i.out ⊗ j.out ⟶ l.out) =
      finrank k (j.out ⟶ l.out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [← (Linear.homCongr k (λ_ j.out) (Iso.refl l.out)).finrank_eq]
  exact (finrank_map_hom_eq_sum k (tensorRight j.out) (𝟙_ C) l.out).symm

/-- The identity behind Pivotality: the bubble of the multiplicities of the unit object is the
weight. -/
theorem bubble_unit (a : SimpleClass C → k)
    (ha : ∀ i, weight k θ ν i.out * a i = (finrank k (i.out ⟶ 𝟙_ C) : k)) (l : SimpleClass C) :
    bubbleSum k θ ν a (fun _ => 1) l = weight k θ ν l.out := by
  classical
  have := IsLocallyFinite.hasKernels k C
  calc bubbleSum k θ ν a (fun _ => 1) l
      = ∑ j : SimpleClass C, weight k θ ν j.out * ((∑ i : SimpleClass C,
          finrank k (i.out ⟶ 𝟙_ C) * finrank k (i.out ⊗ j.out ⟶ l.out) : ℕ) : k) := by
        rw [bubbleSum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_mul, ← ha i]
        ring
    _ = _ := by
        rw [Finset.sum_eq_single l (fun j _ hj => ?_) (by simp), sum_finrank_unit_tensor k]
        · rw [(bijective_algebraMap_end_iff_finrank _).1
            (IsLocallyFinite.bijective_algebraMap_end k l.out), Nat.cast_one, mul_one]
        · rw [sum_finrank_unit_tensor k]
          have : Subsingleton (j.out ⟶ l.out) :=
            subsingleton_of_forall_eq 0 fun f => SimpleClass.homOrthogonal_out.eq_zero hj f
          rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end RibbonWeights

end BordismPresentation
