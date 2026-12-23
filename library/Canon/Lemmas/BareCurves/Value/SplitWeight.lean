/-
Weights of solutions of a product of perturbations.
-/
import Canon.Lemmas.BareCurves.Value.SignLocal
import Canon.Lemmas.BareCurves.Value.SplitFamily
import Canon.Lemmas.BareCurves.Value.SumSign
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# Weights for products of perturbations

## Main result

* `BareCurves.hasWeight_splitFamily`: the weight of a solution of a product of perturbations is the
  product of the weights of its parts.
-/

open Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- The product of the sums over two finite sets. -/
theorem finsum_mul_finsum {α β γ : Type*} [Finite α] [Finite β] (e : α × β ≃ γ) {p : γ → Prop}
    {p₁ : α → Prop} {p₂ : β → Prop} (h : ∀ c, p c ↔ p₁ (e.symm c).1 ∧ p₂ (e.symm c).2) (f : α → ℤ)
    (g : β → ℤ) : ∑ᶠ (c) (_ : p c), f (e.symm c).1 * g (e.symm c).2 =
      (∑ᶠ (a) (_ : p₁ a), f a) * ∑ᶠ (b) (_ : p₂ b), g b := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofEquiv _ e
  simp only [finsum_eq_if, finsum_eq_sum_of_fintype, h, Finset.sum_mul_sum]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [e.symm_apply_apply, ite_and]
  split_ifs <;> simp

/-- **The weight** of a solution of a product of perturbations is the product of the weights of its
parts. -/
theorem hasWeight_splitFamily (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {U : Set X}
    (hU : IsClopen U) {Λ₁ Λ₂ : StaticFamily σ J (range i)} {u : BareMap (range i)} {w₁ w₂ : ℚ}
    (h₁ : HasWeight closes Λ₁ () (partIn u hU) w₁)
    (h₂ : HasWeight closes Λ₂ () (partIn u hU.compl) w₂) :
    HasWeight closes (splitFamily hJ hσ hU Λ₁ Λ₂) () u (w₁ * w₂) := by
  classical
  obtain ⟨J₁, ε₁, h3, ⟨k₁, hk₁⟩, h4, rfl⟩ := h₁
  obtain ⟨J₂, ε₂, h5, ⟨k₂, hk₂⟩, h6, rfl⟩ := h₂
  refine ⟨_, fun k => ε₁ (finProdFinEquiv.symm k).1 * ε₂ (finProdFinEquiv.symm k).2,
    isFrozenNear_splitFamily h3 h5,
    ⟨finProdFinEquiv (k₁, k₂), (isHolomorphic_splitFamily_iff _).2 ?_⟩, fun k hk => ?_, ?_⟩
  · have h7 := finProdFinEquiv.symm_apply_apply (k₁, k₂)
    exact ⟨(congrArg (fun z : Fin Λ₁.number × Fin Λ₂.number => (partIn u hU).IsHolomorphic
      (Λ₁.branch () (partIn u hU) z.1)) h7).mpr hk₁,
      (congrArg (fun z : Fin Λ₁.number × Fin Λ₂.number => (partIn u hU.compl).IsHolomorphic
        (Λ₂.branch () (partIn u hU.compl) z.2)) h7).mpr hk₂⟩
  · obtain ⟨e, he, hue⟩ := isIsomorphic_sum_partIn u hU
    rw [← hue]
    rw [isHolomorphic_splitFamily_iff] at hk
    refine HasSignFor.comp (HasSignFor.sumElim ((h4 _ hk.1).congr ?_) ((h6 _ hk.2).congr ?_)) he
    · filter_upwards [(hU.isOpen.mem_nhdsSet).2 (range_subset_iff.2 fun p : (partIn u hU).carrier =>
        p.2)] with x hx
      exact piecewise_eq_of_mem _ _ _ hx
    · filter_upwards [(hU.compl.isOpen.mem_nhdsSet).2 (range_subset_iff.2
        fun p : (partIn u hU.compl).carrier => p.2)] with x hx
      exact piecewise_eq_of_notMem _ _ _ hx
  · have h7 := finsum_mul_finsum (finProdFinEquiv (m := Λ₁.number) (n := Λ₂.number))
      (p := fun k => u.IsHolomorphic ((splitFamily hJ hσ hU Λ₁ Λ₂).branch () u k))
      (p₁ := fun k => (partIn u hU).IsHolomorphic (Λ₁.branch () (partIn u hU) k))
      (p₂ := fun k => (partIn u hU.compl).IsHolomorphic (Λ₂.branch () (partIn u hU.compl) k))
      (fun k => isHolomorphic_splitFamily_iff k) (fun k => (ε₁ k : ℤ)) fun k => (ε₂ k : ℤ)
    rw [div_mul_div_comm, ← Int.cast_mul, ← h7, ← Nat.cast_mul]
    simp only [Units.val_mul]
    rfl

end BareCurves
