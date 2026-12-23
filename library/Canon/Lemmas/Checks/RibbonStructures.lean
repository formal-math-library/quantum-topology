/-
The two examples that follow the definition of a ribbon structure in the source.
-/
import Canon.Hopf.FDRep.RibbonTwist
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.Hopf.GroupDoubleFDRep
import Canon.Lemmas.QuantumSl2.RibbonGeneric
import Canon.Lemmas.QuantumSl2.Semisimple
import Canon.Lemmas.QuantumSl2.TwistWeyl

/-!
# Twists and ribbon structures: the double of a finite group and quantum `sl₂`

Etingof, Gelaki, Nikshych and Ostrik define a twist by `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`
and a ribbon structure by `(θ_X)^* = θ_{X^*}` (Definition 8.10.1), and give two examples
(Example 8.10.2).  Both are proved here for `TensorCat.IsTwist` and `TensorCat.IsRibbon`, and both
fix the direction of the double braiding in the definition.

* `Checks.Ribbon.exists_isRibbon_groupDouble`: for a finite group `G` the representations of its
  quantum double have a ribbon structure `θ`, the inverse of the Drinfeld morphism `u_X : X ⟶ X^**`.
* `Checks.Ribbon.not_isTwist_symm_groupDouble`: when some element of `G` has order at least three,
  no inverse of a twist of this category is a twist.
* `Checks.Ribbon.exists_isRibbon_sl₂`: the modules of type I of quantum `sl₂` have a ribbon
  structure that acts on the simple module of highest weight `N` by `q ^ (N (N + 2) / 2)`.

The book prints `θ = u` and `q ^ (-N (N + 1) / 2)`.  By its formula (8.31) the Drinfeld morphism
satisfies the balancing axiom with the inverse double braiding, so the ribbon structure is `u⁻¹`;
and by its Exercise 8.9.6 the exponent of `u` is `-N (N + 2) / 2`.
-/

namespace Checks.Ribbon

open CategoryTheory MonoidalCategory TensorProduct Hopf DrinfeldDouble

universe u

section GroupDouble

variable (k G : Type u) [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- **The double of a finite group.**  The finite-dimensional representations of the quantum double
of a finite group, braided by its R-matrix, have a ribbon structure `θ` with `u_M ∘ θ_M` the
canonical map from `M` to its double dual, where `u` is the Drinfeld morphism: `θ` is the inverse of
the Drinfeld element. -/
theorem exists_isRibbon_groupDouble :
    letI := FDRep.ribbonBraiding (isRibbonElement_drinfeldElement_rMatrix_group k G)
    ∃ θ : 𝟭 (Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G))) ≅ 𝟭 _, TensorCat.IsRibbon θ ∧
      ∀ M, (θ.hom.app M ≫ TensorCat.drinfeldMorphism M).1 = Module.Dual.eval k M.V := by
  have hv := isRibbonElement_drinfeldElement_rMatrix_group k G
  let _ := FDRep.ribbonBraiding hv
  refine ⟨(FDRep.ribbonTwist hv).1, (FDRep.ribbonTwist hv).2, fun M => ?_⟩
  rw [FDRep.comp_val, FDRep.drinfeldMorphism_val_of_braiding (rMatrix k (MonoidAlgebra k G)) M rfl]
  change Module.Dual.eval k M.V ∘ₗ (M.ρ _ * M.ρ (Ring.inverse _)) = _
  rw [← map_mul, Ring.mul_inverse_cancel _ hv.isUnit_ribbon, map_one]
  rfl

variable {k G}

/-- The product `(δ_a ⊗ b) (δ_c ⊗ d)` in the double of a finite group. -/
theorem inl_mul_inr_mul_group (a b c d : G) :
    inl k (MonoidAlgebra k G) (groupForm k G a) *
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single b 1) *
      (inl k (MonoidAlgebra k G) (groupForm k G c) *
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single d 1)) =
      if a = b * c * b⁻¹ then
        inl k (MonoidAlgebra k G) (groupForm k G a) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single (b * d) 1)
      else 0 := by
  rw [mul_assoc, ← mul_assoc (inr k _ _), inr_single_mul_inl_groupForm, mul_assoc, ← mul_assoc,
    inl_mul_inl, mul_groupForm, inr_mul_inr, MonoidAlgebra.single_mul_single, one_mul,
    groupForm_single]
  split_ifs with h h' h'
  · rw [one_smul, h']
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · rw [zero_smul, map_zero, zero_mul]

/-- The coefficient of `δ_a ⊗ 1` in the unit of the double of a finite group is `1`. -/
theorem groupCoeff_one (a : G) :
    groupCoeff k G a 1 (1 : DrinfeldDouble k (MonoidAlgebra k G)) = 1 := by
  have h : (1 : DrinfeldDouble k (MonoidAlgebra k G)) =
      ∑ g : G, inl k (MonoidAlgebra k G) (groupForm k G g) *
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single 1 1) := by
    rw [← Finset.sum_mul, ← map_sum, sum_groupForm, inl_one, one_mul, ← MonoidAlgebra.one_def,
      inr_one]
  rw [h, map_sum]
  simp [groupCoeff_inl_mul_inr]

/-- In the double of a finite group with an element of order at least three the monodromy `R₂₁ R`
is not an involution. -/
theorem monodromy_mul_self_ne_one_group {g : G} (hg : g * g ≠ 1) :
    (TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) * rMatrix k (MonoidAlgebra k G)) *
      (TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) * rMatrix k (MonoidAlgebra k G)) ≠
      1 := by
  intro h
  have h' := congrArg (LinearMap.mul' k k ∘ₗ
    TensorProduct.map (groupCoeff k G g 1) (groupCoeff k G 1 1)) h
  rw [comm_rMatrix_mul_rMatrix_group, Finset.sum_mul_sum] at h'
  simp_rw [Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul, inl_mul_inr_mul_group] at h'
  rw [Algebra.TensorProduct.one_def] at h'
  simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    groupCoeff_one] at h'
  rw [Finset.sum_eq_zero] at h'
  · simp at h'
  · refine fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun d _ => ?_
    split_ifs with h1
    · rw [groupCoeff_inl_mul_inr, groupCoeff_inl_mul_inr]
      by_contra hne
      have ha : g = a := by by_contra e; simp [e] at hne
      have hc : c = 1 := by
        by_contra e
        have e' : ¬ 1 = a * c * a⁻¹ := fun e' => e (conj_eq_one_iff.1 e'.symm)
        simp [e'] at hne
      have hab : a * b = 1 := by by_contra e; simp [e] at hne
      subst hc ha
      rw [one_mul, inv_one, mul_one] at h1
      exact hg (by rwa [← h1] at hab)
    all_goals simp

/-- **The direction of the double braiding matters.**  When a finite group has an element of order
at least three, the inverse of a twist of the representations of its double is not a twist; in
particular the Drinfeld element itself does not give one. -/
theorem not_isTwist_symm_groupDouble {g : G} (hg : g * g ≠ 1) :
    letI := FDRep.ribbonBraiding (isRibbonElement_drinfeldElement_rMatrix_group k G)
    ∀ θ : 𝟭 (Hopf.FDRep k (DrinfeldDouble k (MonoidAlgebra k G))) ≅ 𝟭 _,
      TensorCat.IsTwist θ → ¬ TensorCat.IsTwist θ.symm := by
  have hv := isRibbonElement_drinfeldElement_rMatrix_group k G
  let _ := FDRep.ribbonBraiding hv
  intro θ hθ hθ'
  let M := Hopf.FDRep.regular k (DrinfeldDouble k (MonoidAlgebra k G))
  have h1 : (β_ M M).hom ≫ (β_ M M).hom =
      θ.hom.app (M ⊗ M) ≫ (θ.inv.app M ⊗ₘ θ.inv.app M) := by
    rw [hθ M M]
    simp [tensorHom_comp_tensorHom]
  have h2 : (β_ M M).hom ≫ (β_ M M).hom =
      θ.inv.app (M ⊗ M) ≫ (θ.hom.app M ⊗ₘ θ.hom.app M) := by
    have h := hθ' M M
    rw [Iso.symm_hom] at h
    rw [h]
    simp [tensorHom_comp_tensorHom]
  have h3 : ((β_ M M).hom ≫ (β_ M M).hom) ≫ (β_ M M).hom ≫ (β_ M M).hom = 𝟙 (M ⊗ M) := by
    have h := θ.inv.naturality (θ.inv.app M ⊗ₘ θ.inv.app M)
    simp only [Functor.id_map] at h
    nth_rw 1 [h1]
    rw [h2, Category.assoc, reassoc_of% h]
    simp [tensorHom_comp_tensorHom]
  refine monodromy_mul_self_ne_one_group (k := k) hg (FDRep.extTensorRep_regular_injective ?_)
  have h4 := congrArg Subtype.val h3
  rw [map_mul, map_one, ← braidMap_comp_braidMap]
  exact h4

end GroupDouble

section QuantumSl₂

open QuantumSl2

variable {k : Type u} [Field k] {s : kˣ}

/-- When `s` is not a root of unity, every weight module of quantum `sl₂` at `q = s ^ 2` belongs to
the category generated by the fundamental module. -/
theorem isFundamentalSummand_of_not_isRoot (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (X : WeightModuleB (s ^ 2)) : IsFundamentalSummand (s ^ 2) X :=
  isFundamentalSummand_of_generic (qInt_ne_zero_of_not_isRoot fun n hn h => hs (2 * n) (by omega)
    (by rwa [zpow_mul])) X

/-- **Quantum `sl₂`.**  When `q = s ^ 2` is not a root of unity, the category of the
finite-dimensional modules of type I of quantum `sl₂`, braided by the R-matrix, has a ribbon
structure that acts on the simple module of highest weight `N` by `q ^ (N (N + 2) / 2)`. -/
theorem exists_isRibbon_sl₂ (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) :
    ∃ θ : 𝟭 (FundamentalCat (s ^ 2)) ≅ 𝟭 _, TensorCat.IsRibbon θ ∧
      ∀ N : ℕ, θ.hom.app ⟨weylModule (s ^ 2) N, isFundamentalSummand_of_not_isRoot hs _⟩ =
        (s : k) ^ (N * (N + 2)) • 𝟙 _ :=
  ⟨FundamentalCat.twist s, FundamentalCat.isRibbon_twist s,
    fun _ => FundamentalCat.twist_hom_app_weylModule s _⟩

end QuantumSl₂

end Checks.Ribbon
