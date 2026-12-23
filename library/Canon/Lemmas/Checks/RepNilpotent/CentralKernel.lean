/-
The common kernel of the representations of degree one is central.
-/
import Canon.Lemmas.Checks.RepNilpotent.Coefficients

/-!
# The common kernel of the representations of degree one is central

For a faithful grading of the finite-dimensional representations of a finite group `G`, an element
that acts as the identity on the representations of degree `1` acts by a scalar on every homogeneous
representation, because the tensor product with some representation of the inverse degree has
degree `1`. Every representation is a direct sum of homogeneous ones, and the functions on `G` are a
faithful representation, so such an element is central.

* `Checks.RepNilpotent.kernelSubgroup_le_center`
-/

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Limits

namespace Checks.RepNilpotent

universe w u

variable {k G : Type u} [Field k] [Group G]

/-- The linear map of a morphism of representations commutes with the group. -/
theorem fdRepLin_ρ {V W : FDRep k G} (f : V ⟶ W) (g : G) (v : V) :
    fdRepLin f (V.ρ g v) = W.ρ g (fdRepLin f v) :=
  congrArg (fun t => t.hom.hom v) (f.comm g)

/-- The linear map of a finite sum of morphisms is the sum of the linear maps. -/
theorem fdRepLin_sum {V W : FDRep k G} {J : Type*} (s : Finset J) (f : J → (V ⟶ W)) :
    fdRepLin (∑ j ∈ s, f j) = ∑ j ∈ s, fdRepLin (f j) :=
  map_sum ({ toFun := fdRepLin, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    (V ⟶ W) →+ (V →ₗ[k] W)) f s

variable {Γ : Type w} [Group Γ] (γ : Grading Γ (FDRep k G))

/-- Two elements of the group that act in the same way on all homogeneous representations act in the
same way on all representations. -/
theorem ρ_eq_of_forall_homogeneous {x y : G}
    (h : ∀ (a : Γ) (V : FDRep k G), γ.component a V → V.ρ x = V.ρ y) (V : FDRep k G) :
    V.ρ x = V.ρ y := by
  obtain ⟨n, a, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition V
  have key : ∀ v : V, ∑ i, fdRepLin (b.ι i ≫ e.inv) (fdRepLin (e.hom ≫ b.π i) v) = v := by
    intro v
    have := congrArg (fun f => fdRepLin f v) (Grading.sum_bicone_idem hb e)
    rw [fdRepLin_sum, LinearMap.sum_apply] at this
    exact this
  refine LinearMap.ext fun v => ?_
  rw [← key (V.ρ x v), ← key (V.ρ y v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fdRepLin_ρ (e.hom ≫ b.π i), fdRepLin_ρ (e.hom ≫ b.π i), h _ _ (hY i)]

/-- When the tensor product of two linear maps is the identity and the second space is not zero, the
first map is a scalar. -/
theorem exists_eq_smul_of_map_eq_one {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [Nontrivial W] {A : V →ₗ[k] V} {B : W →ₗ[k] W} (h : TensorProduct.map A B = 1) :
    ∃ c : k, ∀ v, A v = c • v := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : W →ₗ[k] k, ψ w = 1 := by
    obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k w).1 hw)
    exact ⟨(φ w)⁻¹ • φ, inv_mul_cancel₀ hφ⟩
  refine ⟨(ψ (B w))⁻¹, fun v => ?_⟩
  have hv : ψ (B w) • A v = v := by
    have := congrArg (fun l => TensorProduct.rid k V (LinearMap.lTensor V ψ (l (v ⊗ₜ[k] w)))) h
    simpa [hψ] using this
  by_cases h0 : ψ (B w) = 0
  · rw [h0, zero_smul] at hv
    rw [← hv, map_zero, smul_zero]
  · rw [eq_inv_smul_iff₀ h0, hv]

variable [Finite G]

/-- For a faithful grading, an element that acts as the identity on the representations of degree
`1` is central. -/
theorem kernelSubgroup_le_center (hγ : γ.IsFaithful) :
    kernelSubgroup γ ≤ Subgroup.center G := by
  intro n hn
  refine Subgroup.mem_center_iff.2 fun g => ?_
  refine eq_of_functionRep_ρ_eq (k := k) (ρ_eq_of_forall_homogeneous γ (fun a V hV => ?_) _)
  obtain ⟨W, hW, hW0⟩ := hγ a⁻¹
  have : Nontrivial W := Module.finrank_pos_iff.1 (fdRep_finrank_pos W hW0)
  have h₁ : TensorProduct.map (V.ρ n) (W.ρ n) = 1 :=
    hn (V ⊗ W) (mul_inv_cancel a ▸ γ.tensor_mem hV hW)
  obtain ⟨c, hc⟩ := exists_eq_smul_of_map_eq_one h₁
  refine LinearMap.ext fun v => ?_
  rw [map_mul, map_mul]
  change V.ρ g (V.ρ n v) = V.ρ n (V.ρ g v)
  rw [hc, hc, map_smul]

end Checks.RepNilpotent
