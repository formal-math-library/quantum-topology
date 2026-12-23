/-
Two-dimensional representations: a criterion for simplicity, and elements that do not act by
a scalar.
-/
import Canon.Lemmas.CategoryTheory.RepSeries.TrivialAction

/-!
# Simple representations of dimension two

A finite-dimensional representation `X` of dimension two in which no non-zero vector is an
eigenvector of every group element is simple (`simple_of_finrank_eq_two`): a proper non-zero
subrepresentation would be a line spanned by such a vector.

A group element that acts as the identity on `X ⊗ Xᘁ` acts on `X` by a scalar
(`exists_smul_ρ_eq_of_tensor_rightDual_ρ_eq_id`).

This file supplies facts about representations for the tests
of the upper central series of a tensor category.
-/

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.RepSeries

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k : Type} [Field k] {G : Type} [Group G]

/-- If `A ⊗ B` is the identity of `V ⊗ W` and `W` has a non-zero vector, then `A` is
invertible by a scalar: `c • A x = x` for some `c` and all `x`. -/
theorem exists_smul_eq_of_map_eq_id {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (A : V →ₗ[k] V) (B : W →ₗ[k] W)
    (hAB : TensorProduct.map A B = LinearMap.id) (w : W) (hw : w ≠ 0) :
    ∃ c : k, ∀ x, c • A x = x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k W, φ w ≠ 0 := by
    by_contra! h
    exact hw ((Module.forall_dual_apply_eq_zero_iff k w).1 h)
  refine ⟨(φ w)⁻¹ * φ (B w), fun x => ?_⟩
  have h := congrArg ((TensorProduct.rid k V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ)
    (LinearMap.congr_fun hAB (x ⊗ₜ w))
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul] at h
  rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hφ, one_smul]

/-- A group element that acts as the identity on `X ⊗ Xᘁ` acts on `X` by a scalar. -/
theorem exists_smul_ρ_eq_of_tensor_rightDual_ρ_eq_id (X : Action (FGModuleCat k) G) (g : G)
    (h : (X ⊗ Xᘁ).ρ g = 𝟙 _) : ∃ c : k, ∀ x, c • (X.ρ g).hom.hom x = x := by
  by_cases hs : Subsingleton X.V.obj
  · exact ⟨1, fun x => Subsingleton.elim _ _⟩
  rw [not_subsingleton_iff_nontrivial] at hs
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X.V.obj)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k X.V.obj, φ x₀ ≠ 0 := by
    by_contra! h'
    exact hx₀ ((Module.forall_dual_apply_eq_zero_iff k x₀).1 h')
  have hT : TensorProduct.map (X.ρ g).hom.hom (Xᘁ.ρ g).hom.hom = LinearMap.id := by
    rw [Action.tensor_ρ] at h
    exact congrArg (fun f => f.hom.hom) h
  exact exists_smul_eq_of_map_eq_id _ _ hT (φ : (Xᘁ).V.obj) (fun h0 => hφ (by
    rw [show φ = 0 from h0]; rfl))

/-- A bijective morphism of finite-dimensional vector spaces is an isomorphism. -/
theorem isIso_of_bijective_fg {Y X : FGModuleCat.{0} k} (f : Y ⟶ X)
    (h : Function.Bijective f.hom.hom) : IsIso f := by
  have e : f = (LinearEquiv.ofBijective f.hom.hom h).toFGModuleCatIso.hom := rfl
  rw [e]
  infer_instance

/-- A monomorphism of finite-dimensional vector spaces is injective. -/
theorem injective_of_mono_fg {Y X : FGModuleCat.{0} k} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat k) (ModuleCat k)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- A representation of dimension two in which no non-zero vector is an eigenvector of every
group element is simple: a subrepresentation of dimension one would be spanned by such a
vector. -/
theorem simple_of_finrank_eq_two (X : Action (FGModuleCat.{0} k) G)
    (h2 : Module.finrank k X.V.obj = 2)
    (hX : ∀ v : X.V.obj, (∀ g : G, ∃ s : k, (X.ρ g).hom.hom v = s • v) → v = 0) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      have h1 : 𝟙 X = 0 := by
        subst h0
        rw [← IsIso.inv_hom_id (0 : Y ⟶ X), Limits.comp_zero]
      have : Subsingleton X.V.obj := ⟨fun v w => by
        have hv := congrArg (fun g : X ⟶ X => g.hom.hom.hom v) h1
        have hw := congrArg (fun g : X ⟶ X => g.hom.hom.hom w) h1
        exact hv.trans hw.symm⟩
      rw [Module.finrank_zero_of_subsingleton] at h2
      omega
    · intro hf
      have : Mono f.hom := (Action.forget (FGModuleCat k) G).map_mono f
      set L := f.hom.hom.hom with hL
      have hinj : Function.Injective L := injective_of_mono_fg f.hom
      obtain ⟨y, hy⟩ : ∃ y, L y ≠ 0 := by
        by_contra! h
        refine hf ?_
        ext1
        ext1
        ext1
        exact (h _).trans rfl
      have hy0 : y ≠ 0 := fun h => hy (by rw [h, map_zero])
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hpos := (Module.finrank_pos_iff_exists_ne_zero (R := k)).2 ⟨y, hy0⟩
      rcases (show Module.finrank k Y.V.obj = 1 ∨ Module.finrank k Y.V.obj = 2 by omega) with
        hd | hd
      · refine absurd (hX (L y) fun g => ?_) hy
        obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' y hy0).1 hd ((Y.ρ g).hom.hom y)
        have hc : L ((Y.ρ g).hom.hom y) = (X.ρ g).hom.hom (L y) :=
          congrArg (fun t => t.hom.hom y) (f.comm g)
        exact ⟨s, by rw [← hc, ← hs, map_smul]⟩
      · have hbij : Function.Bijective L :=
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans h2.symm)).1
            hinj⟩
        have : IsIso f.hom := isIso_of_bijective_fg f.hom hbij
        exact Action.isIso_of_hom_isIso f

end CategoryTheory.RepSeries
