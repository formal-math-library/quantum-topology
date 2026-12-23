/-
Twisting tensor products of comodules by a cochain on a central grading.
-/
import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.AbelianCocycle.Trivial
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Canon.Lemmas.Comodule.WeightDecomposition
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.LinearCombination

/-!
# Twists along a central grading

A map of bialgebras `φ : A → k[X]` whose weight projections are central splits every comodule into
subcomodules, one for each weight. A 2-cocycle `f` on `X` then makes the identity functor monoidal
with tensor constraint `f (χ, ψ)` on the product of the weights `χ` and `ψ`; this changes the flip
by the ratio `f (ψ, χ) / f (χ, ψ)`. Every bicharacter which is trivial on the diagonal is such a
ratio, so the symmetry it gives is equivalent to the flip.

## Main results

* `FDComod.twistHom`, `FDComod.twistHom_tmul`: the scalar on a product of weight spaces.
* `FDComod.twistMonoidal`: the monoidal structure of the identity functor.
* `FDComod.comm_comp_twistHom`: the change of the flip.
* `FDComod.exists_twist_of_bicharacter`: a bicharacter trivial on the diagonal is a twist.
* `FDComod.exists_coreMonoidal_comm_twist`: such a change of the flip is equivalent to the flip.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv

universe u v w

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Bialgebra k A] {X : Type w}
  [AddCommMonoid X] (φ : A →ₐc[k] AddMonoidAlgebra k X)

/-- The unit comodule has weight zero. -/
theorem mem_weightSpace_unitObj (c : k) : (c : unitObj k A) ∈ weightSpace φ (unitObj k A) 0 := by
  rw [mem_weightSpace, unitObj_coact_apply, LinearMap.lTensor_tmul]
  exact congrArg (c ⊗ₜ[k] ·) (map_one φ)

/-- A product of weight vectors has the sum of their weights. -/
theorem tmul_mem_weightSpace_tensorObj {M N : FDComod k A} {χ ψ : X} {m : M} {n : N}
    (hm : m ∈ weightSpace φ M χ) (hn : n ∈ weightSpace φ N ψ) :
    m ⊗ₜ[k] n ∈ weightSpace φ (tensorObj M N) (χ + ψ) := by
  rw [mem_weightSpace] at hm hn ⊢
  change φ.toCoalgHom.toLinearMap.lTensor (M ⊗[k] N) (tensorCoact M N (m ⊗ₜ[k] n)) = _
  rw [tensorCoact_tmul]
  refine (LinearMap.congr_fun
    (lTensor_comp_mulTensor (M := M) (N := N) (φ : A →ₐ[k] AddMonoidAlgebra k X))
    (M.coact m ⊗ₜ[k] N.coact n)).trans ?_
  rw [LinearMap.comp_apply, TensorProduct.map_tmul]
  erw [hm, hn, mulTensor_tmul]
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

/-- Maps out of a product agree as soon as they agree on products of weight vectors. -/
theorem ext_weightSpace {M N : FDComod k A} {V : Type*} [AddCommGroup V] [Module k V]
    {g h : M ⊗[k] N →ₗ[k] V}
    (hgh : ∀ χ ψ, ∀ m ∈ weightSpace φ M χ, ∀ n ∈ weightSpace φ N ψ,
      g (m ⊗ₜ[k] n) = h (m ⊗ₜ[k] n)) : g = h := by
  refine TensorProduct.ext' fun m n => ?_
  have hm : m ∈ ⨆ χ, weightSpace φ M χ := (iSup_weightSpace φ M).symm ▸ Submodule.mem_top
  have hn : n ∈ ⨆ ψ, weightSpace φ N ψ := (iSup_weightSpace φ N).symm ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun m => g (m ⊗ₜ[k] n) = h (m ⊗ₜ[k] n)) hm
    (fun χ m hm => ?_) (by simp) fun x y hx hy => by
      rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  exact Submodule.iSup_induction _ (motive := fun n => g (m ⊗ₜ[k] n) = h (m ⊗ₜ[k] n)) hn
    (fun ψ n hn => hgh χ ψ m hm n hn) (by simp) fun x y hx hy => by
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Maps out of a triple product agree as soon as they agree on products of weight vectors. -/
theorem ext_weightSpace₃ {M N P : FDComod k A} {V : Type*} [AddCommGroup V] [Module k V]
    {g h : (M ⊗[k] N) ⊗[k] P →ₗ[k] V}
    (hgh : ∀ χ ψ ω, ∀ m ∈ weightSpace φ M χ, ∀ n ∈ weightSpace φ N ψ, ∀ p ∈ weightSpace φ P ω,
      g ((m ⊗ₜ[k] n) ⊗ₜ[k] p) = h ((m ⊗ₜ[k] n) ⊗ₜ[k] p)) : g = h := by
  refine TensorProduct.ext' fun t p => ?_
  have hp : p ∈ ⨆ ω, weightSpace φ P ω := (iSup_weightSpace φ P).symm ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun p => g (t ⊗ₜ[k] p) = h (t ⊗ₜ[k] p)) hp
    (fun ω p hp => ?_) (by simp) fun x y hx hy => by
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  exact LinearMap.congr_fun (ext_weightSpace φ
    (g := g ∘ₗ (TensorProduct.mk k (M ⊗[k] N) P).flip p)
    (h := h ∘ₗ (TensorProduct.mk k (M ⊗[k] N) P).flip p)
    fun χ ψ m hm n hn => hgh χ ψ ω m hm n hn p hp) t

variable (hφ : ∀ χ, ∀ θ : WithConv (A →ₗ[k] k), Commute (toConv (weightFunctional φ χ)) θ)

/-- The scalar `f (χ, ψ)` on the product of the weights `χ` and `ψ`, as a map of comodules. -/
def twistHom (f : X → X → kˣ) (M N : FDComod k A) : M ⊗ N ⟶ M ⊗ N :=
  ∑ χ ∈ (finite_setOf_weightSpace_ne_bot φ M).toFinset,
    ∑ ψ ∈ (finite_setOf_weightSpace_ne_bot φ N).toFinset,
      (f χ ψ : k) • ((centralAct (weightFunctional φ χ) (hφ χ)).app M ⊗ₘ
        (centralAct (weightFunctional φ ψ) (hφ ψ)).app N)

/-- The value of the twist on a product of weight vectors. -/
theorem twistHom_tmul (f : X → X → kˣ) {M N : FDComod k A} {χ ψ : X} {m : M} {n : N}
    (hm : m ∈ weightSpace φ M χ) (hn : n ∈ weightSpace φ N ψ) :
    Hom.toLinearMap (twistHom φ hφ f M N) (m ⊗ₜ[k] n) = (f χ ψ : k) • m ⊗ₜ[k] n := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hχ : χ ∈ (finite_setOf_weightSpace_ne_bot φ M).toFinset :=
    (Set.Finite.mem_toFinset _).2 ((Submodule.ne_bot_iff _).2 ⟨m, hm, hm0⟩)
  have hψ : ψ ∈ (finite_setOf_weightSpace_ne_bot φ N).toFinset :=
    (Set.Finite.mem_toFinset _).2 ((Submodule.ne_bot_iff _).2 ⟨n, hn, hn0⟩)
  simp only [twistHom, toLinearMap_sum, toLinearMap_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  refine (Finset.sum_eq_single χ (fun χ' _ h => ?_) fun h => absurd hχ h).trans
    ((Finset.sum_eq_single ψ (fun ψ' _ h => ?_) fun h => absurd hψ h).trans ?_)
  · refine Finset.sum_eq_zero fun ψ' _ => ?_
    change (f χ' ψ' : k) • (act (weightFunctional φ χ') M m ⊗ₜ[k]
      act (weightFunctional φ ψ') N n) = 0
    rw [act_weightFunctional_eq φ M hm, if_neg h.symm, TensorProduct.zero_tmul, smul_zero]
  · change (f χ ψ' : k) • (act (weightFunctional φ χ) M m ⊗ₜ[k]
      act (weightFunctional φ ψ') N n) = 0
    rw [act_weightFunctional_eq φ N hn, if_neg h.symm, TensorProduct.tmul_zero, smul_zero]
  · change (f χ ψ : k) • (act (weightFunctional φ χ) M m ⊗ₜ[k]
      act (weightFunctional φ ψ) N n) = _
    rw [act_weightFunctional_eq φ M hm, act_weightFunctional_eq φ N hn, if_pos rfl, if_pos rfl]

/-- A map of comodules preserves weights. -/
theorem map_mem_weightSpace {M N : FDComod k A} (g : M ⟶ N) {χ : X} {m : M}
    (hm : m ∈ weightSpace φ M χ) : Hom.toLinearMap g m ∈ weightSpace φ N χ := by
  classical
  have h := act_weightFunctional_mem φ N χ (Hom.toLinearMap g m)
  rwa [← LinearMap.comp_apply, ← act_comm (weightFunctional φ χ) g, LinearMap.comp_apply,
    act_weightFunctional_eq φ M hm, if_pos rfl] at h

/-- The twist is natural. -/
theorem twistHom_naturality (f : X → X → kˣ) {M M' N N' : FDComod k A} (g : M ⟶ M')
    (h : N ⟶ N') :
    (g ⊗ₘ h) ≫ twistHom φ hφ f M' N' = twistHom φ hφ f M N ≫ (g ⊗ₘ h) :=
  hom_ext (ext_weightSpace φ fun χ ψ m hm n hn => by
    rw [toLinearMap_comp, toLinearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      twistHom_tmul φ hφ f hm hn, map_smul]
    exact twistHom_tmul φ hφ f (map_mem_weightSpace φ g hm) (map_mem_weightSpace φ h hn))

/-- Twists compose by the product of the cochains. -/
theorem twistHom_comp (f g : X → X → kˣ) (M N : FDComod k A) :
    twistHom φ hφ f M N ≫ twistHom φ hφ g M N = twistHom φ hφ (f * g) M N :=
  hom_ext (ext_weightSpace φ fun χ ψ m hm n hn => by
    rw [toLinearMap_comp, LinearMap.comp_apply, twistHom_tmul φ hφ f hm hn, map_smul,
      twistHom_tmul φ hφ g hm hn, twistHom_tmul φ hφ (f * g) hm hn, smul_smul]
    rfl)

/-- The trivial twist is the identity. -/
theorem twistHom_one (M N : FDComod k A) :
    twistHom φ hφ (1 : X → X → kˣ) M N = 𝟙 (M ⊗ N) :=
  hom_ext (ext_weightSpace φ fun χ ψ m hm n hn => by
    rw [twistHom_tmul φ hφ _ hm hn]
    simp)

/-- The twist as an isomorphism. -/
def twistIso (f : X → X → kˣ) (M N : FDComod k A) : M ⊗ N ≅ M ⊗ N where
  hom := twistHom φ hφ f M N
  inv := twistHom φ hφ f⁻¹ M N
  hom_inv_id := by rw [twistHom_comp, mul_inv_cancel, twistHom_one]
  inv_hom_id := by rw [twistHom_comp, inv_mul_cancel, twistHom_one]

/-- The flip exchanges a twist with the twist of the exchanged arguments, so that it changes by
the ratio `c` of the two. -/
theorem comm_comp_twistHom (f c : X → X → kˣ) (hc : ∀ χ ψ, c χ ψ * f χ ψ = f ψ χ)
    (M N : FDComod k A) :
    Hom.toLinearMap (twistHom φ hφ f N M) ∘ₗ (TensorProduct.comm k M N).toLinearMap =
      (TensorProduct.comm k M N).toLinearMap ∘ₗ
        Hom.toLinearMap (twistHom φ hφ c M N) ∘ₗ Hom.toLinearMap (twistHom φ hφ f M N) :=
  ext_weightSpace φ fun χ ψ m hm n hn => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      twistHom_tmul φ hφ f hm hn, twistHom_tmul φ hφ f hn hm, twistHom_tmul φ hφ c hm hn,
      map_smul, smul_smul]
    rw [← hc χ ψ, Units.val_mul, mul_comm]

variable {f : X → X → kˣ} (h0 : f 0 0 = 1)
  (hf : ∀ a b d, f a b * f (a + b) d = f b d * f a (b + d))

include h0 hf in
/-- A normalised cocycle is trivial at zero on the left. -/
theorem cocycle_zero_left (x : X) : f 0 x = 1 := by
  simpa [h0] using (hf 0 0 x).symm

include h0 hf in
/-- A normalised cocycle is trivial at zero on the right. -/
theorem cocycle_zero_right (x : X) : f x 0 = 1 := by
  simpa [h0] using hf x 0 0

include hf in
/-- The cocycle equation for twists, on products of weight vectors. -/
theorem twistHom_assoc {M N P : FDComod k A} {χ ψ ω : X} {m : M} {n : N} {p : P}
    (hm : m ∈ weightSpace φ M χ) (hn : n ∈ weightSpace φ N ψ) (hp : p ∈ weightSpace φ P ω) :
    TensorProduct.assoc k M N P (Hom.toLinearMap (twistHom φ hφ f (tensorObj M N) P)
        (Hom.toLinearMap (twistHom φ hφ f M N) (m ⊗ₜ[k] n) ⊗ₜ[k] p)) =
      Hom.toLinearMap (twistHom φ hφ f M (tensorObj N P))
        (m ⊗ₜ[k] Hom.toLinearMap (twistHom φ hφ f N P) (n ⊗ₜ[k] p)) := by
  rw [twistHom_tmul φ hφ f hm hn, twistHom_tmul φ hφ f hn hp, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
    twistHom_tmul φ hφ f (tmul_mem_weightSpace_tensorObj φ hm hn) hp,
    twistHom_tmul φ hφ f hm (tmul_mem_weightSpace_tensorObj φ hn hp), map_smul, smul_smul,
    smul_smul, ← Units.val_mul, ← Units.val_mul, hf χ ψ ω, TensorProduct.assoc_tmul]

/-- The identity functor, monoidal by a twist along a normalised cocycle. -/
def twistMonoidal : (𝟭 (FDComod k A)).CoreMonoidal where
  εIso := Iso.refl _
  μIso := twistIso φ hφ f
  μIso_hom_natural_left g Z := by
    simpa [twistIso] using twistHom_naturality φ hφ f g (𝟙 Z)
  μIso_hom_natural_right Z g := by
    simpa [twistIso] using twistHom_naturality φ hφ f (𝟙 Z) g
  associativity M N P := hom_ext (ext_weightSpace₃ φ fun χ ψ ω m hm n hn p hp => by
    simp only [toLinearMap_comp, LinearMap.comp_apply]
    exact twistHom_assoc φ hφ hf hm hn hp)
  left_unitality M := hom_ext (ext_weightSpace φ fun χ ψ c hc m hm => by
    simp only [toLinearMap_comp, LinearMap.comp_apply]
    change TensorProduct.lid k M (c ⊗ₜ[k] m) = TensorProduct.lid k M
      (Hom.toLinearMap (twistHom φ hφ f (𝟙_ (FDComod k A)) M) (c ⊗ₜ[k] m))
    erw [twistHom_tmul φ hφ f (mem_weightSpace_unitObj φ c) hm]
    simp [cocycle_zero_left h0 hf])
  right_unitality M := hom_ext (ext_weightSpace φ fun χ ψ m hm c hc => by
    simp only [toLinearMap_comp, LinearMap.comp_apply]
    change TensorProduct.rid k M (m ⊗ₜ[k] c) = TensorProduct.rid k M
      (Hom.toLinearMap (twistHom φ hφ f M (𝟙_ (FDComod k A))) (m ⊗ₜ[k] c))
    erw [twistHom_tmul φ hφ f hm (mem_weightSpace_unitObj φ c)]
    simp [cocycle_zero_right h0 hf])

omit [AddCommMonoid X] in
/-- A bicharacter trivial on the diagonal is the change of the flip by a twist. -/
theorem exists_twist_of_bicharacter {Γ : Type w} [AddCommGroup Γ] (c : Γ → Γ → kˣ)
    (hl : ∀ a b d, c (a + b) d = c a d * c b d) (hr : ∀ a b d, c a (b + d) = c a b * c a d)
    (hd : ∀ a, c a a = 1) :
    ∃ f : Γ → Γ → kˣ, f 0 0 = 1 ∧ (∀ a b d, f a b * f (a + b) d = f b d * f a (b + d)) ∧
      ∀ a b, c a b * f a b = f b a := by
  have h : groupCohomology.IsAbelianMulCocycle₃
      (1 : Multiplicative Γ → Multiplicative Γ → Multiplicative Γ → kˣ)
      (fun a b : Multiplicative Γ => c a.toAdd b.toAdd) :=
    (groupCohomology.isAbelianMulCocycle₃_one_left_iff _).2
      ⟨fun a b d => hl a.toAdd b.toAdd d.toAdd, fun a b d => hr a.toAdd b.toAdd d.toAdd⟩
  obtain ⟨κ, hω, hκ⟩ := h.exists_coboundary_of_diag_eq_one fun a => hd a.toAdd
  refine ⟨fun a b => κ (.ofAdd a) (.ofAdd b) * (κ 1 1)⁻¹, by simp, fun a b d => ?_, fun a b => ?_⟩
  · have := hω (.ofAdd a) (.ofAdd b) (.ofAdd d)
    simp only [Pi.one_apply, ← ofAdd_add] at this
    apply Additive.ofMul.injective
    have := congrArg Additive.ofMul this
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at this ⊢
    linear_combination (norm := abel) this
  · have := hκ (.ofAdd a) (.ofAdd b)
    simp only [toAdd_ofAdd] at this
    simp only [this]
    rw [← mul_assoc, inv_mul_cancel_right]

omit [AddCommMonoid X] in
/-- **The flip changed by a bicharacter trivial on the diagonal is equivalent to the flip**: the
identity functor has a monoidal structure carrying one to the other. -/
theorem exists_coreMonoidal_comm_twist {Γ : Type w} [AddCommGroup Γ]
    (φ : A →ₐc[k] AddMonoidAlgebra k Γ)
    (hφ : ∀ χ, ∀ θ : WithConv (A →ₗ[k] k), Commute (toConv (weightFunctional φ χ)) θ)
    (c : Γ → Γ → kˣ) (hl : ∀ a b d, c (a + b) d = c a d * c b d)
    (hr : ∀ a b d, c a (b + d) = c a b * c a d) (hd : ∀ a, c a a = 1) :
    ∃ F : (𝟭 (FDComod k A)).CoreMonoidal, ∀ M N : FDComod k A,
      Hom.toLinearMap (F.μIso N M).hom ∘ₗ (TensorProduct.comm k M N).toLinearMap =
        (TensorProduct.comm k M N).toLinearMap ∘ₗ Hom.toLinearMap (twistHom φ hφ c M N) ∘ₗ
          Hom.toLinearMap (F.μIso M N).hom := by
  obtain ⟨f, h0, hf, hc⟩ := exists_twist_of_bicharacter c hl hr hd
  exact ⟨twistMonoidal φ hφ h0 hf, comm_comp_twistHom φ hφ f c hc⟩

end FDComod
