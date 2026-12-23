import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Exterior powers of a product

The exterior power `⋀ᵏ (V × W)` of a product of finite-dimensional vector spaces is the direct sum
of the spaces `⋀ᵃ V ⊗ ⋀ᵇ W` with `a + b = k`.

## Main definitions

* `ComplementaryLemmas.exteriorPowerProd`: the isomorphism, with `exteriorPowerProd_single`.
-/

open scoped TensorProduct
open Module

namespace ComplementaryLemmas

namespace ExteriorPowerProd

variable {K V W M : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup M] [Module K M]

theorem mul_mem_exteriorPower {a b k : ℕ} (h : a + b = k) {x y : ExteriorAlgebra K M}
    (hx : x ∈ ⋀[K]^a M) (hy : y ∈ ⋀[K]^b M) : x * y ∈ ⋀[K]^k M := by
  subst h
  exact (pow_add (LinearMap.range (ExteriorAlgebra.ι K)) a b).ge (Submodule.mul_mem_mul hx hy)

/-- The exterior product of an element of `⋀ᵃ M` and an element of `⋀ᵇ M`. -/
noncomputable def wedge {a b k : ℕ} (h : a + b = k) :
    ⋀[K]^a M →ₗ[K] ⋀[K]^b M →ₗ[K] ⋀[K]^k M :=
  LinearMap.mk₂ K (fun x y => ⟨x.1 * y.1, mul_mem_exteriorPower h x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _)

theorem wedge_ιMulti {a b k : ℕ} (h : a + b = k) (v : Fin a → M) (w : Fin b → M) :
    wedge h (exteriorPower.ιMulti K a v) (exteriorPower.ιMulti K b w) =
      exteriorPower.ιMulti K k fun i => Fin.append v w (Fin.cast h.symm i) := by
  subst h
  exact Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti v w)

/-- The exterior product `⋀ᵃ V ⊗ ⋀ᵇ W → ⋀ᵏ (V × W)`. -/
noncomputable def wedgeProd (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {a b k : ℕ} (h : a + b = k) : ⋀[K]^a V ⊗[K] ⋀[K]^b W →ₗ[K] ⋀[K]^k (V × W) :=
  TensorProduct.lift ((wedge h).compl₁₂ (exteriorPower.map a (.inl K V W))
    (exteriorPower.map b (.inr K V W)))

theorem wedgeProd_tmul {a b k : ℕ} (h : a + b = k) (v : Fin a → V) (w : Fin b → W) :
    wedgeProd V W h (exteriorPower.ιMulti K a v ⊗ₜ exteriorPower.ιMulti K b w) =
      exteriorPower.ιMulti K k fun i =>
        Fin.append (fun a => (v a, 0)) (fun b => (0, w b)) (Fin.cast h.symm i) := by
  rw [wedgeProd, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.map_apply_ιMulti, wedge_ιMulti]
  rfl

/-- The exterior products of vectors in `V` and vectors in `W` commute up to sign, so the spaces
that they generate do. -/
theorem commute_range_ι (A B : Submodule K M) :
    Commute (A.map (ExteriorAlgebra.ι K)) (B.map (ExteriorAlgebra.ι K)) := by
  have key (A B : Submodule K M) : A.map (ExteriorAlgebra.ι K) * B.map (ExteriorAlgebra.ι K) ≤
      B.map (ExteriorAlgebra.ι K) * A.map (ExteriorAlgebra.ι K) := by
    refine Submodule.mul_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)]
    exact neg_mem (Submodule.mul_mem_mul ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩)
  exact le_antisymm (key A B) (key B A)

/-- The sum of the exterior products `⋀ᵃ V ⊗ ⋀ᵇ W → ⋀ᵏ (V × W)` with `a + b = k`. -/
noncomputable def sumWedgeProd (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (k : ℕ) :
    (Π p : Finset.antidiagonal k, ⋀[K]^p.1.1 V ⊗[K] ⋀[K]^p.1.2 W) →ₗ[K] ⋀[K]^k (V × W) :=
  LinearMap.lsum K _ K fun p => wedgeProd V W (Finset.mem_antidiagonal.1 p.2)

theorem sumWedgeProd_single {k : ℕ} (p : Finset.antidiagonal k)
    (x : ⋀[K]^p.1.1 V ⊗[K] ⋀[K]^p.1.2 W) :
    sumWedgeProd V W k (Pi.single p x) = wedgeProd V W (Finset.mem_antidiagonal.1 p.2) x :=
  LinearMap.lsum_piSingle ..

/-- The map of exterior powers is that of exterior algebras. -/
theorem coe_exteriorPower_map {n : ℕ} {N : Type*} [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    (x : ⋀[K]^n M) : (exteriorPower.map n f x : ExteriorAlgebra K N) = ExteriorAlgebra.map f x := by
  have h : (⋀[K]^n N).subtype ∘ₗ exteriorPower.map n f =
      (ExteriorAlgebra.map f).toLinearMap ∘ₗ (⋀[K]^n M).subtype := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp [ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun h x

theorem pow_map_range {N : Type*} [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (n : ℕ) :
    (LinearMap.range f).map (ExteriorAlgebra.ι K) ^ n =
      (⋀[K]^n M).map (ExteriorAlgebra.map f).toLinearMap := by
  have h : (LinearMap.range f).map (ExteriorAlgebra.ι K) =
      (LinearMap.range (ExteriorAlgebra.ι K)).map (ExteriorAlgebra.map f).toLinearMap := by
    rw [← LinearMap.range_comp, ← LinearMap.range_comp]
    congr 1
    ext x
    simp
  rw [h, ← Submodule.map_pow]

theorem surjective_sumWedgeProd (k : ℕ) : Function.Surjective (sumWedgeProd (K := K) V W k) := by
  have h : LinearMap.range (ExteriorAlgebra.ι K (M := V × W)) =
      (LinearMap.range (LinearMap.inl K V W)).map (ExteriorAlgebra.ι K) +
        (LinearMap.range (LinearMap.inr K V W)).map (ExteriorAlgebra.ι K) := by
    rw [Submodule.add_eq_sup, ← Submodule.map_sup, LinearMap.sup_range_inl_inr, Submodule.map_top]
  have h' : LinearMap.range (ExteriorAlgebra.ι K (M := V × W)) ^ k ≤
      (LinearMap.range (sumWedgeProd V W k)).map (⋀[K]^k (V × W)).subtype := by
    rw [h, (commute_range_ι _ _).add_pow']
    refine Finset.sum_induction _ (· ≤ _) (fun _ _ => sup_le) bot_le fun p hp => ?_
    induction k.choose p.1 with
    | zero => exact (zero_nsmul _).le.trans bot_le
    | succ n ih =>
      rw [succ_nsmul]
      refine sup_le ih (Submodule.mul_le.2 ?_)
      rw [pow_map_range, pow_map_range]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine ⟨_, ⟨Pi.single ⟨p, hp⟩ (⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩), rfl⟩, ?_⟩
      rw [sumWedgeProd_single]
      exact congrArg₂ (· * ·) (coe_exteriorPower_map (.inl K V W) ⟨x, hx⟩)
        (coe_exteriorPower_map (.inr K V W) ⟨y, hy⟩)
  rintro ⟨z, hz⟩
  obtain ⟨w, ⟨x, rfl⟩, hx⟩ := h' hz
  exact ⟨x, Subtype.ext hx⟩

/-- Both sides have the same dimension, by Vandermonde's identity. -/
theorem finrank_pi_exteriorPower_tensor [FiniteDimensional K V] [FiniteDimensional K W] (k : ℕ) :
    Module.finrank K (Π p : Finset.antidiagonal k, ⋀[K]^p.1.1 V ⊗[K] ⋀[K]^p.1.2 W) =
      Module.finrank K (⋀[K]^k (V × W)) := by
  have h (p : Finset.antidiagonal k) : Module.finrank K (⋀[K]^p.1.1 V ⊗[K] ⋀[K]^p.1.2 W) =
      (Module.finrank K V).choose p.1.1 * (Module.finrank K W).choose p.1.2 := by
    rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq]
  refine (Module.finrank_pi_fintype K).trans ((Finset.sum_congr rfl fun p _ => h p).trans ?_)
  rw [exteriorPower.finrank_eq, Module.finrank_prod, Nat.add_choose_eq]
  exact Finset.sum_coe_sort (Finset.antidiagonal k) fun p =>
    (Module.finrank K V).choose p.1 * (Module.finrank K W).choose p.2

end ExteriorPowerProd

open ExteriorPowerProd

variable {K : Type*} [Field K] (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

variable (K) in
/-- **Exterior powers of a product**: `⋀ᵏ (V × W)` is the sum of the `⋀ᵃ V ⊗ ⋀ᵇ W` with
`a + b = k`. -/
noncomputable def exteriorPowerProd [FiniteDimensional K V] [FiniteDimensional K W] (k : ℕ) :
    (Π p : Finset.antidiagonal k, ⋀[K]^p.1.1 V ⊗[K] ⋀[K]^p.1.2 W) ≃ₗ[K] ⋀[K]^k (V × W) :=
  .ofBijective (sumWedgeProd V W k)
    ⟨(@LinearMap.injective_iff_surjective_of_finrank_eq_finrank K
      (Π p : Finset.antidiagonal k, ⋀[K]^p.1.1 V ⊗[K] ⋀[K]^p.1.2 W) _ _ _ (⋀[K]^k (V × W)) _ _ _ _
      (finrank_pi_exteriorPower_tensor k) (sumWedgeProd V W k)).2 (surjective_sumWedgeProd k),
      surjective_sumWedgeProd k⟩

variable {V W}

theorem exteriorPowerProd_single [FiniteDimensional K V] [FiniteDimensional K W] {k : ℕ}
    (p : Finset.antidiagonal k) (v : Fin p.1.1 → V) (w : Fin p.1.2 → W) :
    exteriorPowerProd K V W k (Pi.single p
      (exteriorPower.ιMulti K p.1.1 v ⊗ₜ exteriorPower.ιMulti K p.1.2 w)) =
      exteriorPower.ιMulti K k fun i => Fin.append (fun a => (v a, 0)) (fun b => (0, w b))
        (Fin.cast (Finset.mem_antidiagonal.1 p.2).symm i) :=
  (sumWedgeProd_single p _).trans (wedgeProd_tmul _ v w)

end ComplementaryLemmas
