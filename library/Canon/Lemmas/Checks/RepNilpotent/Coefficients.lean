/-
The functions on a finite group and the grading of its representations.
-/
import Canon.Lemmas.Checks.RepNilpotent.FunctionAlgebra
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.GradingEpi

/-!
# The component of degree one of a grading of the representations of a finite group

For a grading of the category of finite-dimensional representations of a finite group `G`, the
representations of degree `1` are those on which a normal subgroup `N` acts as the identity: the
common kernel of the representations of degree `1`. No assumption is made on the field.

The functions on `G` form a representation `F` by right translation, and a linear form `φ` on a
representation `V` gives the morphism `v ↦ (g ↦ φ (g v))` from `V` to `F`. The functions that are
fixed by the projection of `F` onto its part of degree `1` form an algebra, and it separates two
elements of `G` unless they lie in one coset of `N`.

* `Checks.RepNilpotent.kernelSubgroup`: the common kernel.
* `Checks.RepNilpotent.component_one_iff`: the representations of degree `1`.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Checks.RepNilpotent

universe w u

variable (k G : Type u) [Field k] [Group G] [Finite G]

/-- The functions on a finite group, on which the group acts by right translation. -/
noncomputable def functionRep : FDRep k G :=
  FDRep.of (V := G → k)
    { toFun := fun g => LinearMap.funLeft k k (· * g)
      map_one' := by ext; simp [LinearMap.funLeft]
      map_mul' := fun g h => by ext; simp [LinearMap.funLeft, mul_assoc] }

variable {k G}

/-- The functions on a finite group are a faithful representation. -/
theorem eq_of_functionRep_ρ_eq {x y : G} (h : (functionRep k G).ρ x = (functionRep k G).ρ y) :
    x = y := by
  classical
  have h₁ := congrArg (fun l : (G → k) →ₗ[k] (G → k) => l (Pi.single y 1) 1) h
  change (Pi.single y 1 : G → k) (1 * x) = (Pi.single y 1 : G → k) (1 * y) at h₁
  rw [one_mul, one_mul, Pi.single_eq_same] at h₁
  by_contra hne
  rw [Pi.single_eq_of_ne hne] at h₁
  exact zero_ne_one h₁

/-- A linear form `φ` on a representation `V` gives the morphism from `V` to the functions on the
group that sends a vector `v` to the function `g ↦ φ (g v)`. -/
noncomputable def coefficient (V : FDRep k G) (φ : V →ₗ[k] k) : V ⟶ functionRep k G where
  hom := fgModuleCatHomOfLinearMap (W := FGModuleCat.of k (G → k))
    (LinearMap.pi fun g => φ ∘ₗ V.ρ g)
  comm g := FGModuleCat.hom_ext <| LinearMap.ext fun v => funext fun h => by
    change φ (V.ρ h (V.ρ g v)) = φ (V.ρ (h * g) v)
    rw [map_mul]
    rfl

/-- The value of a coefficient function. -/
theorem coefficient_apply (V : FDRep k G) (φ : V →ₗ[k] k) (v : V) (g : G) :
    (fdRepLin (coefficient V φ) v : G → k) g = φ (V.ρ g v) :=
  rfl

variable (k) in
/-- Two vectors are equal when every linear form has the same value on both. -/
theorem eq_of_forall_dual {V : Type*} [AddCommGroup V] [Module k V] {v w : V}
    (h : ∀ φ : V →ₗ[k] k, φ v = φ w) : v = w :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
    rw [map_sub, h, sub_self])

variable {Γ : Type w} [Group Γ] [DecidableEq Γ] (γ : Grading Γ (FDRep k G))

/-- A coefficient function is fixed by the projection onto the part of degree `1` when its vector
is. -/
theorem proj_coefficient (V : FDRep k G) (φ : V →ₗ[k] k) (v : V) :
    fdRepLin (γ.proj 1 (functionRep k G)) (fdRepLin (coefficient V φ) v) =
      fdRepLin (coefficient V φ) (fdRepLin (γ.proj 1 V) v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← fdRepLin_comp, ← fdRepLin_comp,
    γ.proj_naturality]

omit [Finite G] in
/-- The tensor product of two vectors that are fixed by the projections onto the parts of degree `1`
is fixed by the projection onto the part of degree `1`. -/
theorem proj_tmul {V W : FDRep k G} {v : V} {w : W} (hv : fdRepLin (γ.proj 1 V) v = v)
    (hw : fdRepLin (γ.proj 1 W) w = w) :
    fdRepLin (γ.proj 1 (V ⊗ W)) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
  have h := congrArg (fun f => fdRepLin f (v ⊗ₜ[k] w)) (γ.tensorHom_proj_comp_proj 1 1 1 V W)
  rw [if_pos (one_mul 1)] at h
  have e : fdRepLin (γ.proj 1 V ⊗ₘ γ.proj 1 W) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
    change fdRepLin (γ.proj 1 V) v ⊗ₜ[k] fdRepLin (γ.proj 1 W) w = _
    rw [hv, hw]
  rw [fdRepLin_comp, LinearMap.comp_apply, e] at h
  exact h

/-- The functions on the group that are fixed by the projection onto the part of degree `1`. -/
noncomputable def fixedFunctions : Subalgebra k (G → k) where
  carrier := {f | fdRepLin (γ.proj 1 (functionRep k G)) f = f}
  add_mem' hf hf' := (map_add (fdRepLin (γ.proj 1 (functionRep k G))) _ _).trans
    (congrArg₂ _ hf hf')
  mul_mem' {f f'} hf hf' := by
    let φ : (functionRep k G ⊗ functionRep k G : FDRep k G) →ₗ[k] k :=
      LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj (1 : G)) (LinearMap.proj (1 : G))
    have h := proj_coefficient γ _ φ (f ⊗ₜ[k] f')
    rw [proj_tmul γ hf hf'] at h
    have e : (fdRepLin (coefficient _ φ) (f ⊗ₜ[k] f') : G → k) = f * f' := by
      funext g
      change f (1 * g) * f' (1 * g) = _
      rw [one_mul]
      rfl
    rwa [e] at h
  algebraMap_mem' c := by
    have h := proj_coefficient γ (𝟙_ (FDRep k G)) LinearMap.id c
    rw [γ.proj_one_unit] at h
    exact h

/-- The coefficient functions of a representation of degree `1` are fixed. -/
theorem coefficient_mem {V : FDRep k G} (hV : γ.component 1 V) (φ : V →ₗ[k] k) (v : V) :
    (fdRepLin (coefficient V φ) v : G → k) ∈ fixedFunctions γ := by
  have h := proj_coefficient γ V φ v
  rw [γ.proj_of_mem hV, if_pos rfl] at h
  exact h

/-- The elements of the group that act as the identity on all representations of degree `1`. -/
def kernelSubgroup : Subgroup G where
  carrier := {n | ∀ V, γ.component 1 V → V.ρ n = 1}
  one_mem' V _ := map_one V.ρ
  mul_mem' {a b} ha hb V hV := by rw [map_mul, ha V hV, hb V hV, one_mul]
  inv_mem' {a} ha V hV := by
    rw [← mul_one (V.ρ a⁻¹), ← ha V hV, ← map_mul, inv_mul_cancel, map_one, ha V hV]

instance : (kernelSubgroup γ).Normal where
  conj_mem n hn g V hV := by
    rw [map_mul, map_mul, hn V hV, mul_one, ← map_mul, mul_inv_cancel, map_one]

/-- The representations of degree `1` are those on which the common kernel acts as the identity. -/
theorem component_one_iff (V : FDRep k G) :
    γ.component 1 V ↔ ∀ n ∈ kernelSubgroup γ, V.ρ n = 1 := by
  refine ⟨fun hV n hn => hn V hV, fun hV => ?_⟩
  refine γ.of_splitting_proj (𝟙 V) (𝟙 V) (Category.comp_id _) ?_
  rw [Category.comp_id]
  refine fdRepLin_injective (LinearMap.ext fun v => eq_of_forall_dual k fun φ => ?_)
  have hmem : (fdRepLin (coefficient V φ) v : G → k) ∈ fixedFunctions γ := by
    refine mem_subalgebra _ _ fun g h hgh => ?_
    have hN : g⁻¹ * h ∈ kernelSubgroup γ := by
      intro W hW
      have hW' : W.ρ h = W.ρ g := LinearMap.ext fun w => eq_of_forall_dual k fun ψ =>
        (hgh _ (coefficient_mem γ hW ψ w)).symm
      rw [map_mul, hW', ← map_mul, inv_mul_cancel, map_one]
    have hgh' : V.ρ g = V.ρ h := by
      rw [← mul_one (V.ρ g), ← hV _ hN, ← map_mul, mul_inv_cancel_left]
    exact congrArg (fun l : V →ₗ[k] V => φ (l v)) hgh'
  have h := congrFun ((proj_coefficient γ V φ v).symm.trans hmem) 1
  rw [coefficient_apply, coefficient_apply, map_one] at h
  exact h.symm

end Checks.RepNilpotent
