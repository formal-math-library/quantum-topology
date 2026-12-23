import Canon.Lemmas.PrOperad.ModuleCat
import Canon.PrTensor.DeligneKelly
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Free modules over an algebra

For an algebra `R` over a field `k` the free module on a vector space `V` is `R ⊗ V`. It is a
cocontinuous linear functor of `V`, and a map out of it is given by its values at the elements
`1 ⊗ v`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorProduct

universe u

namespace ComplementaryLemmas.FreeModules

variable {k : Type u} [Field k] (R : Type u) [Ring R] [Algebra k R]

/-- The free module `R ⊗ V` on a vector space `V`. -/
def free : ModuleCat.{u} k ⥤ ModuleCat.{u} R where
  obj V := ModuleCat.of R (R ⊗[k] V)
  map f := ModuleCat.ofHom (f.hom.baseChange R)

variable {R}

/-- Linear maps out of `R ⊗ V` agree as soon as they agree on the elements `1 ⊗ v`. -/
theorem linearMap_ext {V M : Type u} [AddCommGroup V] [Module k V] [AddCommGroup M] [Module R M]
    {f g : R ⊗[k] V →ₗ[R] M} (h : ∀ v : V, f ((1 : R) ⊗ₜ[k] v) = g ((1 : R) ⊗ₜ[k] v)) : f = g := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r v =>
    have e : r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]

/-- Maps out of a free module agree as soon as they agree on the elements `1 ⊗ v`. -/
theorem hom_ext {V : ModuleCat.{u} k} {M : ModuleCat.{u} R} {f g : (free R).obj V ⟶ M}
    (h : ∀ v : V, f.hom ((1 : R) ⊗ₜ[k] v) = g.hom ((1 : R) ⊗ₜ[k] v)) : f = g :=
  ModuleCat.hom_ext (linearMap_ext (V := V) h)

/-- The map of `R`-modules out of `R ⊗ V` that extends a linear map out of `V`. -/
def descLinear {V M : Type u} [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] (g : V →ₗ[k] M) : R ⊗[k] V →ₗ[R] M :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton R (V →ₗ[k] M) g)

/-- The extension of a linear map on simple tensors. -/
theorem descLinear_tmul {V M : Type u} [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] (g : V →ₗ[k] M) (r : R) (v : V) :
    descLinear g (r ⊗ₜ[k] v) = r • g v :=
  rfl

/-- The scalars of `k` act on a free module through `R`. -/
def freeRestrictEquiv (V : ModuleCat.{u} k) :
    (ModuleCat.restrictScalars (algebraMap k R)).obj ((free R).obj V) ≃ₗ[k] R ⊗[k] V where
  toFun t := t
  invFun t := t
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a t := algebraMap_smul R a (show R ⊗[k] V from t)

variable (k R) in
/-- The vector space under a free module is the tensor product with `R`. -/
def freeRestrict : free R ⋙ ModuleCat.restrictScalars (algebraMap k R) ≅
    (curriedTensor (ModuleCat.{u} k)).obj (ModuleCat.of k R) :=
  NatIso.ofComponents (fun V => (freeRestrictEquiv V).toModuleIso) fun f => by
    ext t
    rfl

/-- The free module functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_free : IsCocontinuousLinear k (free (k := k) R) := by
  have h := additive_linear_preservesColimits_curriedTensor_obj k (ModuleCat.of k R)
  have h' := additive_linear_preservesColimits_restrictScalars_algebraMap k R
  have := h'.2.2
  have := h.2.2
  have : PreservesColimitsOfSize.{u, u}
      (free R ⋙ ModuleCat.restrictScalars.{u} (algebraMap k R)) :=
    preservesColimits_of_natIso (freeRestrict k R).symm
  have : ReflectsColimitsOfSize.{u, u} (ModuleCat.restrictScalars.{u} (algebraMap k R)) :=
    reflectsColimits_of_reflectsIsomorphisms
  refine ⟨⟨fun {V W} f g => ?_⟩, ⟨fun {V W} f a => ?_⟩,
    preservesColimits_of_reflects_of_preserves _ (ModuleCat.restrictScalars (algebraMap k R))⟩
  · refine hom_ext fun v => ?_
    exact tmul_add (1 : R) (f.hom v) (g.hom v)
  · refine hom_ext fun v => ?_
    change (1 : R) ⊗ₜ[k] (a • f.hom v) = algebraMap k R a • ((1 : R) ⊗ₜ[k] f.hom v)
    rw [algebraMap_smul, tmul_smul]

end ComplementaryLemmas.FreeModules
