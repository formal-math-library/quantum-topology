import Canon.Lemmas.DerivedGeometry.CanonicalModule.Etale
import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Exterior powers and change of rings

Exterior powers of an arbitrary module commute with change of rings. So the differential forms of
every degree change by base change along a formally étale homomorphism, without any finiteness.

## Main results

* `ComplementaryLemmas.DeRham.isBaseChangeMap_exteriorPower`: exterior powers commute with base change.
* `ComplementaryLemmas.DeRham.isBaseChangeMap_canonicalModuleMap`: forms along formally étale maps.
-/

open TensorProduct DerivedGeometry

universe u

noncomputable section

namespace ComplementaryLemmas.DeRham

/-- The projection of the exterior algebra to the exterior power of degree `r`. -/
def exteriorProj (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (r : ℕ) :
    ExteriorAlgebra R M →ₗ[R] ⋀[R]^r M :=
  DirectSum.component R ℕ (fun i => ⋀[R]^i M) r ∘ₗ
    (DirectSum.decomposeLinearEquiv fun i => ⋀[R]^i M).toLinearMap

theorem exteriorProj_coe {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}
    (x : ⋀[R]^r M) : exteriorProj R M r x = x := by
  change DirectSum.decompose (fun i => ⋀[R]^i M) (x : ExteriorAlgebra R M) r = x
  rw [DirectSum.decompose_coe, DirectSum.of_eq_same]

variable {R S : Type u} [CommRing R] [CommRing S]

/-- **Exterior powers commute with base change**, for arbitrary modules. -/
theorem isBaseChangeMap_exteriorPower {φ : R →+* S} {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] {u : M →+ N} (hu : φ.IsBaseChangeMap u) {r : ℕ}
    {U : ⋀[R]^r M →+ ⋀[S]^r N} (hU : ∀ (a : R) x, U (a • x) = φ a • U x)
    (hUι : ∀ m : Fin r → M, U (exteriorPower.ιMulti R r m) = exteriorPower.ιMulti S r (u ∘ m)) :
    φ.IsBaseChangeMap U := by
  let := φ.toAlgebra
  -- the vectors of `N` in the base change of the exterior algebra of `M`
  obtain ⟨G₀, hG₀, -⟩ := hu.existsUnique (S ⊗[R] ExteriorAlgebra R M)
    ((TensorProduct.mk R S (ExteriorAlgebra R M) 1).comp (ExteriorAlgebra.ι R)).toAddMonoidHom
    fun a x => by
      change (1 : S) ⊗ₜ[R] ExteriorAlgebra.ι R (a • x) =
        φ a • ((1 : S) ⊗ₜ[R] ExteriorAlgebra.ι R x)
      rw [map_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      rfl
  have hG₀ (x : M) : G₀ (u x) = 1 ⊗ₜ ExteriorAlgebra.ι R x := hG₀ x
  have key (c : S ⊗[R] ExteriorAlgebra R M) (h : ∀ x, G₀ (u x) * c + c * G₀ (u x) = 0) (y : N) :
      G₀ y * c + c * G₀ y = 0 :=
    LinearMap.congr_fun (hu.hom_ext (w₁ := (LinearMap.mulRight S c + LinearMap.mulLeft S c) ∘ₗ G₀)
      (w₂ := 0) h) y
  have hswap (x y : N) : G₀ x * G₀ y + G₀ y * G₀ x = 0 := by
    refine key _ (fun a => ?_) x
    rw [add_comm]
    refine key _ (fun b => ?_) y
    rw [hG₀, hG₀, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]
  have hsq (x : N) : G₀ x * G₀ x = 0 := by
    have hx : x ∈ Submodule.span S (Set.range u) := hu.span_range ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hG₀, Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero,
        TensorProduct.tmul_zero]
    | zero => rw [map_zero, zero_mul]
    | add x y _ _ hx hy =>
      rw [map_add, mul_add, add_mul, add_mul, hx, hy, zero_add, add_zero, hswap]
    | smul a x _ hx => rw [map_smul, smul_mul_smul_comm, hx, smul_zero]
  let G := ExteriorAlgebra.lift S ⟨G₀, hsq⟩
  have hG (r : ℕ) (m : Fin r → M) : G (ExteriorAlgebra.ιMulti S r (u ∘ m)) =
      1 ⊗ₜ ExteriorAlgebra.ιMulti R r m := by
    induction r with
    | zero =>
      rw [ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply, map_one]
      rfl
    | succ r ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul]
      have h : G (ExteriorAlgebra.ι S (u (m 0))) = 1 ⊗ₜ ExteriorAlgebra.ι R (m 0) :=
        (ExteriorAlgebra.lift_ι_apply _ _ _ _).trans (hG₀ _)
      refine (congr_arg₂ _ h (ih fun i => m i.succ)).trans ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
  -- a semilinear map on the exterior power of `M` extends to the one of `N`
  refine ⟨hU, fun P _ _ v hv => ?_⟩
  let : Module R P := Module.compHom P φ
  have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ => rfl
  let vl : ⋀[R]^r M →ₗ[R] P := { v with map_smul' := hv }
  let W : S ⊗[R] ExteriorAlgebra R M →ₗ[S] P :=
    (TensorProduct.isBaseChange R (ExteriorAlgebra R M) S).lift (vl ∘ₗ exteriorProj R M r)
  have hW (x : ⋀[R]^r M) : W (1 ⊗ₜ (x : ExteriorAlgebra R M)) = v x :=
    ((TensorProduct.isBaseChange R (ExteriorAlgebra R M) S).lift_eq _ _).trans
      (congrArg v (exteriorProj_coe x))
  have hw (x : ⋀[R]^r M) : W (G (U x)) = v x := by
    let w' : ⋀[R]^r M →ₗ[R] P :=
      { toFun := fun x => W (G (U x))
        map_add' := fun x y => by rw [map_add, Submodule.coe_add, map_add, map_add]
        map_smul' := fun a x => by rw [hU, Submodule.coe_smul, map_smul, map_smul]; rfl }
    have h : w' = vl := exteriorPower.linearMap_ext (AlternatingMap.ext fun m => by
      change W (G (U (exteriorPower.ιMulti R r m))) = v (exteriorPower.ιMulti R r m)
      rw [hUι, exteriorPower.ιMulti_apply_coe, hG, ← exteriorPower.ιMulti_apply_coe, hW])
    exact LinearMap.congr_fun h x
  refine ⟨W ∘ₗ G.toLinearMap ∘ₗ (⋀[S]^r N).subtype, hw, fun w' hw' => ?_⟩
  refine LinearMap.ext_on (exteriorPower.ιMulti_span_of_span S r N hu.span_range) ?_
  rintro _ ⟨a, ha, rfl⟩
  choose m hm using fun i => ha ⟨i, rfl⟩
  obtain rfl : u ∘ m = a := funext hm
  rw [← hUι, hw']
  exact (hw _).symm

/-- **Differential forms change by base change along a formally étale map.** -/
theorem isBaseChangeMap_canonicalModuleMap {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (hf : f.toRingHom.FormallyEtale) (p : ℕ) :
    f.toRingHom.IsBaseChangeMap (canonicalModuleMap f p).toAddMonoidHom :=
  isBaseChangeMap_exteriorPower (isBaseChangeMap_differentialMap f hf)
    (canonicalModuleMap f p).map_smulₛₗ (canonicalModuleMap_ιMulti f)

end ComplementaryLemmas.DeRham

end
