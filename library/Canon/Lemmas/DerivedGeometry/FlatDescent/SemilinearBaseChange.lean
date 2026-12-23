import Canon.DerivedGeometry.DG.FaithfullyFlat
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.RingHom.Flat

/-!
# Semilinear base change

A map `g : M → N` semilinear over `φ : R → S` is a base change exactly when the map
`S ⊗ M → N`, `s ⊗ m ↦ s • g m`, is bijective.  From this: base change passes along isomorphisms of
rings and modules, is detected after composing with a linear map of the targets, and, when `φ` is
flat, obeys the five lemma.

## Main definitions and results

* `LinearMap.tensorLift g`: the map `S ⊗ M → N`.
* `LinearMap.isSemilinearBaseChange_iff`: base change is bijectivity of that map.
* `LinearMap.IsSemilinearBaseChange.of_equiv`: transport along isomorphisms.
* `LinearMap.IsSemilinearBaseChange.bijective_iff`: composition with a linear map.
* `LinearMap.isSemilinearBaseChange_of_exact`: the five lemma along a flat map.
-/

open TensorProduct

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- The map `S ⊗ M → N`, `s ⊗ m ↦ s • g m`, of a semilinear map. -/
noncomputable def tensorLift (g : M →ₛₗ[φ] N) :
    letI := φ.toAlgebra
    S ⊗[R] M →+ N :=
  letI := φ.toAlgebra
  TensorProduct.liftAddHom ((((smulAddHom S N).flip).comp g.toAddMonoidHom).flip) fun r s m => by
    show (φ r * s) • g m = s • g (r • m)
    rw [g.map_smulₛₗ, smul_smul, mul_comm s]

/-- The value on a pure tensor. -/
theorem tensorLift_tmul (g : M →ₛₗ[φ] N) (s : S) (m : M) :
    letI := φ.toAlgebra
    g.tensorLift (s ⊗ₜ[R] m) = s • g m :=
  rfl

/-- Base change says that the map from the tensor product is bijective. -/
theorem isSemilinearBaseChange_iff (g : M →ₛₗ[φ] N) :
    g.IsSemilinearBaseChange ↔ Function.Bijective g.tensorLift := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine Iff.of_eq (congrArg Function.Bijective (funext fun x => ?_))
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul s m => rfl
  | add x y hx hy => exact ((map_add _ x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add _ x y).symm

/-- A map between zero modules is a base change. -/
theorem isSemilinearBaseChange_of_subsingleton [Subsingleton M] [Subsingleton N]
    (g : M →ₛₗ[φ] N) : g.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  exact (isSemilinearBaseChange_iff g).2
    ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Base change passes along a square of isomorphisms over isomorphisms of the rings. -/
theorem IsSemilinearBaseChange.of_equiv {R' S' M' N' : Type*} [CommRing R'] [CommRing S']
    {φ' : R' →+* S'} [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module S' N']
    {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) (g' : M' →ₛₗ[φ'] N') (eR : R →+* R')
    (eS : S →+* S') (eM : M →+ M') (eN : N →+ N') (hS : Function.Surjective eS)
    (hM : Function.Surjective eM) (hN : Function.Bijective eN)
    (hφ : ∀ r, eS (φ r) = φ' (eR r)) (hMs : ∀ r m, eM (r • m) = eR r • eM m)
    (hNs : ∀ (s : S) (x : N), eN (s • x) = eS s • eN x) (h : ∀ m, eN (g m) = g' (eM m)) :
    g'.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  let := φ'.toAlgebra
  let T : S ⊗[R] M →+ S' ⊗[R'] M' := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun m => eS s ⊗ₜ[R'] eM m)
        fun a b => by rw [map_add, TensorProduct.tmul_add])
      fun a b => AddMonoidHom.ext fun m => by
        show eS (a + b) ⊗ₜ[R'] eM m = eS a ⊗ₜ[R'] eM m + eS b ⊗ₜ[R'] eM m
        rw [map_add, TensorProduct.add_tmul])
    fun r s m => by
      show eS (φ r * s) ⊗ₜ[R'] eM m = eS s ⊗ₜ[R'] eM (r • m)
      rw [hMs, TensorProduct.tmul_smul, TensorProduct.smul_tmul', map_mul, hφ]
      rfl
  have hT : Function.Surjective T := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero T⟩
    | tmul s m =>
      obtain ⟨a, rfl⟩ := hS s
      obtain ⟨b, rfl⟩ := hM m
      exact ⟨a ⊗ₜ b, rfl⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add T a b⟩
  have hcomm : ∀ x, g'.tensorLift (T x) = eN (g.tensorLift x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      show eS s • g' (eM m) = eN (s • g m)
      rw [hNs, h]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomp : Function.Bijective (g'.tensorLift ∘ T) := by
    rw [show ⇑g'.tensorLift ∘ T = eN ∘ g.tensorLift from funext hcomm]
    exact hN.comp ((isSemilinearBaseChange_iff g).1 hg)
  exact (isSemilinearBaseChange_iff g').2
    ((Function.Bijective.of_comp_iff _ ⟨hcomp.1.of_comp, hT⟩).1 hcomp)

/-- Over a base change a linear map is bijective exactly when the composite is a base change. -/
theorem IsSemilinearBaseChange.bijective_iff {N' : Type*} [AddCommGroup N'] [Module S N']
    {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) (h : N →ₗ[S] N') (g' : M →ₛₗ[φ] N')
    (hc : ∀ m, h (g m) = g' m) :
    g'.IsSemilinearBaseChange ↔ Function.Bijective h := by
  let := φ.toAlgebra
  rw [isSemilinearBaseChange_iff, ← Function.Bijective.of_comp_iff h
    ((isSemilinearBaseChange_iff g).1 hg)]
  refine Iff.of_eq (congrArg Function.Bijective (funext fun x => ?_))
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
    show s • g' m = h (s • g m)
    rw [map_smul, hc]
  | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

/-- The maps from the tensor products are natural in commutative squares. -/
theorem tensorLift_lTensor {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N']
    [Module S N'] {g : M →ₛₗ[φ] N} {g' : M' →ₛₗ[φ] N'} (f : M →ₗ[R] M') (h : N →ₗ[S] N')
    (hc : ∀ m, h (g m) = g' (f m)) :
    letI := φ.toAlgebra
    ∀ x, h (g.tensorLift x) = g'.tensorLift (f.lTensor S x) := by
  let := φ.toAlgebra
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
    show h (s • g m) = s • g' (f m)
    rw [map_smul, hc]
  | add x y hx hy => simp only [map_add, hx, hy]

section Exact

variable {M₁ M₂ M₃ M₄ M₅ N₁ N₂ N₃ N₄ N₅ : Type*}
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
  [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
  [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
  [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

/-- The five lemma: along a flat map, if four of five semilinear maps between exact sequences are
base changes, so is the middle one. -/
theorem isSemilinearBaseChange_of_exact (hφ : φ.Flat)
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄} {f₄ : M₄ →ₗ[R] M₅}
    {h₁ : N₁ →ₗ[S] N₂} {h₂ : N₂ →ₗ[S] N₃} {h₃ : N₃ →ₗ[S] N₄} {h₄ : N₄ →ₗ[S] N₅}
    {g₁ : M₁ →ₛₗ[φ] N₁} {g₂ : M₂ →ₛₗ[φ] N₂} {g₃ : M₃ →ₛₗ[φ] N₃} {g₄ : M₄ →ₛₗ[φ] N₄}
    {g₅ : M₅ →ₛₗ[φ] N₅}
    (hc₁ : ∀ x, h₁ (g₁ x) = g₂ (f₁ x)) (hc₂ : ∀ x, h₂ (g₂ x) = g₃ (f₂ x))
    (hc₃ : ∀ x, h₃ (g₃ x) = g₄ (f₃ x)) (hc₄ : ∀ x, h₄ (g₄ x) = g₅ (f₄ x))
    (hf₁ : Function.Exact f₁ f₂) (hf₂ : Function.Exact f₂ f₃) (hf₃ : Function.Exact f₃ f₄)
    (hh₁ : Function.Exact h₁ h₂) (hh₂ : Function.Exact h₂ h₃) (hh₃ : Function.Exact h₃ h₄)
    (i₁ : g₁.IsSemilinearBaseChange) (i₂ : g₂.IsSemilinearBaseChange)
    (i₄ : g₄.IsSemilinearBaseChange) (i₅ : g₅.IsSemilinearBaseChange) :
    g₃.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  rw [isSemilinearBaseChange_iff] at i₁ i₂ i₄ i₅ ⊢
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁.lTensor S).toAddMonoidHom (f₂.lTensor S).toAddMonoidHom (f₃.lTensor S).toAddMonoidHom
    (f₄.lTensor S).toAddMonoidHom h₁.toAddMonoidHom h₂.toAddMonoidHom h₃.toAddMonoidHom
    h₄.toAddMonoidHom g₁.tensorLift g₂.tensorLift g₃.tensorLift g₄.tensorLift g₅.tensorLift
    ?_ ?_ ?_ ?_ (Module.Flat.lTensor_exact S hf₁) (Module.Flat.lTensor_exact S hf₂)
    (Module.Flat.lTensor_exact S hf₃) hh₁ hh₂ hh₃ i₁.2 i₂ i₄ i₅.1
  · exact AddMonoidHom.ext (tensorLift_lTensor f₁ h₁ hc₁)
  · exact AddMonoidHom.ext (tensorLift_lTensor f₂ h₂ hc₂)
  · exact AddMonoidHom.ext (tensorLift_lTensor f₃ h₃ hc₃)
  · exact AddMonoidHom.ext (tensorLift_lTensor f₄ h₄ hc₄)

end Exact

end LinearMap
