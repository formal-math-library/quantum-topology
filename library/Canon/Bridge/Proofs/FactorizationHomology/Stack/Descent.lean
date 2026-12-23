/-
Descent of modules along a flat map of rings, with the descent data given by semilinear maps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.ScalarExtension
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Descent of modules

Let `B` be a flat `R`-algebra and `N` a `B`-module with descent data: a module `N₂` over
`B ⊗ B` that is the extension of scalars of `N` along both inclusions, and a module `N₃` over
`B ⊗ B ⊗ B` compatible with them.  Then `N` is the extension of scalars of the `R`-module of
elements whose two images in `N₂` agree.

## Main results

* `bijective_lift_includeRight`: an extension of scalars along `B → A ⊗ B` is `A ⊗ N`;
* `isScalarExtension_descent`: effective descent.
-/

open TensorProduct

universe u

noncomputable section

namespace FactorizationHomology.Bridge

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

section IncludeRight

variable {N : Type u} [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
  {P : Type u} [AddCommGroup P] [Module (A ⊗[R] B) P]
  (j : N →ₛₗ[(Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom] P)

/-- The map `a ⊗ n ↦ (a ⊗ 1) • j n`. -/
def tensorLift : A ⊗[R] N →+ P :=
  liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun n => (a ⊗ₜ[R] (1 : B)) • j n)
        fun n n' => by rw [map_add, smul_add])
      fun a a' => AddMonoidHom.ext fun n => by simp [add_tmul, add_smul])
    fun r a n => by
      show ((r • a) ⊗ₜ[R] (1 : B)) • j n = (a ⊗ₜ[R] (1 : B)) • j (r • n)
      rw [← algebraMap_smul B r n, j.map_smulₛₗ, smul_smul]
      congr 1
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.TensorProduct.tmul_mul_tmul]

@[simp]
theorem tensorLift_tmul (a : A) (n : N) : tensorLift j (a ⊗ₜ n) = (a ⊗ₜ[R] (1 : B)) • j n :=
  rfl

/-- An extension of scalars along `B → A ⊗ B` is the tensor product with `A`. -/
theorem bijective_lift_includeRight (hj : IsScalarExtension j) :
    Function.Bijective (tensorLift j) := by
  let act : A ⊗[R] B →ₐ[R] Module.End R (A ⊗[R] N) :=
    Algebra.TensorProduct.lift
      ((Algebra.lsmul R R (A ⊗[R] N) : A →ₐ[R] Module.End R (A ⊗[R] N)))
      ((Module.End.lTensorAlgHom R N A).comp (Algebra.lsmul R R N))
      fun a b => LinearMap.ext fun x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a' n =>
          show a • (a' ⊗ₜ[R] (b • n) : A ⊗[R] N) = (a • a') ⊗ₜ[R] (b • n)
          rw [smul_tmul']
  let : Module (A ⊗[R] B) (A ⊗[R] N) := Module.compHom _ act.toRingHom
  have hact : ∀ (a : A) (b : B) (a' : A) (n : N),
      (a ⊗ₜ[R] b) • (a' ⊗ₜ[R] n) = (a * a') ⊗ₜ[R] (b • n) := fun a b a' n => by
    show act (a ⊗ₜ[R] b) (a' ⊗ₜ[R] n) = _
    show a • (a' ⊗ₜ[R] (b • n) : A ⊗[R] N) = (a * a') ⊗ₜ[R] (b • n)
    rw [smul_tmul', smul_eq_mul]
  let g : N →ₛₗ[(Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom]
      A ⊗[R] N :=
    { toFun := fun n => 1 ⊗ₜ n
      map_add' := tmul_add 1
      map_smul' := fun b n => by
        show (1 : A) ⊗ₜ[R] (b • n) = ((1 : A) ⊗ₜ[R] b) • ((1 : A) ⊗ₜ[R] n)
        rw [hact, one_mul] }
  obtain ⟨h, hh, -⟩ := hj (ModuleCat.of (A ⊗[R] B) (A ⊗[R] N)) g
  let L : A ⊗[R] N →ₗ[A ⊗[R] B] P :=
    { toFun := tensorLift j
      map_add' := map_add _
      map_smul' := fun t x => by
        simp only [RingHom.id_apply]
        induction t using TensorProduct.induction_on with
        | zero => simp [zero_smul (A ⊗[R] B)]
        | add s t hs ht => simp only [add_smul, map_add, hs, ht]
        | tmul a b =>
          induction x using TensorProduct.induction_on with
          | zero => simp [smul_zero (a ⊗ₜ[R] b)]
          | add x y hx hy => simp only [smul_add, map_add, hx, hy]
          | tmul a' n =>
            rw [hact, tensorLift_tmul, tensorLift_tmul, j.map_smulₛₗ, smul_smul, smul_smul]
            congr 1
            simp }
  have h₁ : ∀ x, h (L x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a n =>
      show h ((a ⊗ₜ[R] (1 : B)) • j n) = _
      rw [map_smul, hh]
      show (a ⊗ₜ[R] (1 : B)) • ((1 : A) ⊗ₜ[R] n) = _
      rw [hact, mul_one, one_smul]
  have h₂ : L.comp h = LinearMap.id := hj.hom_ext fun n => by
    show tensorLift j (h (j n)) = j n
    rw [hh]
    show tensorLift j ((1 : A) ⊗ₜ[R] n) = j n
    rw [tensorLift_tmul, ← Algebra.TensorProduct.one_def, one_smul]
  exact ⟨Function.LeftInverse.injective h₁,
    Function.RightInverse.surjective (LinearMap.congr_fun h₂)⟩

end IncludeRight

open Algebra.TensorProduct (includeLeft includeRight)

/-- The map `B ⊗ B → B ⊗ B ⊗ B` that omits the first factor. -/
def omitFirst (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B :=
  Algebra.TensorProduct.map includeRight (AlgHom.id R B)

/-- The map `B ⊗ B → B ⊗ B ⊗ B` that omits the middle factor. -/
def omitSecond (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B :=
  Algebra.TensorProduct.map includeLeft (AlgHom.id R B)

variable [Module.Flat R B] {N : Type u} [AddCommGroup N] [Module R N] [Module B N]
  [IsScalarTower R B N] {N₂ : Type u} [AddCommGroup N₂] [Module (B ⊗[R] B) N₂]
  {N₃ : Type u} [AddCommGroup N₃] [Module ((B ⊗[R] B) ⊗[R] B) N₃]

/-- Effective descent: if `N` has descent data along the flat map `R → B`, the `R`-submodule of
the elements with equal images has `N` as extension of scalars. -/
theorem isScalarExtension_descent
    (j₀ : N →ₛₗ[(includeLeft : B →ₐ[R] B ⊗[R] B).toRingHom] N₂)
    (j₁ : N →ₛₗ[(includeRight : B →ₐ[R] B ⊗[R] B).toRingHom] N₂)
    (hj₁ : IsScalarExtension j₁)
    (ε : N₂ →ₛₗ[(Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).toRingHom] N)
    (hε₀ : ∀ n, ε (j₀ n) = n) (hε₁ : ∀ n, ε (j₁ n) = n)
    (i₁ : N → N₃) (i₂ : N → N₃)
    (i₃ : N →ₛₗ[(includeRight : B →ₐ[R] (B ⊗[R] B) ⊗[R] B).toRingHom] N₃)
    (hi₃ : IsScalarExtension i₃)
    (k₁₂ : N₂ →ₛₗ[(includeLeft : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B).toRingHom] N₃)
    (k₁₃ : N₂ →ₛₗ[(omitSecond R B).toRingHom] N₃)
    (k₂₃ : N₂ →ₛₗ[(omitFirst R B).toRingHom] N₃)
    (h₁₂ : ∀ n, k₁₂ (j₀ n) = i₁ n) (h₁₂' : ∀ n, k₁₂ (j₁ n) = i₂ n)
    (h₁₃ : ∀ n, k₁₃ (j₀ n) = i₁ n) (h₁₃' : ∀ n, k₁₃ (j₁ n) = i₃ n)
    (h₂₃ : ∀ n, k₂₃ (j₀ n) = i₂ n) (h₂₃' : ∀ n, k₂₃ (j₁ n) = i₃ n)
    (M : Submodule R N) (hM : ∀ n, n ∈ M ↔ j₀ n = j₁ n)
    (g : M →ₛₗ[algebraMap R B] N) (hg : ∀ m : M, g m = m) : IsScalarExtension g := by
  let e := AddEquiv.ofBijective _ (bijective_lift_includeRight j₁ hj₁)
  have he : ∀ x, tensorLift j₁ (e.symm x) = x := e.apply_symm_apply
  have hlin : ∀ (b : B) (x : B ⊗[R] N),
      tensorLift j₁ (b • x) = (b ⊗ₜ[R] (1 : B)) • tensorLift j₁ x := fun b x => by
    induction x using TensorProduct.induction_on with
    | zero => simp [smul_zero (b ⊗ₜ[R] (1 : B))]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul a n => simp [smul_tmul', smul_smul]
  let θ : N →ₗ[B] B ⊗[R] N :=
    { toFun := fun n => e.symm (j₀ n)
      map_add' := fun n n' => by simp only [map_add]
      map_smul' := fun b n => e.injective (by
        show tensorLift j₁ (e.symm (j₀ (b • n))) = tensorLift j₁ (b • e.symm (j₀ n))
        rw [hlin, he, he, j₀.map_smulₛₗ]
        rfl) }
  let μ : B ⊗[R] N →ₗ[B] N := (LinearMap.id : N →ₗ[R] N).liftBaseChange B
  have hμ : ∀ x, μ x = ε (tensorLift j₁ x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero μ, map_zero (tensorLift j₁)]; exact (map_zero ε).symm
    | add x y hx hy => rw [map_add μ, map_add (tensorLift j₁), hx, hy]; exact (map_add ε _ _).symm
    | tmul b n =>
      rw [tensorLift_tmul, ε.map_smulₛₗ, hε₁]
      show μ (b ⊗ₜ[R] n) = (Algebra.TensorProduct.lmul' R (b ⊗ₜ[R] (1 : B))) • n
      simp [μ]
  have hμθ : ∀ n, μ (θ n) = n := fun n => by
    rw [hμ]
    exact (congrArg ε (he _)).trans (hε₀ n)
  let d₀ : N →ₗ[R] B ⊗[R] N := θ.restrictScalars R
  let d₁ : N →ₗ[R] B ⊗[R] N := TensorProduct.mk R B N 1
  have hd : M = LinearMap.eqLocus d₀ d₁ := Submodule.ext fun n => by
    rw [hM, LinearMap.mem_eqLocus]
    constructor
    · intro h
      refine e.injective ?_
      show tensorLift j₁ (e.symm (j₀ n)) = tensorLift j₁ ((1 : B) ⊗ₜ[R] n)
      rw [he, tensorLift_tmul, ← Algebra.TensorProduct.one_def, one_smul, h]
    · intro h
      have := congrArg (tensorLift j₁) h
      change tensorLift j₁ (e.symm (j₀ n)) = tensorLift j₁ ((1 : B) ⊗ₜ[R] n) at this
      rwa [he, tensorLift_tmul, ← Algebra.TensorProduct.one_def, one_smul] at this
  -- cocycle
  let Ψ : B ⊗[R] (B ⊗[R] N) → N₃ := fun x =>
    tensorLift i₃ ((TensorProduct.assoc R B B N).symm x)
  have hΨ : Function.Injective Ψ := (bijective_lift_includeRight i₃ hi₃).injective.comp
    (TensorProduct.assoc R B B N).symm.injective
  have Ψzero : Ψ 0 = 0 :=
    (congrArg (tensorLift i₃) (map_zero _)).trans (map_zero _)
  have Ψadd : ∀ x y, Ψ (x + y) = Ψ x + Ψ y := fun x y =>
    (congrArg (tensorLift i₃) (map_add _ x y)).trans (map_add _ _ _)
  have Ψtmul : ∀ (b c : B) (n : N), Ψ (b ⊗ₜ[R] (c ⊗ₜ[R] n)) =
      ((b ⊗ₜ[R] c) ⊗ₜ[R] (1 : B)) • i₃ n := fun b c n => rfl
  have k13 : ∀ y : B ⊗[R] N, Ψ (d₁.lTensor B y) = k₁₃ (tensorLift j₁ y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero (d₁.lTensor B), Ψzero, map_zero (tensorLift j₁)]; exact (map_zero k₁₃).symm
    | add x y hx hy =>
      rw [map_add (d₁.lTensor B), Ψadd, hx, hy, map_add (tensorLift j₁)]
      exact (map_add k₁₃ _ _).symm
    | tmul b n =>
      rw [LinearMap.lTensor_tmul, tensorLift_tmul, k₁₃.map_smulₛₗ, h₁₃']
      exact Ψtmul b 1 n
  have k23 : ∀ (b : B) (y : B ⊗[R] N),
      Ψ (b ⊗ₜ y) = ((b ⊗ₜ[R] (1 : B)) ⊗ₜ[R] (1 : B)) • k₂₃ (tensorLift j₁ y) := fun b y => by
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [tmul_zero, Ψzero, map_zero (tensorLift j₁), show k₂₃ (0 : N₂) = 0 from map_zero k₂₃,
        smul_zero]
    | add x y hx hy =>
      rw [tmul_add, Ψadd, hx, hy, map_add (tensorLift j₁),
        show k₂₃ (tensorLift j₁ x + tensorLift j₁ y) = _ from map_add k₂₃ _ _, smul_add]
    | tmul c n =>
      rw [tensorLift_tmul, k₂₃.map_smulₛₗ, h₂₃', smul_smul, Ψtmul]
      congr 1
      show _ = ((b ⊗ₜ[R] (1 : B)) ⊗ₜ[R] (1 : B)) *
        (((1 : B) ⊗ₜ[R] c) ⊗ₜ[R] (1 : B))
      simp
  have k12 : ∀ y : B ⊗[R] N, Ψ (d₀.lTensor B y) = k₁₂ (tensorLift j₁ y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero (d₀.lTensor B), Ψzero, map_zero (tensorLift j₁)]; exact (map_zero k₁₂).symm
    | add x y hx hy =>
      rw [map_add (d₀.lTensor B), Ψadd, hx, hy, map_add (tensorLift j₁)]
      exact (map_add k₁₂ _ _).symm
    | tmul b n =>
      rw [LinearMap.lTensor_tmul, k23]
      show _ • k₂₃ (tensorLift j₁ (e.symm (j₀ n))) = _
      rw [he, h₂₃, tensorLift_tmul, k₁₂.map_smulₛₗ, h₁₂']
      rfl
  have hcoc : ∀ n, d₀.lTensor B (θ n) = d₁.lTensor B (θ n) := fun n => hΨ (by
    rw [k12, k13]
    show k₁₂ (tensorLift j₁ (e.symm (j₀ n))) = k₁₃ (tensorLift j₁ (e.symm (j₀ n)))
    rw [he, h₁₂, h₁₃])
  subst hd
  refine isScalarExtension_of_bijective_lift (A := R) ?_
  have hsub : ∀ x : B ⊗[R] LinearMap.eqLocus d₀ d₁,
      (LinearMap.eqLocus d₀ d₁).subtype.lTensor B x =
        θ ((asLinearMap g).liftBaseChange B x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      have hm : θ (m : N) = (1 : B) ⊗ₜ[R] (m : N) := m.2
      simp [asLinearMap, hg, hm, smul_tmul']
  refine ⟨fun x y hxy => ?_, fun n => ?_⟩
  · refine Module.Flat.lTensor_preserves_injective_linearMap _
      (LinearMap.eqLocus d₀ d₁).injective_subtype ?_
    rw [hsub, hsub, hxy]
  · have hmem : θ n ∈ LinearMap.eqLocus (AlgebraTensorModule.lTensor B B d₀)
        (AlgebraTensorModule.lTensor B B d₁) := hcoc n
    rw [Module.Flat.eqLocus_lTensor_eq] at hmem
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, ?_⟩
    have e₁ : θ ((asLinearMap g).liftBaseChange B x) = θ n := (hsub x).symm.trans hx
    exact (hμθ _).symm.trans ((congrArg μ e₁).trans (hμθ n))

end FactorizationHomology.Bridge
