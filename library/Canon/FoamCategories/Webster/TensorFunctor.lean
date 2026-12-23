import Canon.GradedModule.Restriction
import Canon.GradedModule.RightTensor
import Canon.Lemmas.LinearAlgebra.TensorGrading
import Canon.GradedModule.GradedBimoduleCat
import Canon.Lemmas.GradedModule.LinearMaps
import Canon.Lemmas.GradedModule.TensorGrading

/-!
# Tensoring graded left modules with a bimodule

Webster works with right modules over his diagrammatic algebras and tensors them with bimodules
of diagrams. The graded modules of this library are left modules, which are right modules through
an anti-automorphism of the algebra, the reflection of diagrams. This file carries the functor
`M ↦ M ⊗ P` of a graded bimodule `P` through such reflections, and reads a graded left module
over `A ⊗ B` as an `A`-`B`-bimodule.

## Main definitions

* `FoamCat.Webster.toRight`, `FoamCat.Webster.toLeft`: left modules as right modules and back.
* `FoamCat.Webster.bimoduleOfLeft`: a left module over `A ⊗ B` as an `A`-`B`-bimodule.
* `FoamCat.Webster.bimoduleOfLeftSwap`: the same with the sides exchanged.
* `FoamCat.Webster.bimoduleFunctor`: the functor of a bimodule on left modules.
* `FoamCat.Webster.finiteBimoduleFunctor`: its restriction to finite-dimensional modules.
-/

universe u v

open CategoryTheory MulOpposite
open scoped TensorProduct

namespace FoamCat.Webster

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- A graded left module as a graded right module through a degree-preserving anti-homomorphism
`φ`: the element `a` acts on the right as `φ a` on the left. -/
noncomputable def toRight (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n) :
    GradedModuleCatB 𝒜 ⥤ RightGradedModuleCat 𝒜 ℤ where
  obj M :=
    { carrier := M
      isModule := Module.compHom M (AlgHom.opComm φ).toRingHom
      deg := M.deg
      isInternal := M.isInternal
      smul_mem := fun {n z a m} ha hm => by
        have h := M.smul_mem (hφ n a ha) hm
        rw [add_comm] at h
        rw [Int.cast_id]
        exact h }
  map {M N} f :=
    letI : Module Aᵐᵒᵖ M := Module.compHom M (AlgHom.opComm φ).toRingHom
    letI : Module Aᵐᵒᵖ N := Module.compHom N (AlgHom.opComm φ).toRingHom
    ⟨({ toFun := f.1, map_add' := map_add f.1,
        map_smul' := fun a x => map_smul f.1 ((AlgHom.opComm φ) a) x } : M →ₗ[Aᵐᵒᵖ] N), f.2⟩

/-- A graded right module as a graded left module through a degree-preserving anti-homomorphism
`ψ`: the element `b` acts on the left as `ψ b` on the right. -/
noncomputable def toLeft (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n) :
    RightGradedModuleCat ℬ ℤ ⥤ GradedModuleCatB ℬ where
  obj M :=
    { carrier := M
      isModule := Module.compHom M ψ.toRingHom
      deg := M.deg
      isInternal := M.isInternal
      smul_mem := fun {i j b m} hb hm => by
        have h := M.smul_mem (hψ i b hb) hm
        rw [Int.cast_id, add_comm] at h
        exact h }
  map {M N} f :=
    letI : Module B M := Module.compHom M ψ.toRingHom
    letI : Module B N := Module.compHom N ψ.toRingHom
    ⟨({ toFun := f.1, map_add' := map_add f.1,
        map_smul' := fun b x => map_smul f.1 (ψ b) x } : M →ₗ[B] N), f.2⟩

/-- A graded left module `N` over `A ⊗ B` as a graded `A`-`B`-bimodule: `a` acts on the left as
`a ⊗ 1` and `b` on the right as `1 ⊗ ψ b`. -/
noncomputable def bimoduleOfLeft (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) :
    RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ where
  carrier := N
  isLeftModule := Module.compHom N (Algebra.TensorProduct.includeLeftRingHom :
    A →+* A ⊗[k] B)
  isRightModule := Module.compHom N
    ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).comp
      (AlgHom.opComm ψ)).toRingHom
  smulComm :=
    letI := Module.compHom N (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] B)
    letI := Module.compHom N
      ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).comp
        (AlgHom.opComm ψ)).toRingHom
    ⟨fun a b p => by
      show (a ⊗ₜ[k] (1 : B)) • (((1 : A) ⊗ₜ[k] (AlgHom.opComm ψ b)) • (p : N)) =
        ((1 : A) ⊗ₜ[k] (AlgHom.opComm ψ b)) • ((a ⊗ₜ[k] (1 : B)) • (p : N))
      rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]⟩
  central r p := by
    show (algebraMap k A r ⊗ₜ[k] (1 : B)) • (p : N) =
      ((1 : A) ⊗ₜ[k] (AlgHom.opComm ψ (op (algebraMap k B r)))) • (p : N)
    rw [← MulOpposite.algebraMap_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  deg := N.deg
  isInternal := N.isInternal
  smul_mem {n z a p} ha hp := by
    rw [Int.cast_id]
    refine N.smul_mem (a := a ⊗ₜ[k] (1 : B)) ?_ hp
    simpa using Submodule.tmul_mem_tensorGrading ha (SetLike.GradedOne.one_mem (A := ℬ))
  op_smul_mem {n z b p} hb hp := by
    rw [Int.cast_id, add_comm]
    refine N.smul_mem (a := (1 : A) ⊗ₜ[k] unop (ψ b)) ?_ hp
    simpa using Submodule.tmul_mem_tensorGrading (SetLike.GradedOne.one_mem (A := 𝒜)) (hψ n b hb)
  algebraMap_smul_mem r {z p} hp := by
    have h := N.smul_mem (Submodule.tmul_mem_tensorGrading (SetLike.algebraMap_mem_graded 𝒜 r)
      (SetLike.GradedOne.one_mem (A := ℬ))) hp
    rw [add_zero, zero_add] at h
    exact h

/-- A graded left module `N` over `A ⊗ B` as a graded `B`-`A`-bimodule: `b` acts on the left as
`1 ⊗ b` and `a` on the right as `φ a ⊗ 1`. -/
noncomputable def bimoduleOfLeftSwap (φ : A →ₐ[k] Aᵐᵒᵖ)
    (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) :
    RightGradedModuleCat.GradedBimodule ℬ 𝒜 ℤ :=
  bimoduleOfLeft φ hφ
    (GradedModuleCatB.restrictObj
      (Algebra.TensorProduct.comm k B A).toAlgHom.toRingHom.toNonUnitalRingHom
      (fun _ _ ha => Submodule.comm_mem_tensorGrading ha) N)

/-- The functor `M ↦ M ⊗_A P` of a graded bimodule on graded left modules, read as right modules
through the reflections `φ` of `A` and `ψ` of `B`. -/
noncomputable def bimoduleFunctor (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) :
    GradedModuleCatB 𝒜 ⥤ GradedModuleCatB ℬ :=
  toRight φ hφ ⋙ P.tensor ⋙ toLeft ψ hψ

instance bimoduleFunctor_additive (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) :
    (bimoduleFunctor φ hφ ψ hψ P).Additive :=
  haveI : (toRight φ hφ).Additive := ⟨fun {_ _ _ _} => Subtype.ext (LinearMap.ext fun _ => rfl)⟩
  haveI : (toLeft ψ hψ).Additive := ⟨fun {_ _ _ _} => Subtype.ext (LinearMap.ext fun _ => rfl)⟩
  inferInstanceAs (toRight φ hφ ⋙ P.tensor ⋙ toLeft ψ hψ).Additive

section Finite

variable (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)

open RightGradedModuleCat.GradedBimodule in
/-- The tensor product of a finite-dimensional module with a finite-dimensional bimodule has
finite dimension. -/
theorem isFiniteDimensional_bimoduleFunctor
    [hP : Module.Finite k (RestrictScalars k A P.carrier)] (M : GradedModuleCatB 𝒜)
    (hM : GradedModuleCatB.isFiniteDimensional k 𝒜 M) :
    GradedModuleCatB.isFiniteDimensional k ℬ ((bimoduleFunctor φ hφ ψ hψ P).obj M) := by
  classical
  let T := (bimoduleFunctor φ hφ ψ hψ P).obj M
  let _ : Module k T := Module.compHom T (algebraMap k B)
  let _ : Module k M := Module.compHom M (algebraMap k A)
  let _ : Module k P.carrier := Module.compHom P.carrier (algebraMap k A)
  have : Module.Finite k M := hM
  have : Module.Finite k P.carrier := hP
  let t : M →+ P.carrier →+ T := tmulHom (M := ((toRight φ hφ).obj M : Type u))
  have hr : ∀ (r : k) (m : M) (p : P.carrier),
      r • t m p = t m (algebraMap k A r • p) ∧ t (algebraMap k A r • m) p = r • t m p := by
    intro r m p
    have h1 : r • t m p = t m (algebraMap k A r • p) := by
      show rightAct (A := A) (ψ (algebraMap k B r)) (t m p) = _
      rw [AlgHom.commutes, MulOpposite.algebraMap_apply]
      exact (rightAct_tmul _ _ _).trans (congrArg (t m) (P.central r p).symm)
    refine ⟨h1, ?_⟩
    rw [h1]
    have h2 := tmulHom_smul (M := ((toRight φ hφ).obj M : Type u)) m (algebraMap k A r) p
    refine Eq.trans (congrArg (fun x : M => t x p) ?_) h2
    show algebraMap k A r • m = (AlgHom.opComm φ (op (algebraMap k A r))) • m
    rw [← MulOpposite.algebraMap_apply, AlgHom.commutes]
  let f : M →ₗ[k] P.carrier →ₗ[k] T :=
    LinearMap.mk₂ k (fun m p => t m p) (fun m m' p => by simp) (fun r m p => (hr r m p).2)
      (fun m p p' => map_add _ _ _) (fun r m p => ((hr r m p).1).symm)
  refine (Module.Finite.of_surjective (TensorProduct.lift f) fun x => ?_ : Module.Finite k T)
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul m p => exact ⟨(show M from m) ⊗ₜ[k] p, TensorProduct.lift.tmul (f' := f) (show M from m) p⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨u + w, by rw [map_add, hu, hw]; exact (map_add _ a b).symm⟩

/-- The functor `M ↦ M ⊗_A P` of a finite-dimensional graded bimodule on finite-dimensional
graded modules. -/
noncomputable def finiteBimoduleFunctor [Module.Finite k (RestrictScalars k A P.carrier)] :
    (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory ⥤
      (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ bimoduleFunctor φ hφ ψ hψ P)
    fun M => isFiniteDimensional_bimoduleFunctor φ hφ ψ hψ P M.obj M.property

instance finiteBimoduleFunctor_additive [Module.Finite k (RestrictScalars k A P.carrier)] :
    (finiteBimoduleFunctor φ hφ ψ hψ P).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    ((bimoduleFunctor φ hφ ψ hψ P).map_add (f := f.hom) (g := g.hom))

omit [GradedAlgebra 𝒜] in
include hψ in
/-- The degrees of a finite-dimensional graded bimodule are bounded below. -/
theorem exists_deg_eq_bot [hP : Module.Finite k (RestrictScalars k A P.carrier)] :
    ∃ r : ℤ, ∀ b : ℤ, b < r → P.deg b = ⊥ := by
  let N : GradedModuleCatB ℬ := (toLeft ψ hψ).obj P.toRight
  let _ : Module k P.carrier := Module.compHom P.carrier (algebraMap k A)
  let _ : Module k N := Module.compHom N (algebraMap k B)
  have hr : ∀ (r : k) (p : P.carrier), r • p = (r • (show N from p) : N) := fun r p => by
    refine (P.central r p).trans ?_
    show op (algebraMap k B r) • p = ψ (algebraMap k B r) • p
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply]
  have : Module.Finite k P.carrier := hP
  have : Module.Finite k (RestrictScalars k B N) :=
    (Module.Finite.of_surjective
      ({ toFun := fun p : P.carrier => (show N from p)
         map_add' := fun _ _ => rfl
         map_smul' := hr } : P.carrier →ₗ[k] N)
      (fun x => ⟨x, rfl⟩) : Module.Finite k N)
  obtain ⟨S, hS⟩ := GradedModuleCatB.exists_degree_bound N
  obtain ⟨r, hrS⟩ : ∃ r : ℤ, ∀ n ∈ S, r ≤ n := S.bddBelow
  refine ⟨r, fun b hb => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
  rw [← hS x]
  refine Finset.sum_eq_zero fun n hn => GradedModule.component_of_mem_ne N.isInternal hx ?_
  have := hrS n hn
  omega

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- A degree of `M ⊗_A P` vanishes when every degree of `M` that it meets in `P` vanishes. -/
theorem tensorDeg_eq_bot (M : RightGradedModuleCat 𝒜 ℤ) (z : ℤ)
    (h : ∀ a b : ℤ, a + b = z → M.deg a = ⊥ ∨ P.deg b = ⊥) :
    RightGradedModuleCat.GradedBimodule.tensorDeg P M z = ⊥ := by
  refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
  rintro _ ⟨a, b, m, hm, p, hp, hab, rfl⟩
  rcases h a b hab with h | h
  · rw [h, AddSubgroup.mem_bot] at hm
    subst hm
    simp
  · rw [h, AddSubgroup.mem_bot] at hp
    subst hp
    simp

end Finite

end FoamCat.Webster
