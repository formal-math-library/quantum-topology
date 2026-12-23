import Canon.Lemmas.CategoryTheory.FibreFunctor.Bialgebra
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# The torus of a graded fibre functor

Let `F` be a monoidal functor to finite-dimensional vector spaces with decompositions
`F X = ⨁ W X a` indexed by a commutative monoid `Λ`, kept by morphisms, with tensors adding
weights and the unit of weight zero. Then there is a map of bialgebras from the coend of `F` to
`k[Λ]` through which `W X a` is the space on which the diagonalisable group of `Λ` acts by `a`.
For the Satake category and its weight functors this is the torus of the dual group.

* `CategoryTheory.FibreFunctor.gradingCoaction`: `v ↦ v ⊗ a` for `v` of weight `a`.
* `CategoryTheory.FibreFunctor.exists_torusMap`: the map of bialgebras.
-/

universe w v u t

open CategoryTheory MonoidalCategory TensorProduct DirectSum
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

noncomputable section

variable {k : Type w} [Field k] {Λ : Type t} [DecidableEq Λ]

section Grading

variable {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- The coaction of a grading: `v ↦ v ⊗ a` on the summand of degree `a`. -/
def gradingCoaction (W : Λ → Submodule k V) (hW : DirectSum.IsInternal W) :
    V →ₗ[k] V ⊗[k] AddMonoidAlgebra k Λ :=
  (DirectSum.toModule k Λ _ fun a =>
      (TensorProduct.mk k V (AddMonoidAlgebra k Λ)).flip (AddMonoidAlgebra.single a 1) ∘ₗ
        (W a).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW).symm.toLinearMap

/-- The coaction of a grading on a homogeneous vector. -/
theorem gradingCoaction_of_mem (W : Λ → Submodule k V) (hW : DirectSum.IsInternal W) {a : Λ}
    {v : V} (hv : v ∈ W a) :
    gradingCoaction W hW v = v ⊗ₜ AddMonoidAlgebra.single a 1 := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW).symm v =
      DirectSum.lof k Λ (fun a => W a) a ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of W a ⟨v, hv⟩).symm
  rw [gradingCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.toModule_lof]
  rfl

/-- Linear maps agree if they agree on homogeneous vectors. -/
theorem linearMap_ext_homogeneous {W : Λ → Submodule k V} (hW : DirectSum.IsInternal W)
    {f g : V →ₗ[k] V'} (h : ∀ a, ∀ v ∈ W a, f v = g v) : f = g := by
  have hle : (⊤ : Submodule k V) ≤ LinearMap.eqLocus f g :=
    hW.submodule_iSup_eq_top ▸ iSup_le h
  exact LinearMap.ext fun v => hle Submodule.mem_top

end Grading

variable {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} k)
  (W : ∀ X : C, Λ → Submodule k (F.obj X)) (hW : ∀ X, DirectSum.IsInternal (W X))

/-- The value of the map to the group algebra on the coefficients of one object. -/
def torusCoeff (X : C) :
    Module.Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] AddMonoidAlgebra k Λ :=
  LinearMap.mk₂ k
    (fun ξ v => TensorProduct.lid k (AddMonoidAlgebra k Λ)
      (ξ.rTensor (AddMonoidAlgebra k Λ) (gradingCoaction (W X) (hW X) v)))
    (fun ξ ξ' v => by rw [LinearMap.rTensor_add, LinearMap.add_apply, map_add])
    (fun c ξ v => by rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul])
    (fun ξ v v' => by rw [map_add, map_add, map_add])
    (fun c ξ v => by rw [map_smul, map_smul, map_smul])

theorem torusCoeff_of_mem {X : C} (ξ : Module.Dual k (F.obj X)) {a : Λ} {v : F.obj X}
    (hv : v ∈ W X a) : torusCoeff F W hW X ξ v = ξ v • AddMonoidAlgebra.single a 1 := by
  rw [torusCoeff, LinearMap.mk₂_apply, gradingCoaction_of_mem (W X) (hW X) hv,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

/-- The map from the coend to the group algebra given by a natural grading. -/
def coendToGroupAlgebra
    (hmap : ∀ (X Y : C) (f : X ⟶ Y) (a : Λ), ∀ v ∈ W X a, (F.map f).hom v ∈ W Y a) :
    CoendCoalgebra F →ₗ[k] AddMonoidAlgebra k Λ :=
  coendLift F (torusCoeff F W hW) fun X Y f η v => by
    have h : torusCoeff F W hW X (η ∘ₗ (F.map f).hom) =
        torusCoeff F W hW Y η ∘ₗ (F.map f).hom :=
      linearMap_ext_homogeneous (hW X) fun a x hx => by
        rw [LinearMap.comp_apply, torusCoeff_of_mem F W hW _ hx,
          torusCoeff_of_mem F W hW _ (hmap X Y f a x hx), LinearMap.comp_apply]
    exact LinearMap.congr_fun h v

theorem coendToGroupAlgebra_coendMk
    (hmap : ∀ (X Y : C) (f : X ⟶ Y) (a : Λ), ∀ v ∈ W X a, (F.map f).hom v ∈ W Y a)
    {X : C} (ξ : Module.Dual k (F.obj X)) {a : Λ} {v : F.obj X} (hv : v ∈ W X a) :
    coendToGroupAlgebra F W hW hmap (coendMk F X (ξ ⊗ₜ v)) =
      ξ v • AddMonoidAlgebra.single a 1 := by
  rw [coendToGroupAlgebra, coendLift_coendMk, torusCoeff_of_mem F W hW ξ hv]

variable [AddCommMonoid Λ] [MonoidalCategory C] [F.Monoidal] [∀ X, Module.Finite k (F.obj X)]

/-- **The torus of a graded fibre functor.** An additive natural grading of a fibre functor is
the action of the diagonalisable group of the grading monoid through a map of bialgebras. -/
theorem exists_torusMap
    (hW : ∀ X, DirectSum.IsInternal (W X))
    (hmap : ∀ (X Y : C) (f : X ⟶ Y) (a : Λ), ∀ v ∈ W X a, (F.map f).hom v ∈ W Y a)
    (hμ : ∀ (X Y : C) (a b : Λ), ∀ v ∈ W X a, ∀ w' ∈ W Y b,
      tensorImage F X Y v w' ∈ W (X ⊗ Y) (a + b))
    (hone : unitVector F ∈ W (𝟙_ C) 0) :
    ∃ φ : CoendCoalgebra F →ₐc[k] AddMonoidAlgebra k Λ, ∀ (X : C) (a : Λ), ∀ v ∈ W X a,
      (φ : CoendCoalgebra F →ₗ[k] AddMonoidAlgebra k Λ).lTensor (F.obj X) (coendCoact F X v) =
        v ⊗ₜ AddMonoidAlgebra.single a 1 := by
  let g := coendToGroupAlgebra F W hW hmap
  have hg : ∀ {X : C} (ξ : Module.Dual k (F.obj X)) {a : Λ} {v : F.obj X}, v ∈ W X a →
      g (coendMk F X (ξ ⊗ₜ v)) = ξ v • AddMonoidAlgebra.single a 1 :=
    @fun X ξ a v hv => coendToGroupAlgebra_coendMk F W hW hmap ξ hv
  have hcoact : ∀ (X : C) (a : Λ), ∀ v ∈ W X a,
      g.lTensor (F.obj X) (coendCoact F X v) = v ⊗ₜ AddMonoidAlgebra.single a 1 := fun X a v hv =>
    tensor_ext_of_dual fun ξ => by
      rw [lid_rTensor_lTensor, lid_rTensor_coendCoact, hg ξ hv, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul]
  have hone' : g 1 = 1 := by
    rw [coend_one_eq, hg _ hone, unitDual_unitVector, one_smul]
    rfl
  have hmul : ∀ a b, g (a * b) = g a * g b := fun a b => by
    have h : (coendMulMap F).compr₂ g =
        (LinearMap.mul k (AddMonoidAlgebra k Λ)).compl₁₂ g g :=
      coend_linearMap_ext fun X ξ v => coend_linearMap_ext fun Y η w' => by
        change g (coendMk F X (ξ ⊗ₜ v) * coendMk F Y (η ⊗ₜ w')) =
          g (coendMk F X (ξ ⊗ₜ v)) * g (coendMk F Y (η ⊗ₜ w'))
        rw [coendMk_mul]
        let L : F.obj X →ₗ[k] F.obj Y →ₗ[k] AddMonoidAlgebra k Λ :=
          (tensorImage F X Y).compr₂ (g ∘ₗ coendCoeff F (X ⊗ Y) (dualTensorImage F X Y ξ η))
        let R : F.obj X →ₗ[k] F.obj Y →ₗ[k] AddMonoidAlgebra k Λ :=
          (LinearMap.mul k (AddMonoidAlgebra k Λ)).compl₁₂ (g ∘ₗ coendCoeff F X ξ)
            (g ∘ₗ coendCoeff F Y η)
        have hLR : L = R := linearMap_ext_homogeneous (hW X) fun a x hx =>
          linearMap_ext_homogeneous (hW Y) fun b y hy => by
            change g (coendMk F (X ⊗ Y) (dualTensorImage F X Y ξ η ⊗ₜ tensorImage F X Y x y)) =
              g (coendMk F X (ξ ⊗ₜ x)) * g (coendMk F Y (η ⊗ₜ y))
            rw [hg _ (hμ X Y a b x hx y hy), hg _ hx, hg _ hy, dualTensorImage_tensorImage,
              smul_mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul]
        exact LinearMap.congr_fun (LinearMap.congr_fun hLR v) w'
    exact LinearMap.congr_fun (LinearMap.congr_fun h a) b
  have hcounit : Coalgebra.counit ∘ₗ g = Coalgebra.counit := coend_linearMap_ext fun X ξ v => by
    have h : (Coalgebra.counit ∘ₗ g) ∘ₗ coendCoeff F X ξ =
        coendCounit F ∘ₗ coendCoeff F X ξ :=
      linearMap_ext_homogeneous (hW X) fun a x hx => by
        simp only [LinearMap.comp_apply, coendCoeff_apply]
        rw [hg ξ hx, coendCounit_coendMk, map_smul, AddMonoidAlgebra.counit_single]
        simp
    exact LinearMap.congr_fun h v
  have hcomul : TensorProduct.map g g ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ g :=
    coend_linearMap_ext fun X ξ v => by
      have h : (TensorProduct.map g g ∘ₗ coendComul F) ∘ₗ coendCoeff F X ξ =
          (Coalgebra.comul ∘ₗ g) ∘ₗ coendCoeff F X ξ :=
        linearMap_ext_homogeneous (hW X) fun a x hx => by
          simp only [LinearMap.comp_apply, coendCoeff_apply]
          rw [coendComul_coendMk, hg ξ hx, map_smul, AddMonoidAlgebra.comul_single,
            ← LinearMap.comp_apply (TensorProduct.map g g) (LinearMap.rTensor _ _)]
          rw [LinearMap.map_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
            hcoact X a x hx, LinearMap.rTensor_tmul, LinearMap.comp_apply, coendCoeff_apply,
            hg ξ hx, ← TensorProduct.smul_tmul']
          simp
      exact LinearMap.congr_fun h v
  exact ⟨BialgHom.ofAlgHom (AlgHom.ofLinearMap g hone' hmul)
    (AlgHom.toLinearMap_injective hcounit) (AlgHom.toLinearMap_injective hcomul), hcoact⟩

end

end CategoryTheory.FibreFunctor
