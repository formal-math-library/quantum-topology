/-
Graded vector spaces as the representations of a torus.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepPresentable
import Canon.Lemmas.QuantumGroup.FrobeniusTorusExample
import Canon.Lemmas.QuantumGroup.RepFd.InternalSum

/-!
# Graded vector spaces

The representations of the multiplicative group are the complex vector spaces graded by the
integers.  Their tensor product is symmetric, by the exchange of the factors.

* `GradedShift.Graded`: this category; `GradedShift.graded` is the same, as a locally presentable
  linear category.
* `GradedShift.ofDegree`: linear maps that preserve the degrees are morphisms.
* `GradedShift.lin_braiding_tmul`: the braiding exchanges the factors.
* `GradedShift.inDegree n M`: the vector space `M` in degree `n`.
* `GradedShift.ofUnit`: a vector of degree `0` as a map out of the unit.
-/

open CategoryTheory Limits MonoidalCategory QuantumGroup TensorProduct FurtherNotions.ModuliAlgebra

noncomputable section

namespace FactorizationHomology.GradedShift

/-- The complex vector spaces graded by the integers, as the representations of the
multiplicative group. -/
abbrev Graded : Type 1 :=
  LocallyFiniteLusztigRep (ReductiveDatum.torus ℤ) ℂ (1 : ℂˣ)

variable {X Y Z : Graded}

/-- A linear map that preserves the degrees is a morphism. -/
def ofDegree (f : X.obj.V →ₗ[ℂ] Y.obj.V)
    (hf : ∀ n, ∀ v ∈ X.obj.weight n, f v ∈ Y.obj.weight n) : X ⟶ Y :=
  ObjectProperty.homMk ⟨f, Hopf.isRepHom_of_adjoin_eq_top
    (RestrictedUq.adjoin_generators (ReductiveDatum.torus ℤ).latticeDatum ℂ 1) fun a ha => by
      rcases ha with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
      · exact i.elim0
      · exact i.elim0
      · exact X.obj.linearMap_ext fun n v hv =>
          (congrArg f (X.obj.K_apply μ n v hv)).trans ((map_smul f _ _).trans
            (Y.obj.K_apply μ n _ (hf n v hv)).symm), hf⟩

theorem isInternal_weight (X : Graded) : DirectSum.IsInternal X.obj.weight :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top X.obj.iSupIndep_weight
    X.obj.iSup_weight

/-- Two morphisms that agree on homogeneous vectors are equal. -/
theorem hom_ext_weight {f g : X ⟶ Y} (h : ∀ n, ∀ v ∈ X.obj.weight n, lin f v = lin g v) : f = g :=
  lin_ext (X.obj.linearMap_ext h)

/-- Morphisms out of a tensor product that agree on tensors with a homogeneous second factor are
equal. -/
theorem tensor_ext_right {f g : X ⊗ Y ⟶ Z} (h : ∀ (v : X.obj.V) (n : ℤ), ∀ w ∈ Y.obj.weight n,
    lin f (v ⊗ₜ[ℂ] w) = lin g (v ⊗ₜ[ℂ] w)) : f = g :=
  lin_ext (TensorProduct.ext (LinearMap.ext fun v => Y.obj.linearMap_ext fun n w hw => h v n w hw))

/-- The braiding that exchanges the factors. -/
@[instance_reducible]
def gradedBraided : BraidedCategory Graded :=
  FrobeniusExample.torusBraided 0

attribute [local instance] gradedBraided

/-- The braiding exchanges the factors. -/
theorem lin_braiding_tmul (X Y : Graded) (x : X.obj.V) (y : Y.obj.V) :
    lin (β_ X Y).hom (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x := by
  suffices h : lin (β_ X Y).hom = (TensorProduct.comm ℂ X.obj.V Y.obj.V).toLinearMap from
    (LinearMap.congr_fun h _).trans (TensorProduct.comm_tmul ℂ _ _ x y)
  refine LusztigRep.tensor_linearMap_ext fun m n v hv w hw => ?_
  refine (FrobeniusExample.swapScale_tmul X.obj Y.obj _ hv hw).trans ?_
  have : FrobeniusExample.coeff (0 : ℤ →+ ℤ →+ Additive ℂˣ) m n = 1 := rfl
  rw [this, one_smul]
  rfl

theorem lin_braiding_inv_tmul (X Y : Graded) (x : X.obj.V) (y : Y.obj.V) :
    lin (β_ X Y).inv (y ⊗ₜ[ℂ] x) = x ⊗ₜ[ℂ] y :=
  (congrArg (lin (β_ X Y).inv) (lin_braiding_tmul X Y x y).symm).trans
    (LinearMap.congr_fun (congrArg lin (β_ X Y).hom_inv_id) _)

/-- The vector space `M` in degree `n`. -/
def inDegree (n : ℤ) (M : Type) [AddCommGroup M] [Module ℂ M] : Graded :=
  ⟨LusztigRep.ofCharacter (ReductiveDatum.torus ℤ) ℂ 1 (x := n) (fun i => i.elim0) M, fun v =>
    have hv := Submodule.mem_span_singleton_self v
    ⟨Submodule.span ℂ {v}, hv, Module.Finite.span_singleton ℂ v,
      fun a w hw => (congrArg (· ∈ Submodule.span ℂ {v})
        (RestrictedUq.weightRep_apply _ ℂ 1 _ _ M a w)).mpr (Submodule.smul_mem _ _ hw),
      (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_iSup_of_mem n
        ⟨hv, (singleDegree_self ℂ M n).ge Submodule.mem_top⟩)⟩⟩

section InDegree

variable {n : ℤ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem mem_weight_inDegree (v : (inDegree n M).obj.V) : v ∈ (inDegree n M).obj.weight n :=
  (singleDegree_self ℂ M n).ge Submodule.mem_top

theorem eq_zero_of_mem_weight_inDegree {m : ℤ} (h : m ≠ n) {v : (inDegree n M).obj.V}
    (hv : v ∈ (inDegree n M).obj.weight m) : v = 0 :=
  eq_zero_of_mem_singleDegree ℂ M h hv

/-- A linear map with values in degree `n` is a morphism out of a space in degree `n`. -/
def outOfDegree (f : (inDegree n M).obj.V →ₗ[ℂ] X.obj.V) (hf : ∀ v, f v ∈ X.obj.weight n) :
    inDegree n M ⟶ X :=
  ofDegree f fun m v hv => by
    obtain rfl | h := eq_or_ne m n
    · exact hf v
    · have h0 : f v = 0 := (congrArg f (eq_zero_of_mem_weight_inDegree h hv)).trans f.map_zero
      exact h0.symm ▸ Submodule.zero_mem _

end InDegree

/-- A vector of degree `0` as a map out of the unit. -/
def ofUnit {X : Graded} {v : X.obj.V} (hv : v ∈ X.obj.weight 0) : 𝟙_ Graded ⟶ X :=
  ofDegree (LinearMap.toSpanSingleton ℂ _ v) fun n c hc => by
    obtain rfl | h := eq_or_ne n 0
    · exact Submodule.smul_mem _ _ hv
    · obtain rfl : c = (0 : ℂ) := eq_zero_of_mem_singleDegree ℂ ℂ h hc
      exact (congrArg (· ∈ X.obj.weight n) (zero_smul ℂ v)).mpr (Submodule.zero_mem _)

/-- The graded vector spaces, as a locally presentable linear category. -/
abbrev graded : Pr.{0, 0, 1} ℂ :=
  (repCat (ReductiveDatum.torus ℤ) ℂ 1).toPr

end FactorizationHomology.GradedShift
