import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Universal
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwistQuasiIso
import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearRegroup
import Canon.Lemmas.DerivedGeometry.DG.MultilinearPostcomp

/-!
# Factorisation of multilinear maps through tensor products over fibres

For a pointed map a multilinear map of complexes of comodules out of the union of some fibres
factors in exactly one way through the tensor products over the fibres, and the factor is
equivariant when the map is.

## Main results

* `DerivedGeometry.ComoduleComplex.existsUnique_comp_tensorMap`;
* `DerivedGeometry.ComoduleComplex.isEquivariant_of_comp_tensorMap`.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

namespace ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The map of complexes out of a tensor product of a multilinear map. -/
def tensorLift {p : ℕ} {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)}
    {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {N : ComoduleComplex k H}
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule) :
    (tensor M S).toDGModule ⟶ N.toDGModule where
  toLinearMap := tensorDesc f
  map_mem := tensorDesc_mem f
  map_d x := LinearMap.congr_fun (tensorDesc_diff f) x

/-- A multilinear map is equivariant when the linear map out of the tensor product commutes with
the coactions. -/
theorem isEquivariant_of_tensorDesc {p : ℕ} {M : Fin p → ComoduleComplex k H}
    {S : Finset (Fin p)} {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
    {N : ComoduleComplex k H}
    (f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule)
    (h : N.toComod.coact ∘ₗ tensorDesc f =
      (tensorDesc f).rTensor H ∘ₗ (tensor M S).toComod.coact) : IsEquivariant f := by
  refine (isEquivariant_iff f).2 fun d v => ?_
  rw [← tensorDesc_evalAt f d v]
  refine (LinearMap.congr_fun h _).trans ?_
  rw [LinearMap.comp_apply, (isEquivariant_iff _).1 (isEquivariant_tensorMap M S)]
  exact congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
    (f := ((tensorDesc f).rTensor H).compMultilinearMap
      (DerivedGeometry.evalTensor (tensorMap M S) d H))
    (g := DerivedGeometry.evalTensor f d H)
    fun w r => by simp [DerivedGeometry.evalTensor_tmul, tensorDesc_evalAt])) _

variable {p q : ℕ} {φ ψ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
  (M : Fin p → ComoduleComplex k H) {α : Fin p → Option (Fin q)} {T : Finset (Fin q)}
  {S : Finset (Fin p)} (hS : IsPreimage α T S)

/-- The tensor products over the fibres. -/
abbrev fibreTensor (α : Fin p → Option (Fin q)) (j : Fin q) : ComoduleComplex k H :=
  tensor M (fibre α j)

/-- A multilinear map factors in exactly one way through the tensor products over the fibres. -/
theorem existsUnique_comp_tensorMap {K : DGModule (groundAlgebra k).obj}
    (F : MultilinearMap (𝟙 (groundAlgebra k).obj ≫ ψ) (fun a => (M a).toDGModule) S K) :
    ∃! G : MultilinearMap ψ (fun j => (fibreTensor M α j).toDGModule) T K,
      MultilinearMap.comp (fun j => tensorMap M (fibre α j)) G hS = F := by
  let e : ∀ a, (M a).model.toDGModule.carrier →+ (M a).toDGModule.carrier := fun a =>
    (M a).ofModel.toLinearMap.toAddMonoidHom
  let F₀ := precompTuple (P := fun a => (M a).model.toDGModule)
    (Q := fun a => (M a).toDGModule) e (fun a _ _ h => (M a).ofModel.map_mem h)
    (fun a r x => (M a).toModel.symm.map_smul r x) (fun a x => (M a).ofModel.map_d x) F
  let f₀ : ∀ j, MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => (M a).model.toDGModule)
      (fibre α j) (tensorModel M (fibre α j)).toDGModule := fun j =>
    semifreeTensorMap (𝟙 (groundAlgebra k).obj) (fun a => (M a).model) (fibre α j)
  obtain ⟨G, hG, huniq⟩ := existsUnique_comp_eq (Y := fun j => tensorModel M (fibre α j)) f₀
    (fun _ => Equiv.refl _)
    (fun j b => DGModule.Homog.ext
      (sum_degree_genTuple (M := fun a => (M a).model) (S := fibre α j) b)
      (semifreeTensorMap_genTuple (𝟙 (groundAlgebra k).obj) (fun a => (M a).model) (fibre α j) b)) hS F₀
  refine ⟨G, MultilinearMap.ext fun x => ?_, fun G' hG' => huniq G' (MultilinearMap.ext fun y =>
    ?_)⟩
  · refine Eq.trans (b := (MultilinearMap.comp f₀ G hS).toFun fun a =>
      ⟨(x a).degree, (M a).toModel (x a).val, (M a).toModel_mem (x a).mem⟩) rfl ?_
    rw [hG]
    exact congrArg F.toFun (funext fun a =>
      DGModule.Homog.ext rfl ((M a).toModel.symm_apply_apply _))
  · refine Eq.trans (b := (MultilinearMap.comp (fun j => tensorMap M (fibre α j)) G' hS).toFun
      fun a => ⟨(y a).degree, e a (y a).val, (M a).ofModel.map_mem (y a).mem⟩) ?_ ?_
    · refine congrArg₂ (fun (s : ℤ) (w : K.carrier) => s • w) rfl
        (congrArg G'.toFun (funext fun j => DGModule.Homog.ext rfl ?_))
      refine congrArg (f₀ j).toFun (funext fun a => DGModule.Homog.ext rfl ?_)
      exact ((M a).toModel.apply_symm_apply _).symm
    · rw [hG']
      rfl

/-- The factor of an equivariant map is equivariant. -/
theorem isEquivariant_of_comp_tensorMap {N : ComoduleComplex k H}
    (G : MultilinearMap ψ (fun j => (fibreTensor M α j).toDGModule) T N.toDGModule)
    (hG : IsEquivariant (MultilinearMap.comp (fun j => tensorMap M (fibre α j)) G hS)) :
    IsEquivariant G := by
  let E := fun j => tensorMap M (fibre α j)
  let F := MultilinearMap.comp E G hS
  let τ : MultilinearMap (𝟙 (groundAlgebra k).obj ≫ 𝟙 (groundAlgebra k).obj)
      (fun a => (M a).toDGModule) S (tensor (fibreTensor M α) T).toDGModule :=
    MultilinearMap.comp E (tensorMap (fibreTensor M α) T) hS
  let R : (tensor M S).toComod.carrier →ₗ[k] (tensor (fibreTensor M α) T).toComod.carrier :=
    tensorDesc τ
  have hR : Function.Surjective R := by
    obtain ⟨Gu, hGu, -⟩ := existsUnique_comp_tensorMap M hS
      (ψ := 𝟙 (groundAlgebra k).obj) (K := (tensor M S).toDGModule) (tensorMap M S)
    obtain ⟨G₁, -, huniq⟩ := existsUnique_comp_tensorMap M hS
      (ψ := 𝟙 (groundAlgebra k).obj) (K := (tensor (fibreTensor M α) T).toDGModule) τ
    have h₁ : Gu.postcompHom (tensorLift τ) = tensorMap (fibreTensor M α) T := by
      refine (huniq _ (MultilinearMap.ext fun x => ?_)).trans (huniq _ rfl).symm
      refine Eq.trans ?_ ((congrArg (tensorDesc τ) (congrArg (fun f => f.toFun x) hGu)).trans
        (tensorDesc_tensorMap τ x))
      exact (_root_.map_zsmul (tensorDesc τ) _ _).symm
    have h₂ : R ∘ₗ tensorDesc Gu = LinearMap.id := tensor_hom_ext _ _ fun d v => by
      rw [LinearMap.comp_apply, tensorDesc_evalAt, LinearMap.id_apply]
      exact congrArg (fun f => evalAt f d v) h₁
    exact fun t => ⟨tensorDesc Gu t, LinearMap.congr_fun h₂ t⟩
  have hF : tensorDesc G ∘ₗ R = tensorDesc F := tensor_hom_ext _ _ fun d v => by
    rw [LinearMap.comp_apply, tensorDesc_evalAt, tensorDesc_evalAt]
    refine (_root_.map_zsmul (tensorDesc G) _ _).trans ?_
    exact congrArg (_ • ·) (tensorDesc_tensorMap G _)
  refine isEquivariant_of_tensorDesc G (LinearMap.ext fun t => ?_)
  obtain ⟨s, rfl⟩ := hR t
  have hτ : IsEquivariant τ :=
    isEquivariant_comp E _ hS (fun j => isEquivariant_tensorMap M (fibre α j))
      (isEquivariant_tensorMap _ T)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply (tensorDesc G) R, hF]
  refine (LinearMap.congr_fun (coact_tensorDesc F hG) s).trans ?_
  refine Eq.trans ?_ (congrArg ((tensorDesc G).rTensor H)
    (LinearMap.congr_fun (coact_tensorDesc τ hτ) s)).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hF, LinearMap.rTensor_comp_apply]

end ComoduleComplex

end DerivedGeometry
