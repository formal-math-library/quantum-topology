import Canon.AlgebraicTopology.TQFT.FiniteGauge.ModularFunctor
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

noncomputable section

namespace ModularFunctorWidening.ConformalBlockOverInt

theorem id_mem_conformalBlock_int :
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∈
      (RightComodule.self ℤ ℤ).conformalBlock (RightComodule.self ℤ ℤ) := by
  show (RightComodule.self ℤ ℤ).coact ∘ₗ LinearMap.id =
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ).rTensor ℤ ∘ₗ (RightComodule.self ℤ ℤ).coact
  rw [LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]

def gradedComodule {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid M] [Module R M] (g : C) (hg : IsGroupLikeElem R g) :
    RightComodule R C M where
  coact := (TensorProduct.mk R M C).flip g
  coassoc := LinearMap.ext fun x => by
    simp only [LinearMap.rTensor_comp_flip_mk, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, hg.comul_eq_tmul_self]
  coact_counit := LinearMap.ext fun x => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearMap.lTensor_tmul, hg.counit_eq_one, TensorProduct.rid_tmul,
      one_smul, LinearMap.id_coe, id_eq]

theorem id_not_mem_conformalBlock_int_bool :
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∉
      (gradedComodule (M := ℤ) (MonoidAlgebra.single true (1 : ℤ))
          (MonoidAlgebra.isGroupLikeElem_single_one true)).conformalBlock
        (gradedComodule (M := ℤ) (MonoidAlgebra.single false (1 : ℤ))
          (MonoidAlgebra.isGroupLikeElem_single_one false)) := by
  intro hmem
  have h1 := LinearMap.congr_fun hmem 1
  simp only [gradedComodule, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.rTensor_id,
    LinearMap.flip_apply, TensorProduct.mk_apply] at h1
  have h2 := congrArg (TensorProduct.lid ℤ (MonoidAlgebra ℤ Bool)) h1
  simp only [TensorProduct.lid_tmul, one_smul] at h2
  have h3 := congrArg (fun x : MonoidAlgebra ℤ Bool => x.coeff true) h2
  change Finsupp.single true (1 : ℤ) true = Finsupp.single false (1 : ℤ) true at h3
  simp only [Finsupp.single_apply] at h3
  exact absurd h3 (by decide)

theorem not_isField_int : ¬IsField ℤ :=
  Int.not_isField

theorem id_mem_conformalBlock_complex :
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∈
      (RightComodule.self ℂ ℂ).conformalBlock (RightComodule.self ℂ ℂ) := by
  show (RightComodule.self ℂ ℂ).coact ∘ₗ LinearMap.id =
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).rTensor ℂ ∘ₗ (RightComodule.self ℂ ℂ).coact
  rw [LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]

end ModularFunctorWidening.ConformalBlockOverInt
