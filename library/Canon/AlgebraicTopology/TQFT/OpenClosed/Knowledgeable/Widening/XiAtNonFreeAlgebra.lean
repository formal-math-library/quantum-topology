import Canon.AlgebraicTopology.TQFT.OpenClosed.Knowledgeable
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Prod

open CategoryTheory MonoidalCategory MonObj ComonObj TensorProduct

noncomputable section

namespace OpenClosedKnowledgeableXiWidening

open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

abbrev K2 : Type := ℚ × ℚ

abbrev unitL : ℚ →ₗ[ℚ] K2 := Algebra.linearMap ℚ K2

abbrev mulL : K2 ⊗[ℚ] K2 →ₗ[ℚ] K2 := LinearMap.mul' ℚ K2

abbrev counitL : K2 →ₗ[ℚ] ℚ := LinearMap.coprod LinearMap.id LinearMap.id

abbrev comulL : K2 →ₗ[ℚ] K2 ⊗[ℚ] K2 :=
  TensorProduct.mk ℚ K2 K2 (1, 0) ∘ₗ LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ +
    TensorProduct.mk ℚ K2 K2 (0, 1) ∘ₗ LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

abbrev swapL : K2 →ₗ[ℚ] K2 := (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap

abbrev Fun2 : ModuleCat.{0} ℚ := ModuleCat.of ℚ K2

instance frobeniusObjFun2 : FrobeniusObj Fun2 where
  one := ModuleCat.ofHom unitL
  mul := ModuleCat.ofHom mulL
  one_mul := ModuleCat.hom_ext (by
    refine TensorProduct.ext' fun r x => ?_
    ext <;> simp : mulL ∘ₗ LinearMap.rTensor K2 unitL = (TensorProduct.lid ℚ K2).toLinearMap)
  mul_one := ModuleCat.hom_ext (by
    refine TensorProduct.ext' fun x r => ?_
    ext <;> simp [mul_comm] : mulL ∘ₗ LinearMap.lTensor K2 unitL =
      (TensorProduct.rid ℚ K2).toLinearMap)
  mul_assoc := ModuleCat.hom_ext (by
    refine TensorProduct.ext_threefold fun x y z => ?_
    simp [_root_.mul_assoc] : mulL ∘ₗ LinearMap.rTensor K2 mulL =
      mulL ∘ₗ LinearMap.lTensor K2 mulL ∘ₗ (TensorProduct.assoc ℚ K2 K2 K2).toLinearMap)
  counit := ModuleCat.ofHom counitL
  comul := ModuleCat.ofHom comulL
  counit_comul := ModuleCat.hom_ext (by
    ext <;> simp [Prod.mk_zero_zero] : LinearMap.rTensor K2 counitL ∘ₗ comulL =
      (TensorProduct.lid ℚ K2).symm.toLinearMap)
  comul_counit := ModuleCat.hom_ext (by
    ext <;> simp [Prod.mk_zero_zero] : LinearMap.lTensor K2 counitL ∘ₗ comulL =
      (TensorProduct.rid ℚ K2).symm.toLinearMap)
  comul_assoc := ModuleCat.hom_ext (by
    ext <;> simp [Prod.mk_zero_zero] : LinearMap.lTensor K2 comulL ∘ₗ comulL =
      (TensorProduct.assoc ℚ K2 K2 K2).toLinearMap ∘ₗ LinearMap.rTensor K2 comulL ∘ₗ comulL)
  mul_comul := ModuleCat.hom_ext (by
    refine TensorProduct.ext' fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ => ?_
    simp : comulL ∘ₗ mulL = LinearMap.lTensor K2 mulL ∘ₗ
      (TensorProduct.assoc ℚ K2 K2 K2).toLinearMap ∘ₗ LinearMap.rTensor K2 comulL)
  mul_comul' := ModuleCat.hom_ext (by
    have e₁ (a : ℚ) (v : K2) : ((a, 0) : K2) ⊗ₜ[ℚ] v = ((1, 0) : K2) ⊗ₜ[ℚ] (a • v) := by
      rw [← smul_tmul]; simp
    have e₂ (a : ℚ) (v : K2) : ((0, a) : K2) ⊗ₜ[ℚ] v = ((0, 1) : K2) ⊗ₜ[ℚ] (a • v) := by
      rw [← smul_tmul]; simp
    refine TensorProduct.ext' fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ => ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      LinearMap.add_apply, tmul_add, map_add, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, TensorProduct.mk_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.mk_mul_mk, mul_zero]
    rw [e₁ (x₁ * 1), e₂ (x₂ * 1)]
    simp : comulL ∘ₗ mulL = LinearMap.rTensor K2 mulL ∘ₗ
      (TensorProduct.assoc ℚ K2 K2 K2).symm.toLinearMap ∘ₗ LinearMap.lTensor K2 comulL)

instance isCommMonObjFun2 : IsCommMonObj Fun2 :=
  ⟨ModuleCat.hom_ext (by
    refine TensorProduct.ext' fun x y => ?_
    simp [mul_comm] : mulL ∘ₗ (TensorProduct.comm ℚ K2 K2).toLinearMap = mulL)⟩

instance isSymmetricFrobeniusObjFun2 : IsSymmetricFrobeniusObj Fun2 :=
  ⟨by rw [← Category.assoc]; exact congrArg (· ≫ ε[Fun2]) (IsCommMonObj.mul_comm _)⟩

theorem comul_mul_fun2 : Δ[Fun2] ≫ μ[Fun2] = 𝟙 Fun2 :=
  ModuleCat.hom_ext (by ext <;> simp : mulL ∘ₗ comulL = LinearMap.id)

def knowledgeableFun2 : KnowledgeableFrobenius (ModuleCat.{0} ℚ) where
  A := Fun2
  C := Fun2
  ι := 𝟙 Fun2
  ιStar := 𝟙 Fun2
  isKnowledgeable :=
    { toIsMonHom := inferInstance
      knowledge := by simp
      duality := by simp
      cardy := by simpa using comul_mul_fun2 }

abbrev swapFun2 : Fun2 ⟶ Fun2 := ModuleCat.ofHom swapL

instance isFrobeniusHom_swapFun2 : IsFrobeniusHom swapFun2 where
  one_hom := ModuleCat.hom_ext (by ext <;> simp : swapL ∘ₗ unitL = unitL)
  mul_hom := ModuleCat.hom_ext (by
    refine TensorProduct.ext' fun x y => ?_
    simp : swapL ∘ₗ mulL = mulL ∘ₗ TensorProduct.map swapL swapL)
  hom_counit := ModuleCat.hom_ext (by ext <;> simp : counitL ∘ₗ swapL = counitL)
  hom_comul := ModuleCat.hom_ext (by
    ext <;> simp [Prod.mk_zero_zero] : comulL ∘ₗ swapL = TensorProduct.map swapL swapL ∘ₗ comulL)

abbrev projFun2 : Fun2 ⟶ Fun2 := ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)

theorem word_circle_interval_interval :
    knowledgeableFun2.word [0, 1, 1] = (Fun2 ⊗ Fun2) ⊗ Fun2 :=
  rfl

theorem generatorMap_zipper :
    knowledgeableFun2.generatorMap OpenClosedGenerator.zipper = 𝟙 Fun2 :=
  rfl

theorem generatorMap_comulOpen_mulOpen :
    knowledgeableFun2.generatorMap OpenClosedGenerator.comulOpen ≫
      knowledgeableFun2.generatorMap OpenClosedGenerator.mulOpen = 𝟙 Fun2 :=
  comul_mul_fun2

theorem not_isFree_knowledgeableFun2 :
    ¬ IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{0, 1, 0, 1} knowledgeableFun2 := by
  intro h
  have hmon : IsMonHom (M := (𝟭 (ModuleCat.{0} ℚ)).obj knowledgeableFun2.A)
      (N := (𝟭 (ModuleCat.{0} ℚ)).obj knowledgeableFun2.A) swapFun2 :=
    ⟨IsMonHom.one_hom swapFun2, IsMonHom.mul_hom swapFun2⟩
  have hcomon : IsComonHom (M := (𝟭 (ModuleCat.{0} ℚ)).obj knowledgeableFun2.A)
      (N := (𝟭 (ModuleCat.{0} ℚ)).obj knowledgeableFun2.A) swapFun2 :=
    ⟨IsComonHom.hom_counit swapFun2, IsComonHom.hom_comul swapFun2⟩
  obtain ⟨θ, ⟨-, hA, -⟩, -⟩ :=
    @IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.existsUnique_natTrans _ _ _ _ _ h
      (ModuleCat.{0} ℚ) _ _ _ (𝟭 _) (𝟭 _) _ _ swapFun2 swapFun2 hmon hcomon hmon hcomon
      (by simp [knowledgeableFun2]) (by simp [knowledgeableFun2])
  have hn : projFun2 ≫ swapFun2 = swapFun2 ≫ projFun2 := by
    have := θ.naturality projFun2
    change projFun2 ≫ θ.app knowledgeableFun2.A = θ.app knowledgeableFun2.A ≫ projFun2 at this
    rwa [hA] at this
  have := congrArg (fun f : Fun2 ⟶ Fun2 => f.hom ((1, 0) : K2)) hn
  simp at this

end OpenClosedKnowledgeableXiWidening
