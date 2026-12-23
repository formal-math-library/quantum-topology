/-
The relative tensor product with the internal endomorphisms of a representation of the integers.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Shift
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepAbelian

/-!
# The relative tensor product with internal endomorphisms

Let `B` be an algebra of graded vector spaces whose vectors of degree `0` are the scalars, and let
`F` be the coend algebra, with a map of algebras `F ⟶ B`, which is a character `χ` of the integers,
and with the quantum moment map to the internal endomorphisms `C` of a representation `X` of the
integers.  The space of maps out of the unit into `B ⊗_F C` is a quotient of the algebra of
endomorphisms of `X`, in which the translations are the values of `χ`.

* `GradedShift.exists_surjective_invariants`: this quotient.
* `GradedShift.relTensorOne_ne_zero`: the class of the two units is not zero, when the
  representation has a map to the character.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction QuantumGroup TensorProduct
  FurtherNotions.ModuliAlgebra
open scoped MonObj

noncomputable section

namespace FactorizationHomology.GradedShift

attribute [local instance] gradedBraided loopsAction

theorem surjective_of_epi {X Y : Graded} (f : X ⟶ Y) [Epi f] : Function.Surjective (lin f) := by
  have := preservesColimits_underlying (ReductiveDatum.torus ℤ) ℂ 1
  exact (ModuleCat.epi_iff_surjective ((underlying (ReductiveDatum.torus ℤ) ℂ 1).map f)).1
    inferInstance

variable {X : Reps} [(actionLeft Graded (inZero.obj X)).IsLeftAdjoint] [HasCoequalizers Graded]
  [∀ X : Graded, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Graded, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {F : BraidedCategory.CoendAlgebra Graded} {B : Mon Graded} (φ : F.toMon ⟶ B)
  (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd (A := Graded) (inZero.obj X)))

/-- The class of a tensor in the relative tensor product. -/
def classOf : B.X.obj.V ⊗[ℂ] (internalEnd (A := Graded) (inZero.obj X)).X.obj.V →ₗ[ℂ]
    (Bimod.relTensor φ ρ).X.obj.V :=
  lin (coequalizer.π ((Bimod.restrictRight φ).actRight ▷ (Bimod.restrictLeft ρ).X)
    ((α_ _ _ _).hom ≫ (Bimod.restrictRight φ).X ◁ (Bimod.restrictLeft ρ).actLeft))

theorem classOf_surjective : Function.Surjective (classOf φ ρ) :=
  surjective_of_epi _

/-- The relations of the relative tensor product. -/
theorem classOf_mul_tmul (b : Carrier B.X) (z : F.X.obj.V)
    (c : (internalEnd (A := Graded) (inZero.obj X)).X.obj.V) :
    classOf φ ρ ((b * (show Carrier B.X from lin φ.hom z)) ⊗ₜ[ℂ] c) =
      classOf φ ρ (b ⊗ₜ[ℂ]
        lin μ[(internalEnd (A := Graded) (inZero.obj X)).X] (c ⊗ₜ[ℂ] lin ρ.hom z)) := by
  have := LinearMap.congr_fun (congrArg lin (coequalizer.condition
    ((Bimod.restrictRight φ).actRight ▷ (Bimod.restrictLeft ρ).X)
    ((α_ _ _ _).hom ≫ (Bimod.restrictRight φ).X ◁ (Bimod.restrictLeft ρ).actLeft)))
    ((b ⊗ₜ[ℂ] z) ⊗ₜ[ℂ] c :
      (B.X.obj.V ⊗[ℂ] F.X.obj.V) ⊗[ℂ] (internalEnd (A := Graded) (inZero.obj X)).X.obj.V)
  exact this.trans (congrArg (fun t => classOf φ ρ
    (b ⊗ₜ[ℂ] lin μ[(internalEnd (A := Graded) (inZero.obj X)).X] t))
      (lin_braiding_tmul _ _ (lin ρ.hom z) c))

variable {φ ρ} (hρ : IsMomentMap F (inZero.obj X) monodromy.aut ρ.hom)
  {χ : Multiplicative ℤ →* ℂ}
  (hφ : ∀ n, lin φ.hom (matrixUnit F n) = χ (Multiplicative.ofAdd n) • (1 : Carrier B.X))

include hρ hφ in
/-- The class of the two units is not zero, when the representation has a nonzero map to the
character. -/
theorem relTensorOne_ne_zero (h1 : (1 : Carrier B.X) ≠ 0) {f : X.V →ₗ[ℂ] ℂ} {v : X.V}
    (hv : f v = 1) (hf : ∀ n w, f ((translation X (-n)).hom w) = χ (Multiplicative.ofAdd n) * f w) :
    Bimod.relTensorOne φ ρ ≠ 0 := by
  let C := (internalEnd (A := Graded) (inZero.obj X)).X
  let l : C.obj.V →ₗ[ℂ] ℂ := f ∘ₗ LinearMap.applyₗ v ∘ₗ value
  have hl0 {n : ℤ} (h : n ≠ 0) {c : C.obj.V} (hc : c ∈ C.obj.weight n) : l c = 0 :=
    (congrArg (fun T => f (T.hom v)) (operator_eq_zero h hc)).trans (map_zero f)
  let val : C ⟶ 𝟙_ Graded := ofDegree l fun n c hc => by
    obtain rfl | h := eq_or_ne n 0
    · exact (singleDegree_self ℂ ℂ (0 : ℤ)).ge Submodule.mem_top
    · exact (hl0 h hc).symm ▸ Submodule.zero_mem _
  have hl (c : C.obj.V) (n : ℤ) :
      l (lin μ[C] (lin (β_ C C).hom (lin ρ.hom (matrixUnit F n) ⊗ₜ[ℂ] c))) =
        χ (Multiplicative.ofAdd n) * l c := by
    refine (congrArg (fun t => l (lin μ[C] t)) (lin_braiding_tmul C C _ c)).trans ?_
    refine (congrArg (fun T => f (T.hom v)) ((operator_mul c _).trans
      (congrArg (operator c ≫ ·) (operator_momentMap hρ n)))).trans ?_
    exact hf n _
  let D : B.X ⊗ C ⟶ B.X := B.X ◁ val ≫ (ρ_ B.X).hom
  have hD : (Bimod.restrictRight φ).actRight ▷ (Bimod.restrictLeft ρ).X ≫ D =
      ((α_ _ _ _).hom ≫ (Bimod.restrictRight φ).X ◁ (Bimod.restrictLeft ρ).actLeft) ≫ D := by
    refine lin_ext (TensorProduct.ext_threefold fun b z c => ?_)
    refine LinearMap.congr_fun
      (f := lin ((Bimod.restrictRight φ).actRight ▷ (Bimod.restrictLeft ρ).X ≫ D) ∘ₗ
        (TensorProduct.mk ℂ (B.X.obj.V ⊗[ℂ] F.X.obj.V) C.obj.V).flip c ∘ₗ
          TensorProduct.mk ℂ B.X.obj.V F.X.obj.V b)
      (g := lin (((α_ _ _ _).hom ≫
          (Bimod.restrictRight φ).X ◁ (Bimod.restrictLeft ρ).actLeft) ≫ D) ∘ₗ
        (TensorProduct.mk ℂ (B.X.obj.V ⊗[ℂ] F.X.obj.V) C.obj.V).flip c ∘ₗ
          TensorProduct.mk ℂ B.X.obj.V F.X.obj.V b) (linearMap_ext_matrixUnit fun n => ?_) z
    change l c • ((show Carrier B.X from b) * (show Carrier B.X from lin φ.hom (matrixUnit F n))) =
      l (lin μ[C] (lin (β_ C C).hom (lin ρ.hom (matrixUnit F n) ⊗ₜ[ℂ] c))) •
        (show Carrier B.X from b)
    rw [hφ n, mul_smul_comm, mul_one, smul_smul, mul_comm]
    exact congrArg (· • (show Carrier B.X from b)) (hl c n).symm
  let d : (Bimod.relTensor φ ρ).X ⟶ B.X := coequalizer.desc D hD
  intro h
  have h2 : lin d (lin (Bimod.relTensorOne φ ρ) (1 : ℂ)) = (1 : Carrier B.X) := by
    refine (LinearMap.congr_fun (congrArg lin (coequalizer.π_desc D hD))
      ((1 : Carrier B.X) ⊗ₜ[ℂ] lin η[C] (1 : ℂ) : B.X.obj.V ⊗[ℂ] C.obj.V)).trans ?_
    have h3 : l (lin η[C] (1 : ℂ)) = 1 := (congrArg (fun T => f (T.hom v)) operator_one).trans hv
    exact (congrArg (· • (1 : Carrier B.X)) h3).trans (one_smul ℂ _)
  refine h1 (h2.symm.trans ?_)
  rw [h]
  exact map_zero (lin d)

include hρ hφ in
/-- When the vectors of degree `0` of `B` are the scalars, the maps out of the unit into the
relative tensor product are a quotient of the algebra of endomorphisms of the representation, in
which the translations are the values of the character. -/
theorem exists_surjective_invariants
    (hB : ∀ b ∈ B.X.obj.weight 0, ∃ z : ℂ, b = z • (1 : Carrier B.X)) :
    ∃ Φ : (X ⟶ X) →ₗ[ℂ] (𝟙_ Graded ⟶ (Bimod.relTensor φ ρ).X), Function.Surjective Φ ∧
      ∀ f n, Φ (f ≫ translation X (-n)) = χ (Multiplicative.ofAdd n) • Φ f := by
  let C := (internalEnd (A := Graded) (inZero.obj X)).X
  let e : C.obj.V ≃ₗ[ℂ] (X ⟶ X) := .ofBijective operator ⟨operator_injective, operator_surjective⟩
  have hy0 (y : (B.X ⊗ C).obj.V) (hy : y ∈ (B.X ⊗ C).obj.weight 0) :
      ∃ c : C.obj.V, y = (1 : Carrier B.X) ⊗ₜ[ℂ] c := by
    refine Submodule.tensorGrading_induction
      (p := fun y => ∃ c : C.obj.V, y = (1 : Carrier B.X) ⊗ₜ[ℂ] c)
      ⟨0, (TensorProduct.tmul_zero _ _).symm⟩ (fun m n hmn b hb c hc => ?_) ?_ ?_ hy
    · obtain rfl | h := eq_or_ne n 0
      · obtain ⟨z, rfl⟩ := hB b (((add_zero m).symm.trans hmn) ▸ hb)
        exact ⟨z • c, TensorProduct.smul_tmul z _ c⟩
      · obtain rfl : c = 0 := operator_injective ((operator_eq_zero h hc).trans (map_zero _).symm)
        exact ⟨0, (TensorProduct.tmul_zero _ _).trans (TensorProduct.tmul_zero _ _).symm⟩
    · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c + d, (TensorProduct.tmul_add _ _ _).symm⟩
    · rintro z _ ⟨c, rfl⟩
      exact ⟨z • c, (TensorProduct.tmul_smul z _ c).symm⟩
  have h1 (c : C.obj.V) : ((1 : Carrier B.X) ⊗ₜ[ℂ] c : B.X.obj.V ⊗[ℂ] C.obj.V) ∈
      (B.X ⊗ C).obj.weight 0 := by
    have := Submodule.tmul_mem_tensorGrading (η[B.X].hom.2.2 0 (1 : ℂ)
      ((singleDegree_self ℂ ℂ (0 : ℤ)).ge Submodule.mem_top))
      (weight_internalEnd.ge (Submodule.mem_top (x := c)))
    rwa [add_zero] at this
  let E : C.obj.V →ₗ[ℂ] (Bimod.relTensor φ ρ).X.obj.V :=
    classOf φ ρ ∘ₗ TensorProduct.mk ℂ B.X.obj.V C.obj.V (1 : Carrier B.X)
  have hE (c : C.obj.V) : E c ∈ (Bimod.relTensor φ ρ).X.obj.weight 0 :=
    (coequalizer.π _ _ : B.X ⊗ C ⟶ (Bimod.relTensor φ ρ).X).hom.2.2 0 _ (h1 c)
  let Φ : (X ⟶ X) →ₗ[ℂ] (𝟙_ Graded ⟶ (Bimod.relTensor φ ρ).X) :=
    { toFun := fun f => ofUnit (hE (e.symm f))
      map_add' := fun f g => lin_ext (LinearMap.ext_ring (by
        refine (one_smul ℂ _).trans ((map_add (E ∘ₗ e.symm.toLinearMap) f g).trans ?_)
        exact (congrArg₂ (· + ·) (one_smul ℂ (E (e.symm f))) (one_smul ℂ (E (e.symm g)))).symm))
      map_smul' := fun z f => lin_ext (LinearMap.ext_ring (by
        refine (one_smul ℂ _).trans ((map_smul (E ∘ₗ e.symm.toLinearMap) z f).trans ?_)
        exact congrArg (z • ·) (one_smul ℂ (E (e.symm f))).symm)) }
  have hΦ (f : X ⟶ X) : lin (Φ f) (1 : ℂ) = E (e.symm f) := one_smul ℂ _
  refine ⟨Φ, fun f => ?_, fun f n => lin_ext (LinearMap.ext_ring ?_)⟩
  · obtain ⟨y, hy⟩ := classOf_surjective φ ρ (lin f (1 : ℂ))
    obtain ⟨c, hc⟩ := hy0 _ ((B.X ⊗ C).obj.proj_mem 0 y)
    refine ⟨e c, lin_ext (LinearMap.ext_ring ((hΦ _).trans ?_))⟩
    rw [e.symm_apply_apply]
    refine (congrArg (classOf φ ρ) hc).symm.trans ?_
    refine (LinearMap.congr_fun (LusztigRep.comp_proj (B.X ⊗ C).obj
      (coequalizer.π _ _ : B.X ⊗ C ⟶ (Bimod.relTensor φ ρ).X).hom.2.2 0) y).trans ?_
    refine (congrArg ((Bimod.relTensor φ ρ).X.obj.proj 0) hy).trans ?_
    exact (Bimod.relTensor φ ρ).X.obj.proj_of_mem
      (f.hom.2.2 0 _ ((singleDegree_self ℂ ℂ (0 : ℤ)).ge Submodule.mem_top))
  · obtain ⟨c, rfl⟩ := e.surjective f
    have h : e.symm (e c ≫ translation X (-n)) = lin μ[C] (c ⊗ₜ[ℂ] lin ρ.hom (matrixUnit F n)) :=
      e.symm_apply_eq.2 (((operator_mul c _).trans
        (congrArg (operator c ≫ ·) (operator_momentMap hρ n))).symm)
    refine (hΦ _).trans ?_
    rw [h]
    refine (classOf_mul_tmul φ ρ 1 (matrixUnit F n) c).symm.trans ?_
    rw [one_mul]
    refine (congrArg (fun b : B.X.obj.V => classOf φ ρ (b ⊗ₜ[ℂ] c)) (hφ n)).trans ?_
    refine ((classOf φ ρ).map_smul (χ (Multiplicative.ofAdd n))
      ((1 : Carrier B.X) ⊗ₜ[ℂ] c)).trans ?_
    exact congrArg (χ (Multiplicative.ofAdd n) • ·)
      ((hΦ _).trans (congrArg E (e.symm_apply_apply c))).symm

end FactorizationHomology.GradedShift
