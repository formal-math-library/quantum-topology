import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra.Bracket


universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

variable {K : Type u} [Field K]

abbrev scaleEps (c : K) : CommAlgCat.of K (DualNumber K) ⟶ CommAlgCat.of K (DualNumber K) :=
  CommAlgCat.ofHom (TrivSqZeroExt.map (c • LinearMap.id (R := K) (M := K)))

theorem smul_val (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (c : K) (x : lieAlgebra G) :
    (c • x).1 = (G.map (scaleEps c)).hom x.1 := rfl

theorem differential_smul {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}} (φ : G ⟶ H) (c : K)
    (x : lieAlgebra G) : differential φ (c • x) = c • differential φ x := by
  refine Subtype.ext ?_
  have h := congrArg (fun f => f.hom x.1) (φ.naturality (scaleEps c))
  simp only [GrpCat.comp_apply] at h
  exact h

theorem adjoint_smul (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) (c : K)
    (x : lieAlgebra G) : adjoint G g (c • x) = c • adjoint G g x := by
  have h : CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)) ≫ scaleEps c =
      CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hg : (G.map (scaleEps c)).hom (pointAt G (DualNumber K) g) = pointAt G (DualNumber K) g := by
    rw [pointAt, ← GrpCat.comp_apply, ← Functor.map_comp, h]
  refine Subtype.ext ?_
  rw [smul_val, adjoint_val, adjoint_val, map_mul, map_mul, map_inv, hg]
  rfl

theorem adjointSMulStatement : AdjointSMulStatement (K := K) := adjoint_smul

theorem differentialSMulStatement : DifferentialSMulStatement (K := K) :=
  fun _ _ φ => differential_smul φ

def differentialLinear {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable]
    (φ : G ⟶ H) : LieVec G →ₗ[K] LieVec H where
  toFun v := toVec (differential φ (ofVec v))
  map_add' a b := congrArg toVec (map_mul (differential φ) (ofVec a) (ofVec b))
  map_smul' c v := congrArg toVec (differential_smul φ c (ofVec v))

section

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]

def adjointLinear (g : G.obj (.of K K)) : LieVec G ≃ₗ[K] LieVec G where
  toFun v := toVec (adjoint G g (ofVec v))
  invFun v := toVec (adjoint G g⁻¹ (ofVec v))
  left_inv v := by
    change toVec (adjoint G g⁻¹ (adjoint G g (ofVec v))) = v
    rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_apply]
    rfl
  right_inv v := by
    change toVec (adjoint G g (adjoint G g⁻¹ (ofVec v))) = v
    rw [map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]
    rfl
  map_add' a b := congrArg toVec (map_mul (adjoint G g) (ofVec a) (ofVec b))
  map_smul' c v := congrArg toVec (adjoint_smul G g c (ofVec v))

def adjointLinearHom : G.obj (.of K K) →* (LieVec G ≃ₗ[K] LieVec G) where
  toFun := adjointLinear G
  map_one' := LinearEquiv.ext fun v => by
    change toVec (adjoint G 1 (ofVec v)) = v
    rw [map_one]
    rfl
  map_mul' g h := LinearEquiv.ext fun v => by
    change toVec (adjoint G (g * h) (ofVec v)) = toVec (adjoint G g (adjoint G h (ofVec v)))
    rw [map_mul]
    rfl

theorem adjointLinearHom_apply (g : G.obj (.of K K)) (x : lieAlgebra G) :
    adjointLinearHom G g (toVec x) = toVec (adjoint G g x) := rfl

end

end AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
open scoped TensorProduct

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

def fstPart : DualNumber K ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap ∘ₗ (TrivSqZeroExt.fstHom K K K).toLinearMap.rTensor V

def sndPart : DualNumber K ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap ∘ₗ (TrivSqZeroExt.sndHom K K).rTensor V

theorem decompose (w : DualNumber K ⊗[K] V) :
    w = (1 : DualNumber K) ⊗ₜ fstPart w + (DualNumber.eps : DualNumber K) ⊗ₜ sndPart w := by
  have h : (LinearMap.id : DualNumber K ⊗[K] V →ₗ[K] _) =
      TensorProduct.mk K (DualNumber K) V 1 ∘ₗ fstPart +
        TensorProduct.mk K (DualNumber K) V DualNumber.eps ∘ₗ sndPart := by
    refine TensorProduct.ext' fun r v => ?_
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      TensorProduct.mk_apply, fstPart, sndPart, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
      TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.sndHom_apply, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp
  exact LinearMap.congr_fun h w

def tangentEnd (f : Module.End (DualNumber K) (DualNumber K ⊗[K] V)) : Module.End K V :=
  sndPart ∘ₗ f.restrictScalars K ∘ₗ TensorProduct.mk K (DualNumber K) V 1

theorem lieAlgebraToEnd_eq {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} (ρ : Representation G V)
    (x : lieAlgebra G) :
    ρ.lieAlgebraToEnd x =
      tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V))
        ((ρ.app (.of K (DualNumber K))).hom x.1)) :=
  rfl

theorem val_eq_one_add
    (u : (Module.generalLinearGroupFunctor K V).obj (.of K (DualNumber K)))
    (hu : ((Module.generalLinearGroupFunctor K V).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K))).hom u = 1) :
    Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) u =
      1 + (DualNumber.eps : DualNumber K) •
        (tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) u)).baseChange
          (DualNumber K) := by
  have hfst : ∀ v : V, fstPart (Units.val (α := Module.End (DualNumber K)
      (DualNumber K ⊗[K] V)) u (1 ⊗ₜ v)) = v := by
    intro v
    have h : Module.End.baseChangeAlgHom (TrivSqZeroExt.fstHom K K K)
        (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) u) ((1 : K) ⊗ₜ v) =
          (1 : K) ⊗ₜ v :=
      congrArg (fun g : (Module.generalLinearGroupFunctor K V).obj (.of K K) =>
        Units.val (α := Module.End K (K ⊗[K] V)) g ((1 : K) ⊗ₜ v)) hu
    simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
      Function.comp_apply, TensorProduct.mk_apply, one_smul] at h
    simp only [fstPart, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h,
      TensorProduct.lid_tmul, one_smul]
  refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
  rw [show (a ⊗ₜ[K] v : DualNumber K ⊗[K] V) = a • ((1 : DualNumber K) ⊗ₜ v) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  conv_lhs => rw [decompose (Units.val (α := Module.End (DualNumber K)
    (DualNumber K ⊗[K] V)) u (1 ⊗ₜ v)), hfst v]
  simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
    LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

theorem app_injective_of_isClosedEmbedding {H G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    (f : H ⟶ G) (hf : IsClosedEmbedding f) (R : CommAlgCat.{u} K) :
    Function.Injective (f.app R).hom := by
  set eH := (H ⋙ forget GrpCat).corepresentableBy
  set eG := (G ⋙ forget GrpCat).corepresentableBy
  have key : ∀ a : H.obj R, eG.homEquiv.symm ((f.app R).hom a) =
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ eH.homEquiv.symm a := by
    intro a
    have ha : a = (H ⋙ forget GrpCat).map (eH.homEquiv.symm a)
        ((H ⋙ forget GrpCat).coreprx) := by
      rw [Functor.coreprx, ← eH.homEquiv_eq, Equiv.apply_symm_apply]
    have hn := congrArg (fun t => t.hom ((H ⋙ forget GrpCat).coreprx))
      (f.naturality (eH.homEquiv.symm a))
    simp only [GrpCat.comp_apply] at hn
    conv_lhs => rw [ha]
    change eG.homEquiv.symm ((f.app R).hom ((H.map (eH.homEquiv.symm a)).hom _)) = _
    refine (congrArg eG.homEquiv.symm hn).trans ?_
    exact (eG.homEquiv_symm_comp ((f.app _).hom (H ⋙ forget GrpCat).coreprx)
      (eH.homEquiv.symm a)).symm
  intro a b hab
  have h := (key a).symm.trans ((congrArg eG.homEquiv.symm hab).trans (key b))
  refine eH.homEquiv.symm.injective (CommAlgCat.hom_ext (AlgHom.ext fun t => ?_))
  obtain ⟨s, rfl⟩ := hf t
  exact congrArg (fun m => m.hom s) h

theorem tangentInjective : TangentInjectiveStatement (K := K) := by
  intro G _ V _ _ _ _ _ ρ hρ x y hxy
  have hker : ∀ z : lieAlgebra G, ((Module.generalLinearGroupFunctor K V).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K))).hom ((ρ.app _).hom z.1) = 1 := by
    intro z
    have hn := congrArg (fun t => t.hom z.1)
      (ρ.naturality (CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K)))
    simp only [GrpCat.comp_apply] at hn
    rw [← hn, MonoidHom.mem_ker.mp z.2, map_one]
  have hp : (ρ.app _).hom x.1 = (ρ.app _).hom y.1 := by
    refine Units.ext ?_
    rw [val_eq_one_add _ (hker x), val_eq_one_add _ (hker y), ← lieAlgebraToEnd_eq,
      ← lieAlgebraToEnd_eq, hxy]
  exact Subtype.ext (app_injective_of_isClosedEmbedding ρ hρ _ hp)

end AlgebraicGeometry.AffineGroupScheme.LieBracket
