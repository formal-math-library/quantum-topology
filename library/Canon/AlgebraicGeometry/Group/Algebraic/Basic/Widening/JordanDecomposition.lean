import Canon.AlgebraicGeometry.Group.Algebraic.Basic

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.JordanDecompositionWidening

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints

/-- The trivial group functor `R ↦ 1` over `ℚ`. -/
def trivialRat : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of PUnit.{1})

/-- `Spec ℚ` corepresents the trivial group: `Hom_ℚ(ℚ, R)` is a point. -/
def trivialRatCorep :
    (trivialRat ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ ℚ) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId ℚ Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-- The trivial group over `ℚ` is an affine group functor. -/
instance : (trivialRat ⋙ forget GrpCat).IsCorepresentable :=
  trivialRatCorep.isCorepresentable

/-- `GL_0(R) = Aut_R(R ⊗_ℚ 0)` is the trivial group for every `ℚ`-algebra `R`. -/
theorem subsingleton_glZero (R : CommAlgCat.{0} ℚ) :
    Subsingleton ((Module.generalLinearGroupFunctor ℚ PUnit.{1}).obj R) := by
  change Subsingleton (LinearMap.GeneralLinearGroup R (R ⊗[ℚ] PUnit.{1}))
  have h0 : ∀ z : R ⊗[ℚ] PUnit.{1}, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul r p => rw [Subsingleton.elim p 0, tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun f g => Units.ext (LinearMap.ext fun z => (h0 _).trans (h0 _).symm)⟩

/-- `Spec ℚ` corepresents `GL_0`. -/
def glZeroCorep :
    (Module.generalLinearGroupFunctor ℚ PUnit.{1} ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of ℚ ℚ) where
  homEquiv {Y} :=
    { toFun := fun _ => (1 : (Module.generalLinearGroupFunctor ℚ PUnit.{1}).obj Y)
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId ℚ Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => (subsingleton_glZero Y).allEq _ _ }
  homEquiv_comp _ _ := (subsingleton_glZero _).allEq _ _

/-- `GL_0` over `ℚ` is an affine group functor. -/
instance : (Module.generalLinearGroupFunctor ℚ PUnit.{1} ⋙ forget GrpCat).IsCorepresentable :=
  glZeroCorep.isCorepresentable

/-- The representation of the trivial group on the zero module. -/
def unitRep : Representation trivialRat PUnit.{1} where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => (subsingleton_glZero _).allEq _ _)

/-- Every `ℚ`-algebra map into `O(1) ≅ ℚ` is surjective. -/
theorem surjective_hom_ringOfFunctions {A : CommAlgCat.{0} ℚ}
    (f : A ⟶ ringOfFunctions (trivialRat ⋙ forget GrpCat)) : Function.Surjective f.hom := by
  intro b
  let e := trivialRatCorep.isoCoreprX
  refine ⟨algebraMap ℚ A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

/-- The representation of the trivial group on the zero module is faithful. -/
theorem isFaithful_unitRep : unitRep.IsFaithful :=
  surjective_hom_ringOfFunctions _

end AlgebraicGeometry.AffineGroupScheme.JordanDecompositionWidening
