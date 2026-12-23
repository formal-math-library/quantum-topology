import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic
import Canon.Lemmas.CategoryTheory.PolynomialUnitAction
import Mathlib.RepresentationTheory.FDRep
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Matrix.ToLin

universe w u v₁ u₁ v₂ u₂

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Limits Opposite

section Regular

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The regular module category `C` (Mathlib's `selfLeftAction`) has module associativity
constraint the associator of `C` and unit constraint its left unitor.
Catalogue: qt-def-module-category-over-a-monoidal-category-2. -/
theorem selfLeftAction_constraints (X Y Z : C) : αₗ X Y Z = α_ X Y Z ∧ λₗ[C] Z = λ_ Z :=
  ⟨rfl, rfl⟩

end Regular

section Dual

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]

/-- `∨M` acts by the left dual of EGNO, Mathlib's right dual: `X ⊙ op m = op (m ⊙ Xᘁ)`.
Catalogue: qt-con-dual-module-category. -/
theorem leftActionOnOppositeOfRightDual_actionObj [RightRigidCategory C]
    [(rightDualFunctor C).Monoidal] [MonoidalRightAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
    (X : C) (m : M) :
    letI := MonoidalRightAction.leftActionOnOppositeOfRightDual C M hμ
    X ⊙ₗ op m = op (m ⊙ᵣ Xᘁ) := rfl

/-- On morphisms `∨M` is contravariant through the right adjoint mate: `f ⊙ op m = op (m ⊙ fᘁ)`.
Catalogue: qt-con-dual-module-category. -/
theorem leftActionOnOppositeOfRightDual_actionHomLeft [RightRigidCategory C]
    [(rightDualFunctor C).Monoidal] [MonoidalRightAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
    {X Y : C} (f : X ⟶ Y) (m : M) :
    letI := MonoidalRightAction.leftActionOnOppositeOfRightDual C M hμ
    f ⊵ₗ op m = (m ⊴ᵣ fᘁ).op := rfl

/-- The associativity constraint of `∨M` is the opposite of `(m ⊙ Yᘁ) ⊙ Xᘁ ⟶ m ⊙ (Yᘁ ⊗ Xᘁ) ⟶
m ⊙ (X ⊗ Y)ᘁ`: the inverse right associator, then the canonical `Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ`.
Catalogue: qt-con-dual-module-category. -/
theorem leftActionOnOppositeOfRightDual_actionAssocIso_hom [RightRigidCategory C]
    [(rightDualFunctor C).Monoidal] [MonoidalRightAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
    (X Y : C) (m : M) :
    letI := MonoidalRightAction.leftActionOnOppositeOfRightDual C M hμ
    (αₗ X Y (op m)).hom =
      ((αᵣ m (Yᘁ : C) (Xᘁ : C)).inv ≫ m ⊴ᵣ (rightDualTensorIso X Y).inv).op := by
  have h : (Functor.OplaxMonoidal.δ (rightDualFunctor C) X Y).unmop.unop =
      (rightDualTensorIso X Y).inv :=
    (Iso.comp_hom_eq_id _).1
      ((congrArg (fun g : ((X ⊗ Y)ᘁ : C) ⟶ (Yᘁ : C) ⊗ (Xᘁ : C) =>
          (Functor.OplaxMonoidal.δ (rightDualFunctor C) X Y).unmop.unop ≫ g)
        (congrArg (fun f => f.unmop.unop) (hμ X Y)).symm).trans
      (congrArg (fun f => f.unmop.unop) (Functor.Monoidal.μ_δ (rightDualFunctor C) X Y)))
  exact congrArg
    (fun g : (Yᘁ : C) ⊗ (Xᘁ : C) ⟶ ((X ⊗ Y)ᘁ : C) => ((αᵣ m (Yᘁ : C) (Xᘁ : C)).inv ≫ m ⊴ᵣ g).op) h

/-- `∨N` acts by the right dual of EGNO, Mathlib's left dual: `op n ⊙ X = op (ᘁX ⊙ n)`.
Catalogue: qt-con-dual-module-category. -/
theorem rightActionOnOppositeOfLeftDual_actionObj [LeftRigidCategory C]
    [(leftDualFunctor C).Monoidal] [MonoidalLeftAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop)
    (X : C) (m : M) :
    letI := MonoidalLeftAction.rightActionOnOppositeOfLeftDual C M hμ
    op m ⊙ᵣ X = op ((ᘁX : C) ⊙ₗ m) := rfl

/-- `∨(∨M) ≅ M` on objects: `op (op m) ⊙ X = m ⊙ (ᘁX)ᘁ ≅ m ⊙ X`.
Catalogue: qt-con-dual-module-category. -/
theorem nonempty_dualDual_actionObj_iso [RigidCategory C] [(rightDualFunctor C).Monoidal]
    [(leftDualFunctor C).Monoidal] [MonoidalRightAction C M]
    (hμ : ∀ X Y : C,
      Functor.LaxMonoidal.μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop)
    (hμ' : ∀ X Y : C,
      Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop)
    (X : C) (m : M) :
    letI := MonoidalRightAction.leftActionOnOppositeOfRightDual C M hμ
    letI := MonoidalLeftAction.rightActionOnOppositeOfLeftDual C Mᵒᵖ hμ'
    Nonempty (unop (unop (op (op m) ⊙ᵣ X)) ≅ m ⊙ᵣ X) :=
  ⟨(MonoidalRightAction.actionLeft C m).mapIso
    (rightDualIso (RightRigidCategory.rightDual (ᘁX)).exact (LeftRigidCategory.leftDual X).exact)⟩

/-- The monoidal structure `leftDualFunctorMonoidal` on the left dual functor has the tensorator
that `hμ` asks for: `leftDualTensorIso`.
Catalogue: qt-con-dual-module-category. -/
theorem leftDualFunctorMonoidal_μ [LeftRigidCategory C] (X Y : C) :
    letI := leftDualFunctorMonoidal C
    Functor.LaxMonoidal.μ (leftDualFunctor C) X Y = (leftDualTensorIso X Y).hom.op.mop := rfl

/-- Mathlib's left dual `ᘁX` is EGNO's `*X`: `ᘁX ⊗ -` is right adjoint to `X ⊗ -` (EGNO (7.5) and
the sentence after it), the regular module category's `ᘁX ⊙ₗ -` and `X ⊙ₗ -`.
Catalogue: qt-con-dual-module-category. -/
theorem tensorLeft_adjunction_leftDual [LeftRigidCategory C] (X : C) :
    Nonempty (tensorLeft X ⊣ tensorLeft (ᘁX : C)) :=
  ⟨tensorLeftAdjunction (ᘁX) X⟩

/-- A concrete `∨N`: `N = Vec_ℚ` (`FGModuleCat ℚ`) over itself, with `leftDualFunctorMonoidal`;
`op ℚ² ⊙ ℚ³ = op (ᘁℚ³ ⊗ ℚ²)` has dimension `6`.
Catalogue: qt-con-dual-module-category. -/
theorem rightActionOnOppositeOfLeftDual_fgModuleCat_finrank :
    letI : LeftRigidCategory (FGModuleCat ℚ) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory (C := FGModuleCat ℚ)
    letI := leftDualFunctorMonoidal (FGModuleCat ℚ)
    letI := MonoidalLeftAction.rightActionOnOppositeOfLeftDual (FGModuleCat ℚ) (FGModuleCat ℚ)
      (fun _ _ => rfl)
    Module.finrank ℚ
      ((op (FGModuleCat.of ℚ (Fin 2 → ℚ)) ⊙ᵣ FGModuleCat.of ℚ (Fin 3 → ℚ) :
        (FGModuleCat ℚ)ᵒᵖ).unop : FGModuleCat ℚ) = 6 := by
  show Module.finrank ℚ (TensorProduct ℚ (Module.Dual ℚ (Fin 3 → ℚ)) (Fin 2 → ℚ)) = 6
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, Module.finrank_fin_fun,
    Module.finrank_fin_fun]

end Dual

section Discrete

/-- In `Discrete (Multiplicative ℕ)` acting on itself, `{m | 1 ≤ m}` is a module subcategory.
Catalogue: qt-def-module-subcategory. -/
theorem isLeftModuleSubcategory_one_le :
    ObjectProperty.IsLeftModuleSubcategory (Discrete (Multiplicative ℕ))
      (fun m : Discrete (Multiplicative ℕ) => 1 ≤ Multiplicative.toAdd m.as) where
  prop_actionObj c m hm := by
    show 1 ≤ Multiplicative.toAdd (c.as * m.as)
    rw [toAdd_mul]
    exact le_add_left hm

/-- In `Discrete (Multiplicative ℕ)` acting on itself, `{m | m = 0}` is not closed under the action.
Catalogue: qt-def-module-subcategory. -/
theorem not_isLeftModuleSubcategory_eq_zero :
    ¬ ObjectProperty.IsLeftModuleSubcategory (Discrete (Multiplicative ℕ))
      (fun m : Discrete (Multiplicative ℕ) => Multiplicative.toAdd m.as = 0) := fun h =>
  Nat.one_ne_zero
    (h.prop_actionObj (⟨Multiplicative.ofAdd 1⟩ : Discrete (Multiplicative ℕ))
      (m := ⟨Multiplicative.ofAdd 0⟩) rfl)

end Discrete

section Multitensor

variable {k : Type*} [Field k]

/-- In a module category over `C`, `c ↦ c ⊙ m` preserves monomorphisms (exactness in the first
variable).
Catalogue: qt-def-module-category-over-a-multitensor-category. -/
theorem mono_actionHomLeft {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {M : Type u₂}
    [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [IsLocallyFiniteLeftModuleCategory k C M] {c c' : C} (f : c ⟶ c') [Mono f] (m : M) :
    Mono (f ⊵ₗ m) := by
  have := IsLocallyFiniteLeftModuleCategory.preservesFiniteLimits_actionRight (k := k) (C := C) m
  exact (MonoidalLeftAction.actionRight C m).map_mono f

/-- A rigid locally finite abelian `k`-linear monoidal category (e.g. a multitensor category) is a
module category over itself (EGNO's example for Definition 7.3.1).
Catalogue: qt-def-module-category-over-a-multitensor-category. -/
theorem isLocallyFiniteLeftModuleCategory_self {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsLocallyFiniteAbelian k C] : IsLocallyFiniteLeftModuleCategory k C C where
  add_actionHomLeft := by intros; simp
  smul_actionHomLeft := by intros; simp
  actionHomRight_add := by intros; simp
  actionHomRight_smul := by intros; simp
  finiteDimensional_hom := IsLocallyFiniteAbelian.finiteDimensional_hom
  isFiniteLengthObject := IsLocallyFiniteAbelian.isFiniteLengthObject k
  preservesFiniteLimits_actionRight m := by
    have : (tensorRight m).IsRightAdjoint := (tensorRightAdjunction (ᘁm) m).isRightAdjoint
    change PreservesFiniteLimits (tensorRight m)
    infer_instance
  preservesFiniteColimits_actionRight m := by
    have : (tensorRight m).IsLeftAdjoint := (tensorRightAdjunction m mᘁ).isLeftAdjoint
    change PreservesFiniteColimits (tensorRight m)
    infer_instance

/-- Not a module category, because the action is not exact in the first variable: the monoidal
category `PolyUnit`, with one object and the polynomials over `ℚ` as its endomorphisms, acts on
the finite-dimensional rational vector spaces, a polynomial `p` acting as the scalar `p(0)`.
The action is bilinear, the vector spaces form a locally finite abelian category, and the one
object acts as the identity functor, which is exact; but the monomorphism `X` of `PolyUnit` acts
on the line `ℚ` as zero, which is not a monomorphism. -/
theorem not_isLocallyFiniteLeftModuleCategory_polyUnit :
    ¬ IsLocallyFiniteLeftModuleCategory ℚ PolyUnit (FGModuleCat.{0} ℚ) := fun h => by
  have := PolyUnit.mono_varX
  have hm : Mono (PolyUnit.varX ⊵ₗ (FGModuleCat.of ℚ ℚ)) :=
    mono_actionHomLeft (k := ℚ) PolyUnit.varX _
  rw [PolyUnit.actionHomLeft_varX] at hm
  have hz : IsZero (FGModuleCat.of ℚ ℚ) := IsZero.of_mono_zero _ (FGModuleCat.of ℚ ℚ)
  have h1 := congrArg (fun f : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ => f.hom.hom (1 : ℚ))
    (hz.eq_of_src (𝟙 _) 0)
  exact one_ne_zero h1

/-- Not a module category, because the category acted on is not locally finite: the category
of all rational vector spaces acts on itself by the tensor product, but the morphisms from the
line `ℚ` to a space of infinite dimension form a space of infinite dimension. -/
theorem not_isLocallyFiniteLeftModuleCategory_moduleCat :
    ¬ IsLocallyFiniteLeftModuleCategory ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) := fun h => by
  have := h.finiteDimensional_hom (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ (ℕ →₀ ℚ))
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv
    ((ModuleCat.homLinearEquiv (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ (ℕ →₀ ℚ))
      (S := ℚ)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ (ℕ →₀ ℚ)))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

end Multitensor

section Component

/-- The component `M₁ = Vec_ℚ ⊕ 0` of the exact `Vec_ℚ`-module category `M = Vec_ℚ ⊕ Vec_ℚ`
(`prodLeftAction` of two regular actions): the simple objects of `M` fall into the two classes
`{(ℚ, 0)}` and `{(0, ℚ)}`, and the objects whose simple subquotients lie in the first class are
those with zero second component. In EGNO the component of a class is the full subcategory of
objects whose simple subquotients all lie in that class; here we check that this subcategory is
closed under the action (EGNO, Tensor categories, §7.6, pdf p. 157). -/
theorem vecSummandSubcat :
    ObjectProperty.IsLeftModuleSubcategory (FGModuleCat.{0} ℚ)
      (fun m : FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ => IsZero m.2) where
  prop_actionObj c m hm := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    change 𝟙 (c ⊗ m.2) = 0
    rw [← MonoidalCategory.whiskerLeft_id, hm.eq_of_src (𝟙 m.2) 0,
      MonoidalPreadditive.whiskerLeft_zero]

end Component

end CategoryTheory

open CategoryTheory Limits

namespace RepresentationTheory

section Projective

variable {k : Type*} [Field k] {L : Type*} [Group L] {V : Type*} [AddCommGroup V] [Module k V]

/-- A projective representation with trivial multiplier `ψ = 1` is an ordinary representation:
`ρ` is a group homomorphism `L →* GL(V)`.
Catalogue: qt-def-projective-representation. -/
theorem ProjectiveRepresentation.exists_monoidHom_of_one (ρ : ProjectiveRepresentation k L V 1) :
    ∃ R : L →* LinearMap.GeneralLinearGroup k V, ⇑R = ρ.toFun :=
  ⟨MonoidHom.mk' ρ.toFun fun g h => Units.ext (by simpa using (ρ.map_mul g h).symm), rfl⟩

/-- Every ordinary representation `L →* GL(V)` is a projective representation with `ψ = 1`.
Catalogue: qt-def-projective-representation. -/
theorem ProjectiveRepresentation.exists_of_monoidHom (R : L →* LinearMap.GeneralLinearGroup k V) :
    ∃ ρ : ProjectiveRepresentation k L V 1, ρ.toFun = ⇑R :=
  ⟨⟨R, fun g h => by simp⟩, rfl⟩

/-- The scalar `2 ∈ GL(ℚ)`. -/
noncomputable def ModuleCategoryBasicSanity.twoScalar : LinearMap.GeneralLinearGroup ℚ ℚ :=
  Units.map (algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom (Units.mk0 2 two_ne_zero)

open ModuleCategoryBasicSanity in
/-- With the constant multiplier `ψ = 2`, the constant map `ρ = 2` is a projective representation
(`ρ g ρ h = 4 = 2 · ρ (g h)`), fixing the side on which `ψ` enters.
Catalogue: qt-def-projective-representation. -/
theorem ProjectiveRepresentation.nonempty_const_two (L : Type*) [Group L] :
    Nonempty (ProjectiveRepresentation ℚ L ℚ (fun _ => Units.mk0 2 two_ne_zero)) :=
  ⟨⟨fun _ => twoScalar, fun g h => by simp [twoScalar, Algebra.smul_def]⟩⟩

/-- The value at the identity is the scalar `ψ(1, 1)`: from `ρ(1) ρ(1) = ψ(1, 1) ρ(1)` and the
invertibility of `ρ(1)`. With the multiplier on the other side it would be `ψ(1, 1)⁻¹`. -/
theorem ProjectiveRepresentation.toFun_one {ψ : L × L → kˣ} (ρ : ProjectiveRepresentation k L V ψ) :
    (ρ.toFun 1 : V →ₗ[k] V) = (ψ (1, 1) : k) • (1 : V →ₗ[k] V) := by
  have h := ρ.map_mul 1 1
  rw [mul_one] at h
  have h2 := congrArg (fun f => ((ρ.toFun 1)⁻¹ : LinearMap.GeneralLinearGroup k V).1 * f) h
  simp only [← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm] at h2
  exact h2

/-- A projective representation restricts to a homomorphism up to the scalars `ψ(g, h)`:
`ρ(g) (ρ(h) v) = ψ(g, h) ρ(gh) v`. -/
theorem ProjectiveRepresentation.toFun_apply_apply {ψ : L × L → kˣ}
    (ρ : ProjectiveRepresentation k L V ψ) (g h : L) (v : V) :
    (ρ.toFun g : V →ₗ[k] V) ((ρ.toFun h : V →ₗ[k] V) v) =
      (ψ (g, h) : k) • (ρ.toFun (g * h) : V →ₗ[k] V) v :=
  congrArg (fun f : V →ₗ[k] V => f v) (ρ.map_mul g h)

/-- On the trivial group with the constant multiplier `2`, multiplication by `2` on `ℚ` is a
projective representation: `2 · 2 = 2 · 2`. The side of the multiplier matters here: with
`ψ(g, h) ρ(g) ρ(h) = ρ(gh)` the only such representation would be multiplication by `1/2`. -/
theorem ProjectiveRepresentation.exists_toFun_punit_apply_eq_two :
    ∃ ρ : ProjectiveRepresentation ℚ PUnit ℚ (fun _ => Units.mk0 2 two_ne_zero),
      (ρ.toFun PUnit.unit : ℚ →ₗ[ℚ] ℚ) 1 = 2 := by
  refine ⟨⟨fun _ => Units.map (algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom
    (Units.mk0 2 two_ne_zero), fun g h => ?_⟩, ?_⟩
  · ext
    simp [Algebra.smul_def]
  · simp

/-- The trivial representation of `ℤ` on `ℚ`, as an object of `Rep^1(ℤ)`. -/
abbrev ModuleCategoryBasicSanity.trivialProjRep : ProjRep.{0, 0, 0} ℚ (Multiplicative ℤ) 1 :=
  ⟨ℚ, ⟨fun _ => 1, fun _ _ => by simp⟩⟩

/-- The representation `n ↦ 2ⁿ` of `ℤ` on `ℚ`, as an object of `Rep^1(ℤ)`. -/
noncomputable abbrev ModuleCategoryBasicSanity.twoPowProjRep :
    ProjRep.{0, 0, 0} ℚ (Multiplicative ℤ) 1 :=
  ⟨ℚ, ⟨fun g => twoScalar ^ Multiplicative.toAdd g, fun g h => by simp [zpow_add]⟩⟩

open ModuleCategoryBasicSanity in
/-- Every morphism in `Rep^1(ℤ)` from the trivial representation to `n ↦ 2ⁿ` on `ℚ` is zero
(morphisms are equivariant, not arbitrary linear maps).
Catalogue: qt-def-category-of-projective-representations. -/
theorem ProjRep.hom_trivial_twoPow_eq_zero (f : trivialProjRep ⟶ twoPowProjRep) (v : ℚ) :
    ProjRep.Hom.toLinearMap f v = (0 : ℚ) := by
  have h := ProjRep.Hom.comm f (Multiplicative.ofAdd 1) v
  simp [twoScalar] at h
  linarith

/-- The zero space with the unique (zero) projective representation, for any multiplier `ψ`. -/
abbrev ModuleCategoryBasicSanity.zeroProjRep (k : Type w) [Field k] (L : Type u₁) [Group L]
    (ψ : L × L → kˣ) :
    ProjRep.{w, u₁, u} k L ψ :=
  ⟨PUnit, ⟨1, fun _ _ => Subsingleton.elim _ _⟩⟩

open ModuleCategoryBasicSanity in
/-- The zero space is a zero object of `Rep^ψ(L)`, for every multiplier `ψ` (its identity is the
zero intertwiner).
Catalogue: qt-def-category-of-projective-representations. -/
theorem ProjRep.isZero_zeroProjRep (k : Type w) [Field k] (L : Type u₁) [Group L]
    (ψ : L × L → kˣ) : IsZero (zeroProjRep k L ψ : ProjRep.{w, u₁, u} k L ψ) :=
  (IsZero.iff_id_eq_zero _).2 (ProjRep.Hom.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

/-- The ordinary representation of `L` carried by an object of `Rep^1(L)`. -/
noncomputable def ModuleCategoryBasicSanity.toRepresentation {k : Type w} [Field k]
    {L : Type u₁} [Group L] (X : ProjRep.{w, u₁, w} k L 1) : Representation k L X.V :=
  (Units.coeHom _).comp (MonoidHom.mk' X.ρ.toFun fun g h => Units.ext (by
    simpa using (X.ρ.map_mul g h).symm))

open ModuleCategoryBasicSanity in
/-- The comparison functor `Rep^1(L) ⥤ FDRep k L`: same space, same action, same linear maps. -/
noncomputable def ModuleCategoryBasicSanity.toFDRep {k : Type w} [Field k] {L : Type u₁}
    [Group L] : ProjRep.{w, u₁, w} k L 1 ⥤ FDRep k L where
  obj X := FDRep.of (toRepresentation X)
  map f :=
    { hom := FGModuleCat.ofHom f.toLinearMap
      comm := fun g => FGModuleCat.hom_ext (LinearMap.ext fun v => f.comm g v) }

open ModuleCategoryBasicSanity in
/-- EGNO's identification `Rep^1(L) = Rep(L)`, with `Rep(L)` the finite-dimensional representations
(Mathlib's `FDRep k L`): there is a `k`-linear equivalence `Rep^1(L) ≌ FDRep k L`. The functor
`toFDRep` is fully faithful (intertwiners are the morphisms of `FDRep`) and essentially surjective
(a representation `L →* End V` is a projective one with `ψ = 1`).
Catalogue: qt-def-category-of-projective-representations. -/
theorem ProjRep.exists_linear_isEquivalence_fdRep (k : Type w) [Field k] (L : Type u₁)
    [Group L] :
    ∃ (F : ProjRep.{w, u₁, w} k L 1 ⥤ FDRep k L) (_ : F.Additive),
      F.Linear k ∧ F.IsEquivalence := by
  have hff : (toFDRep (k := k) (L := L)).FullyFaithful :=
    { preimage := fun {X Y} f => ⟨f.hom.hom.hom, fun g v =>
        congrArg (fun φ : (toFDRep.obj X).V ⟶ (toFDRep.obj Y).V => φ.hom.hom v) (f.comm g)⟩
      map_preimage := fun _ => rfl
      preimage_map := fun _ => rfl }
  have : (toFDRep (k := k) (L := L)).Full := hff.full
  have : (toFDRep (k := k) (L := L)).Faithful := hff.faithful
  have : (toFDRep (k := k) (L := L)).EssSurj :=
    ⟨fun V => ⟨⟨V, ⟨fun g => ⟨V.ρ g, V.ρ g⁻¹, by simp [← map_mul], by simp [← map_mul]⟩,
      fun g h => by simp⟩⟩, ⟨Action.mkIso (Iso.refl _) fun _ => rfl⟩⟩⟩
  exact ⟨toFDRep, ⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩, { }⟩

end Projective

end RepresentationTheory

noncomputable section

namespace CategoryTheory.ModuleCategoryBasicSanity.Prep

/-- Finite-dimensional `ℚ`-vector spaces. -/
abbrev Vec := FGModuleCat.{0} ℚ

/-- `Vec_ℚ` is rigid (left duals from right duals through the symmetry). -/
@[instance_reducible]
def vecRigid : RigidCategory Vec := BraidedCategory.rigidCategoryOfRightRigidCategory

/-- A monomorphism of `Vec_ℚ` is injective. -/
lemma vec_injective_of_mono {X Y : Vec} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ Vec (ModuleCat.{0} ℚ)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- The dimension of a subobject is strictly monotone in the subobject. -/
lemma vec_finrank_strictMono (X : Vec) :
    StrictMono fun S : Subobject X => Module.finrank ℚ (S : Vec).obj := by
  intro S T hST
  have : Module.Finite ℚ (T : Vec).obj := (T : Vec).property
  have : Module.Finite ℚ (S : Vec).obj := (S : Vec).property
  let g := Subobject.ofLE S T hST.le
  have hinj : Function.Injective g.hom.hom := vec_injective_of_mono g
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
  have : IsIso ((forget₂ Vec (ModuleCat.{0} ℚ)).map g) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
  have : IsIso g := isIso_of_reflects_iso g (forget₂ Vec (ModuleCat.{0} ℚ))
  exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)

/-- `Vec_ℚ` is locally finite. -/
theorem vec_isLocallyFiniteAbelian : IsLocallyFiniteAbelian ℚ Vec where
  finiteDimensional_hom _ _ := inferInstance
  isFiniteLengthObject X := by
    have : Module.Finite ℚ X.obj := X.property
    let d : Subobject X → Fin (Module.finrank ℚ X.obj + 1) := fun S =>
      ⟨Module.finrank ℚ (S : Vec).obj, by
        have : Module.Finite ℚ (S : Vec).obj := (S : Vec).property
        exact Nat.lt_succ_of_le
          (LinearMap.finrank_le_finrank_of_injective (vec_injective_of_mono S.arrow))⟩
    have hd : StrictMono d := fun S T h => by
      change Module.finrank ℚ _ < Module.finrank ℚ _
      exact vec_finrank_strictMono X h
    exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
        not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
      (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
        not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

end CategoryTheory.ModuleCategoryBasicSanity.Prep

namespace RepresentationTheory.ModuleCategoryBasicSanity.Prep

/-- The Klein four-group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

/-- The Pauli matrix `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

/-- The Pauli matrix `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

/-- `X` as a unit (`X² = 1`). -/
def pauliXUnit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨pauliX, pauliX, by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]⟩

/-- `Z` as a unit (`Z² = 1`). -/
def pauliZUnit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨pauliZ, pauliZ, by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]⟩

/-- The unit `Xᵃ Zᵇ`. -/
def pauliUnit (a b : ZMod 2) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  pauliXUnit ^ a.val * pauliZUnit ^ b.val

/-- The sign `(-1)^{bc}`. -/
def pauliSign (b c : ZMod 2) : ℚˣ := if b = 1 ∧ c = 1 then -1 else 1

/-- `(0 : ZMod 2).val = 0`. -/
lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl

/-- `(1 : ZMod 2).val = 1`. -/
lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-- `1 + 1 = 0` in `ZMod 2`. -/
lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-- `Xᵃ Zᵇ Xᶜ Zᵈ = (-1)^{bc} X^{a+c} Z^{b+d}` (`ZX = -XZ`). -/
lemma pauliUnit_mul (a b c d : ZMod 2) :
    ((pauliUnit a b : Matrix (Fin 2) (Fin 2) ℚ) * pauliUnit c d) =
      ((pauliSign b c : ℚˣ) : ℚ) • (pauliUnit (a + c) (b + d) : Matrix (Fin 2) (Fin 2) ℚ) := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> rcases h2 c with rfl | rfl <;>
    rcases h2 d with rfl | rfl <;>
    simp only [pauliUnit, pauliSign, Units.val_mul, zmod2_val_zero,
      zmod2_val_one, zmod2_one_add_one, add_zero, zero_add, pow_zero, pow_one] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliXUnit, pauliZUnit, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

/-- The Schur multiplier `ψ((a, b), (c, d)) = (-1)^{bc}` of the Pauli representation. -/
def pauliCocycle : Klein × Klein → ℚˣ :=
  fun p => pauliSign (Multiplicative.toAdd p.1).2 (Multiplicative.toAdd p.2).1

end RepresentationTheory.ModuleCategoryBasicSanity.Prep

namespace CategoryTheory

/-- `Vec_ℚ`, a fusion category, is a module category over itself through its regular action
(EGNO's example for Definition 7.3.1); `Vec_ℚ` has the non-zero simple object `ℚ`.
Catalogue: qt-def-module-category-over-a-multitensor-category. -/
theorem vecSelf_prepWitness :
    IsLocallyFiniteLeftModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  letI := ModuleCategoryBasicSanity.Prep.vecRigid
  haveI := ModuleCategoryBasicSanity.Prep.vec_isLocallyFiniteAbelian
  isLocallyFiniteLeftModuleCategory_self

end CategoryTheory

namespace RepresentationTheory

open ModuleCategoryBasicSanity.Prep

/-- The Pauli projective representation of `ℤ/2 × ℤ/2` on `ℚ²`, `(a, b) ↦ Xᵃ Zᵇ`, with Schur
multiplier `ψ((a, b), (c, d)) = (-1)^{bc}`, whose class in `H²(ℤ/2 × ℤ/2, ℚˣ)` is non-trivial.
Catalogue: qt-def-projective-representation. -/
def pauliRep_prepWitness :
    ProjectiveRepresentation ℚ Klein (Fin 2 → ℚ) pauliCocycle where
  toFun g := Units.map (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toMonoidHom
    (pauliUnit (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2)
  map_mul g h := by
    change Matrix.toLinAlgEquiv' _ * Matrix.toLinAlgEquiv' _ =
      ((pauliCocycle (g, h) : ℚˣ) : ℚ) • Matrix.toLinAlgEquiv' _
    rw [← map_mul, ← map_smul, pauliUnit_mul]
    rfl

/-- The Pauli representation as an object of `Rep^ψ(ℤ/2 × ℤ/2)`, on the `2`-dimensional space
`ℚ²`, with the non-trivial multiplier `(-1)^{bc}`.
Catalogue: qt-def-category-of-projective-representations. -/
def pauliProjRep_prepWitness : ProjRep.{0, 0, 0} ℚ Klein pauliCocycle :=
  ⟨Fin 2 → ℚ, pauliRep_prepWitness⟩

/-- The scalar intertwiner `2 · id` of the Pauli object of `Rep^ψ(ℤ/2 × ℤ/2)`: neither zero nor
the identity (by Schur's lemma every endomorphism of this irreducible object is a scalar).
Catalogue: qt-def-category-of-projective-representations. -/
def pauliTwoHom_prepWitness : ProjRep.Hom pauliProjRep_prepWitness pauliProjRep_prepWitness where
  toLinearMap := (2 : ℚ) • LinearMap.id
  comm g v := by simp

/-- The objects of `Rep^ψ(L)` are the `ψ`-projective representations for the given multiplier
`ψ`: every `ψ`-projective representation on a finite-dimensional space is the representation of an
object of `Rep^ψ(L)`. Catches a `Rep^ψ(L)` whose objects carry the multiplier `1` whatever `ψ`
(right at `ψ = 1`, wrong at the Pauli multiplier `(-1)^{bc}` of `pauliProjRep_prepWitness`).
Catalogue: qt-def-category-of-projective-representations. -/
theorem ProjRep.ρ_mk {k : Type w} [Field k] {L : Type u₁} [Group L] {ψ : L × L → kˣ}
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : ProjectiveRepresentation k L V ψ) :
    (ProjRep.mk V ρ : ProjRep.{w, u₁, u} k L ψ).ρ = ρ := rfl

/-- Objects of `Rep^ψ(L)` need not be representations: for the Klein four-group with the Pauli
multiplier there is an object on a non-zero space in which the operators of two group elements
anticommute, `ρ(g) ρ(h) = -ρ(h) ρ(g)`. No representation of a commutative group does this. -/
theorem ProjRep.exists_anticommuting_klein :
    ∃ (ψ : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) → ℚˣ)
      (X : ProjRep.{0, 0, 0} ℚ (Multiplicative (ZMod 2 × ZMod 2)) ψ)
      (g h : Multiplicative (ZMod 2 × ZMod 2)), Nontrivial X.V ∧
        (X.ρ.toFun g : X.V →ₗ[ℚ] X.V) * (X.ρ.toFun h : X.V →ₗ[ℚ] X.V) =
          -((X.ρ.toFun h : X.V →ₗ[ℚ] X.V) * (X.ρ.toFun g : X.V →ₗ[ℚ] X.V)) := by
  refine ⟨pauliCocycle, pauliProjRep_prepWitness, Multiplicative.ofAdd (1, 0),
    Multiplicative.ofAdd (0, 1), inferInstanceAs (Nontrivial (Fin 2 → ℚ)), ?_⟩
  have h1 := pauliRep_prepWitness.map_mul (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
  have h2 := pauliRep_prepWitness.map_mul (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))
  have e1 : pauliCocycle (Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)) = 1 := by
    simp [pauliCocycle, pauliSign]
  have e2 : pauliCocycle (Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0)) = -1 := by
    simp [pauliCocycle, pauliSign]
  rw [e1] at h1
  rw [e2, mul_comm (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))] at h2
  have h3 : (pauliRep_prepWitness.toFun (Multiplicative.ofAdd (1, 0)) :
        (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) *
      (pauliRep_prepWitness.toFun (Multiplicative.ofAdd (0, 1)) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) =
      -((pauliRep_prepWitness.toFun (Multiplicative.ofAdd (0, 1)) :
          (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) *
        (pauliRep_prepWitness.toFun (Multiplicative.ofAdd (1, 0)) :
          (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))) := by
    rw [h1, h2]
    ext v i
    simp
  exact h3

/-- Schur's lemma for the Pauli object: if two group elements act on an object of `Rep^ψ(L)` by
the Pauli matrices `X` (exchange of the coordinates) and `Z` (sign on the second coordinate) in
some basis, then every endomorphism of the object is a scalar. -/
theorem ProjRep.Hom.exists_eq_smul_id_of_pauli {L : Type} [Group L] {ψ : L × L → ℚˣ}
    (X : ProjRep.{0, 0, 0} ℚ L ψ) (e : X.V ≃ₗ[ℚ] (Fin 2 → ℚ)) (a b : L)
    (ha : ∀ v, e ((X.ρ.toFun a : X.V →ₗ[ℚ] X.V) v) = ![e v 1, e v 0])
    (hb : ∀ v, e ((X.ρ.toFun b : X.V →ₗ[ℚ] X.V) v) = ![e v 0, -e v 1])
    (f : ProjRep.Hom X X) : ∃ c : ℚ, f.toLinearMap = c • LinearMap.id := by
  set w₀ : X.V := e.symm ![1, 0] with hw₀
  have ew₀ : e w₀ = ![1, 0] := e.apply_symm_apply _
  have hbw₀ : (X.ρ.toFun b : X.V →ₗ[ℚ] X.V) w₀ = w₀ := by
    apply e.injective
    rw [hb, ew₀]
    ext i
    fin_cases i <;> simp
  have hq : e (f.toLinearMap w₀) 1 = 0 := by
    have h := congrArg (fun x => e x 1) (f.comm b w₀)
    simp only [hbw₀, hb] at h
    simp at h
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℚ, e (f.toLinearMap w₀) 0 = c := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hf₀ : f.toLinearMap w₀ = c • w₀ := by
    apply e.injective
    rw [map_smul, ew₀]
    ext i
    fin_cases i <;> simp [hq, hc]
  have ew₁ : e ((X.ρ.toFun a : X.V →ₗ[ℚ] X.V) w₀) = ![0, 1] := by
    rw [ha, ew₀]
    ext i
    fin_cases i <;> simp
  have hf₁ : f.toLinearMap ((X.ρ.toFun a : X.V →ₗ[ℚ] X.V) w₀) =
      c • (X.ρ.toFun a : X.V →ₗ[ℚ] X.V) w₀ := by
    rw [f.comm a w₀, hf₀, map_smul]
  refine LinearMap.ext fun v => ?_
  have hv : v = e v 0 • w₀ + e v 1 • (X.ρ.toFun a : X.V →ₗ[ℚ] X.V) w₀ := by
    apply e.injective
    rw [map_add, map_smul, map_smul, ew₀, ew₁]
    ext i
    fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, hf₀, hf₁]
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_add]
  rw [smul_comm (e v 0), smul_comm (e v 1)]

/-- Over the Klein four-group some multiplier has an object of dimension two all of whose
endomorphisms are scalars: the Pauli object. For the multiplier `1` this cannot happen, since the
group is commutative, so that the operators of a representation are themselves endomorphisms. -/
theorem ProjRep.exists_finrank_two_end_eq_smul_id :
    ∃ (ψ : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) → ℚˣ)
      (X : ProjRep.{0, 0, 0} ℚ (Multiplicative (ZMod 2 × ZMod 2)) ψ),
      Module.finrank ℚ X.V = 2 ∧
        ∀ f : ProjRep.Hom X X, ∃ c : ℚ, f.toLinearMap = c • LinearMap.id := by
  refine ⟨pauliCocycle, pauliProjRep_prepWitness, Module.finrank_fin_fun ℚ, fun f => ?_⟩
  refine ProjRep.Hom.exists_eq_smul_id_of_pauli pauliProjRep_prepWitness
    (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
    (fun (v : Fin 2 → ℚ) => ?_) (fun (v : Fin 2 → ℚ) => ?_) f
  · change Matrix.mulVec ((pauliUnit 1 0 : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℚ) v = ![v 1, v 0]
    ext i
    fin_cases i <;> simp [pauliUnit, zmod2_val_one, pauliXUnit, pauliX, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · change Matrix.mulVec ((pauliUnit 0 1 : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℚ) v = ![v 0, -v 1]
    ext i
    fin_cases i <;> simp [pauliUnit, zmod2_val_one, pauliZUnit, pauliZ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

end RepresentationTheory

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

/-- Agreement of `MonoidalCategory.BimoduleAction` with EGNO Definition 7.1.7: a `(C, D)`-bimodule
action on `M` (left `C`-action, right `D`-action) is exactly a family of isomorphisms
`b_{X,M,Z} : (X ⊙ M) ⊙ Z ≅ X ⊙ (M ⊙ Z)`, natural in `X`, `M`, `Z`, satisfying EGNO's two
coherence diagrams (the pentagon against the left associativity constraint `m` and the one against
the right one `n`) together with the two unit triangles (against `λₗ` and `ρᵣ`) of DSPS 2.2.6 /
BJS 2.23, which EGNO 7.1.7 does not list.
Catalogue: qt-def-bimodule-category-2. -/
theorem nonempty_bimoduleAction_iff (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] (M : Type u) [Category.{w} M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] :
    Nonempty (MonoidalCategory.BimoduleAction C D M) ↔
      ∃ β : ∀ (X : C) (m : M) (Z : D), (X ⊙ₗ m) ⊙ᵣ Z ≅ X ⊙ₗ (m ⊙ᵣ Z),
        (∀ {X X' : C} (f : X ⟶ X') (m : M) (Z : D),
          (f ⊵ₗ m) ⊵ᵣ Z ≫ (β X' m Z).hom = (β X m Z).hom ≫ f ⊵ₗ (m ⊙ᵣ Z)) ∧
        (∀ (X : C) {m m' : M} (g : m ⟶ m') (Z : D),
          (X ⊴ₗ g) ⊵ᵣ Z ≫ (β X m' Z).hom = (β X m Z).hom ≫ X ⊴ₗ (g ⊵ᵣ Z)) ∧
        (∀ (X : C) (m : M) {Z Z' : D} (h : Z ⟶ Z'),
          (X ⊙ₗ m) ⊴ᵣ h ≫ (β X m Z').hom = (β X m Z).hom ≫ X ⊴ₗ (m ⊴ᵣ h)) ∧
        (∀ (X Y : C) (m : M) (Z : D),
          (β (X ⊗ Y) m Z).hom ≫ (αₗ X Y (m ⊙ᵣ Z)).hom =
            (αₗ X Y m).hom ⊵ᵣ Z ≫ (β X (Y ⊙ₗ m) Z).hom ≫ X ⊴ₗ (β Y m Z).hom) ∧
        (∀ (X : C) (m : M) (Z W : D),
          (β X m (Z ⊗ W)).hom ≫ X ⊴ₗ (αᵣ m Z W).hom =
            (αᵣ (X ⊙ₗ m) Z W).hom ≫ (β X m Z).hom ⊵ᵣ W ≫ (β X (m ⊙ᵣ Z) W).hom) ∧
        (∀ (m : M) (Z : D), (β (𝟙_ C) m Z).hom ≫ (λₗ (m ⊙ᵣ Z)).hom = (λₗ m).hom ⊵ᵣ Z) ∧
        (∀ (X : C) (m : M), (β X m (𝟙_ D)).hom ≫ X ⊴ₗ (ρᵣ m).hom = (ρᵣ (X ⊙ₗ m)).hom) :=
  ⟨fun ⟨h⟩ => ⟨h.middleAssoc, h.middleAssoc_naturality_left, h.middleAssoc_naturality_mid,
      h.middleAssoc_naturality_right, h.pentagon_left, h.pentagon_right, h.triangle_left,
      h.triangle_right⟩,
    fun ⟨β, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨⟨β, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩⟩

end CategoryTheory

end

