import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer
import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining


universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- The restriction of a group functor on commutative `k`-algebras to the commutative `K`-algebras,
`K` a `k`-algebra. -/
abbrev restrictBase (K : Type u) [CommRing K] [Algebra k K] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    CommAlgCat.{u} K ⥤ GrpCat.{u} :=
  CommAlgCat.restrictScalarsAlgebraMap k K ⋙ G

/-- The group of values of a group functor at the algebra `K`. -/
abbrev valueGroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (K : Type u) [CommRing K] [Algebra k K] :
    Type u :=
  G.obj (CommAlgCat.of k K)

abbrev weilRestrictionMultiplicativeGroup (F L : Type u) [CommRing F] [CommRing L] [Algebra F L] :
    CommAlgCat.{u} F ⥤ GrpCat.{u} :=
  AlgebraicGroup.weilRestriction L (multiplicativeGroup F)

variable {T : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V] [Module k V]

def Representation.weightSpace (K : Type u) [Field K] [Algebra k K] (ρ : Representation T V)
    (χ : CommAlgCat.restrictScalarsAlgebraMap k K ⋙ T ⟶ multiplicativeGroup K) :
    Submodule K (K ⊗[k] V) :=
  ⨅ (R : CommAlgCat.{u} K) (t : T.obj ((CommAlgCat.restrictScalarsAlgebraMap k K).obj R)),
    letI : Algebra k R := Algebra.compHom R (algebraMap k K)
    haveI : IsScalarTower k K R := .of_algebraMap_eq' rfl
    LinearMap.ker (((Units.val (α := Module.End R (R ⊗[k] V))
      ((ρ.app ((CommAlgCat.restrictScalarsAlgebraMap k K).obj R)).hom t)) -
        ((χ.app R).hom t : Rˣ).val • (1 : Module.End R (R ⊗[k] V))).restrictScalars K ∘ₗ
      AlgebraTensorModule.rTensor k V (Algebra.linearMap K R))

def Representation.WeightOccurs (K : Type u) [Field K] [Algebra k K] (ρ : Representation T V)
    (χ : CommAlgCat.restrictScalarsAlgebraMap k K ⋙ T ⟶ multiplicativeGroup K) : Prop :=
  ρ.weightSpace K χ ≠ ⊥

section Dual

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} [Module.Free k V] [Module.Finite k V]


abbrev Representation.dualBaseChange (R : Type u) [CommRing R] [Algebra k R] :
    R ⊗[k] Module.Dual k V ≃ₗ[R] Module.Dual R (R ⊗[k] V) :=
  IsBaseChange.toDualBaseChange (TensorProduct.isBaseChange k V R)

theorem Representation.dualBaseChange_tmul {R : Type u} [CommRing R] [Algebra k R] (a b : R)
    (f : Module.Dual k V) (v : V) :
    dualBaseChange (V := V) R (a ⊗ₜ f) (b ⊗ₜ v) = b * (a * algebraMap k R (f v)) := by
  have : (b ⊗ₜ[k] v : R ⊗[k] V) = b • (TensorProduct.mk k R V 1 v) := by
    simp only [mk_apply, smul_tmul', smul_eq_mul, mul_one]
  rw [this, LinearMap.map_smul, IsBaseChange.toDualBaseChange_tmul, smul_eq_mul]

theorem Representation.dualBaseChange_rTensor {R S : Type u} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (x : R ⊗[k] Module.Dual k V) (y : R ⊗[k] V) :
    dualBaseChange S (φ.toLinearMap.rTensor _ x) (φ.toLinearMap.rTensor V y) =
      φ (dualBaseChange R x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a f =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b v =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, dualBaseChange_tmul, map_mul,
        AlgHom.commutes]


def Representation.dualApp (ρ : Representation G V) (R : CommAlgCat.{u} k) :
    _root_.Representation R (G.obj R) (R ⊗[k] Module.Dual k V) where
  toFun g := (dualBaseChange (V := V) R).symm.conj
    (_root_.Representation.dual
      ((Units.coeHom _).comp (ρ.app R).hom : _root_.Representation R (G.obj R) (R ⊗[k] V)) g)
  map_one' := by
    ext x
    simp only [map_one, Module.End.one_eq_id, LinearEquiv.conj_apply, LinearEquiv.symm_symm,
      AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_comp, curry_apply,
      LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.comp_id, LinearEquiv.symm_apply_apply, LinearMap.restrictScalars_id,
      LinearMap.id_coe, id_eq]
  map_mul' g h := by
    rw [map_mul, Module.End.mul_eq_comp, LinearEquiv.conj_comp, Module.End.mul_eq_comp]

def Representation.dual (ρ : Representation G V) : Representation G (Module.Dual k V) where
  app R := GrpCat.ofHom (ρ.dualApp R).toHomUnits
  naturality R S φ := by
    have hpair : ∀ (T : CommAlgCat.{u} k) (g : G.obj T) (x : T ⊗[k] Module.Dual k V),
        dualBaseChange T (ρ.dualApp T g x) = dualBaseChange T x ∘ₗ ((ρ.app T).hom g⁻¹).val := by
      intro T g x
      ext y
      simp only [Representation.dualApp, _root_.Representation.dual_apply,
        LinearEquiv.conj_apply, LinearEquiv.symm_symm, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Module.Dual.transpose_apply, LinearEquiv.apply_symm_apply, AlgebraTensorModule.curry_apply,
        LinearMap.restrictScalars_comp, curry_apply, LinearMap.coe_restrictScalars, map_inv]
      rw [← map_inv]
      rfl
    have hρ : ∀ h : G.obj R,
        Units.val (α := Module.End S (S ⊗[k] V)) ((ρ.app S).hom (G.map φ h)) =
          Module.End.baseChangeAlgHom φ.hom (Units.val (α := Module.End R (R ⊗[k] V))
            ((ρ.app R).hom h)) := fun h =>
      congrArg Units.val (congrArg (fun F => F.hom h) (ρ.naturality φ))
    have h1 : ∀ (W : Type u) [AddCommGroup W] [Module k W] (w : W),
        (1 : S) ⊗ₜ[k] w = φ.hom.toLinearMap.rTensor W (1 ⊗ₜ w) := fun W _ _ w => by
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
    have hnat : ∀ g : G.obj R,
        Module.End.baseChangeAlgHom φ.hom (ρ.dualApp R g) = ρ.dualApp S (G.map φ g) := by
      intro g
      ext f : 3
      apply (dualBaseChange (V := V) S).injective
      ext y : 3
      simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars]
      rw [hpair, LinearMap.comp_apply, ← map_inv, hρ]
      simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.liftBaseChange_tmul, one_smul, LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.mk_apply, LinearMap.coe_restrictScalars]
      rw [h1 V y, dualBaseChange_rTensor, h1 (Module.Dual k V) f, dualBaseChange_rTensor,
        hpair, LinearMap.comp_apply]
    exact GrpCat.hom_ext (MonoidHom.ext fun g => Units.ext (hnat g).symm)

def Representation.IsSelfDual (ρ : Representation G V) : Prop :=
  ∃ e : V ≃ₗ[k] Module.Dual k V, ∀ (R : CommAlgCat.{u} k) (g : G.obj R),
    (e.baseChange k R V (Module.Dual k V)).toLinearMap ∘ₗ ((ρ.app R).hom g).val =
      ((ρ.dual.app R).hom g).val ∘ₗ (e.baseChange k R V (Module.Dual k V)).toLinearMap

end Dual

end AlgebraicGeometry.AffineGroupScheme

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra in
def projectiveSpace (k V : Type u) [Field k] [AddCommGroup V] [Module k V] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Module.Free.ChooseBasisIndex k V) k)

attribute [local instance] MvPolynomial.gradedAlgebra in
def projectiveSpace.toSpec (k V : Type u) [Field k] [AddCommGroup V] [Module k V] :
    projectiveSpace k V ⟶ Spec (.of k) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k
    (MvPolynomial.homogeneousSubmodule (Module.Free.ChooseBasisIndex k V) k 0)))

attribute [local instance] MvPolynomial.gradedAlgebra in
def projectiveSpace.pointOfLine {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (L : Projectivization k V) : Spec (.of k) ⟶ projectiveSpace k V :=
  Proj.fromOfGlobalSections _ ((Scheme.ΓSpecIso (.of k)).inv.hom.comp
    (MvPolynomial.eval fun i => (Module.Free.chooseBasis k V).repr L.rep i)) <| by
    obtain ⟨i, hi⟩ : ∃ i, (Module.Free.chooseBasis k V).repr L.rep i ≠ 0 := by
      by_contra! h
      exact L.rep_nonzero ((Module.Free.chooseBasis k V).repr.map_eq_zero_iff.1
        (Finsupp.ext h))
    have hX : (MvPolynomial.X i : MvPolynomial (Module.Free.ChooseBasisIndex k V) k) ∈
        HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Module.Free.ChooseBasisIndex k V) k) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
      refine DirectSum.decompose_of_mem_ne _ ?_ one_ne_zero
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_X k i
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hX) ?_
    simpa only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval_X, isUnit_map_iff,
      isUnit_iff_ne_zero, ne_eq] using (IsUnit.mk0 _ hi).map (Scheme.ΓSpecIso (.of k)).inv.hom

end AlgebraicGeometry

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

def IsSelfDual (ρ : Representation k G V) : Prop :=
  Nonempty (Representation.Equiv ρ ρ.dual)

end Representation
