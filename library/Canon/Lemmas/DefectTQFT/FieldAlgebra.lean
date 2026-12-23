/-
Fields that are finite over a commutative ring are semisimple algebras.
-/
import Canon.Lemmas.FieldTheory.RatFuncImperfect
import Canon.Lemmas.Monoidal.ModuleMonObj
import Canon.TensorCat.Basic
import Canon.TensorCat.RightModule
import Canon.TensorCat.SeparableAlgebra
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Unramified.Field

/-!
# Fields over a commutative ring

A field `K` that is a finitely generated module over a commutative ring `R` is an algebra of the
monoidal category of finitely generated `R`-modules. Its right modules are the finite-dimensional
vector spaces over `K`, so they form a semisimple category, whether or not the `R`-modules do, and
whether or not the algebra is separable.

* `DefectTQFT.FieldAlgebra.isSemisimple_rightMod`: the right modules are semisimple.
* `DefectTQFT.FieldAlgebra.isSeparable_of_isSeparableAlgebra`: a field extension that is a separable
  algebra is a separable extension.
* `DefectTQFT.FieldAlgebra.exists_finite_not_isSeparable`: some finite extension is inseparable.
-/

namespace DefectTQFT.FieldAlgebra

open CategoryTheory Limits MonoidalCategory TensorCat TensorProduct

universe u

variable (R : Type u) [CommRing R]

/-- An algebra that is a finitely generated module, as an algebra of the finitely generated
modules. -/
@[instance_reducible]
noncomputable def monObj (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    MonObj (FGModuleCat.of R A) where
  one := ObjectProperty.homMk (moduleMonObj R A).one
  mul := ObjectProperty.homMk (moduleMonObj R A).mul
  one_mul := ObjectProperty.hom_ext _ (moduleMonObj R A).one_mul
  mul_one := ObjectProperty.hom_ext _ (moduleMonObj R A).mul_one
  mul_assoc := ObjectProperty.hom_ext _ (moduleMonObj R A).mul_assoc

attribute [local instance] monObj

variable (K : Type u) [Field K] [Algebra R K] [Module.Finite R K]

variable {R K}

/-- The action of an element of the field on a right module. -/
noncomputable def actBy (M : RightMod (FGModuleCat.of R K)) : M.X →ₗ[R] K →ₗ[R] M.X :=
  TensorProduct.curry M.act.hom.hom

/-- The scalars of the ring act through the field. -/
theorem actBy_algebraMap (M : RightMod (FGModuleCat.of R K)) (m : M.X) (r : R) :
    actBy M m (algebraMap R K r) = r • m :=
  congrArg (fun f => f.hom.hom (m ⊗ₜ[R] r)) M.act_one

/-- One acts as the identity. -/
theorem actBy_one (M : RightMod (FGModuleCat.of R K)) (m : M.X) : actBy M m 1 = m := by
  simpa using actBy_algebraMap M m 1

/-- A product acts by acting twice. -/
theorem actBy_mul (M : RightMod (FGModuleCat.of R K)) (m : M.X) (x y : K) :
    actBy M m (x * y) = actBy M (actBy M m x) y :=
  congrArg (fun f => f.hom.hom (m ⊗ₜ[R] (x ⊗ₜ[R] y))) M.act_mul

/-- A morphism commutes with the actions. -/
theorem hom_actBy {M N : RightMod (FGModuleCat.of R K)} (f : M ⟶ N) (m : M.X) (x : K) :
    f.1.hom.hom (actBy M m x) = actBy N (f.1.hom.hom m) x :=
  congrArg (fun f => f.hom.hom (m ⊗ₜ[R] x)) f.2

/-- A linear map that commutes with the actions, as a morphism. -/
noncomputable def homMk {M N : RightMod (FGModuleCat.of R K)} (f : M.X →ₗ[R] N.X)
    (hf : ∀ m x, f (actBy M m x) = actBy N (f m) x) : M ⟶ N :=
  ⟨FGModuleCat.ofHom f, ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (TensorProduct.ext' fun m x => hf m x))⟩

variable (R K) in
/-- The field as a right module over itself. -/
noncomputable abbrev regular : RightMod (FGModuleCat.of R K) where
  X := FGModuleCat.of R K
  act := MonObj.mul
  act_one := MonObj.mul_one _
  act_mul := (Iso.eq_inv_comp _).2 (MonObj.mul_assoc _).symm

/-- The morphism from the field to a module that takes one to a given element. -/
noncomputable def element {M : RightMod (FGModuleCat.of R K)} (m : M.X) : regular R K ⟶ M :=
  homMk (actBy M m) fun x y => actBy_mul M m x y

/-- The field is a simple module over itself. -/
theorem simple_regular : Simple (regular R K) where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨?_, fun hf => ?_⟩
    · rintro h rfl
      have h1 : 𝟙 (regular R K) = 0 := by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ regular R K), comp_zero]
      exact one_ne_zero (α := K) (congrArg (fun g => g.1.hom.hom (1 : K)) h1)
    · obtain ⟨y, hy⟩ : ∃ y, f.1.hom.hom y ≠ 0 := by
        by_contra! h
        exact hf (RightMod.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
          (LinearMap.ext h))))
      let c : K := f.1.hom.hom y
      have h1 : element (actBy Y y c⁻¹) ≫ f = 𝟙 (regular R K) :=
        RightMod.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
          (LinearMap.ext fun x => by
            change f.1.hom.hom (actBy Y (actBy Y y c⁻¹) x) = x
            rw [← actBy_mul, hom_actBy]
            change c * (c⁻¹ * x) = x
            rw [mul_inv_cancel_left₀ hy])))
      exact ⟨_, by rw [← cancel_mono f, Category.assoc, h1, Category.comp_id, Category.id_comp],
        h1⟩

/-- The right modules over the field form a semisimple category. -/
theorem isSemisimple_rightMod : IsSemisimple (RightMod (FGModuleCat.of R K)) where
  isSemisimpleObject M := by
    let _ : Module K M.X :=
      { smul := fun x m => actBy M m x
        one_smul := actBy_one M
        mul_smul := fun x y m => by
          change actBy M m (x * y) = actBy M (actBy M m y) x
          rw [mul_comm, actBy_mul]
        smul_zero := fun x => by
          change actBy M 0 x = 0
          simp
        smul_add := fun x m n => by
          change actBy M (m + n) x = actBy M m x + actBy M n x
          simp
        add_smul := fun x y m => map_add (actBy M m) x y
        zero_smul := fun m => map_zero (actBy M m) }
    have hsmul (x : K) (m : M.X) : x • m = actBy M m x := rfl
    have : IsScalarTower R K M.X := ⟨fun r x m => by
      rw [hsmul, hsmul, map_smul]⟩
    have : Module.Finite K M.X := Module.Finite.of_restrictScalars_finite R K M.X
    let b := Module.finBasis K M.X
    let π (i) : M ⟶ regular R K := homMk ((b.coord i).restrictScalars R) fun m x => by
      change b.coord i (x • m) = b.coord i m * x
      rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨_, fun _ => regular R K, { pt := M, π := π, ι := fun i => element (b i), ι_π := ?_ },
      fun _ => simple_regular, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl M⟩⟩
    · intro i j
      refine RightMod.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
        fun (x : K) => ?_)))
      rcases eq_or_ne i j with rfl | h
      · rw [dif_pos rfl]
        change b.coord i (x • b i) = x
        simp
      · rw [dif_neg h]
        change b.coord j (x • b i) = 0
        simp [h]
    · refine RightMod.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
        fun m => ?_)))
      let ev : (M ⟶ M) →+ M.X :=
        { toFun := fun f => f.1.hom.hom m, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact (map_sum ev _ _).trans (b.sum_repr m)

/-- Only a separable field extension is a separable algebra. -/
theorem isSeparable_of_isSeparableAlgebra {k L : Type u} [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] (h : IsSeparableAlgebra (FGModuleCat.of k L)) :
    Algebra.IsSeparable k L := by
  obtain ⟨s, h1, hl, hr⟩ := h
  let A : FGModuleCat k := FGModuleCat.of k L
  let e : L ⊗[k] L := s.hom.hom (1 : L)
  have hle (x : L) : (x ⊗ₜ[k] (1 : L)) * e = s.hom.hom x := by
    have key (t : L ⊗[k] L) : (x ⊗ₜ[k] (1 : L)) * t =
        ((α_ A A A).inv ≫ MonObj.mul ▷ A).hom.hom (x ⊗ₜ[k] t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        exact (Algebra.TensorProduct.tmul_mul_tmul x a 1 b).trans
          (congrArg ((x * a) ⊗ₜ[k] ·) (one_mul b))
      | add a b ha hb => rw [mul_add, TensorProduct.tmul_add, map_add, ha, hb]
    refine (key e).trans ((congrArg (fun f => f.hom.hom (x ⊗ₜ[k] (1 : L))) hl).trans ?_)
    change s.hom.hom (x * 1) = _
    rw [mul_one]
  have hre (x : L) : ((1 : L) ⊗ₜ[k] x) * e = s.hom.hom x := by
    have key (t : L ⊗[k] L) : ((1 : L) ⊗ₜ[k] x) * t =
        ((α_ A A A).hom ≫ A ◁ MonObj.mul).hom.hom (t ⊗ₜ[k] x) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        exact (Algebra.TensorProduct.tmul_mul_tmul 1 a x b).trans
          (congrArg₂ (· ⊗ₜ[k] ·) (one_mul a) (mul_comm x b))
      | add a b ha hb => rw [mul_add, TensorProduct.add_tmul, map_add, ha, hb]
    refine (key e).trans ((congrArg (fun f => f.hom.hom ((1 : L) ⊗ₜ[k] x)) hr).trans ?_)
    change s.hom.hom (1 * x) = _
    rw [one_mul]
  have : Algebra.FormallyUnramified k L :=
    Algebra.FormallyUnramified.iff_exists_tensorProduct.2 ⟨e, fun x => by
      rw [sub_mul, hle, hre, sub_self], congrArg (fun f => f.hom.hom (1 : L)) h1⟩
  exact Algebra.FormallyUnramified.isSeparable k L

/-- Some finite field extension is not separable. -/
theorem exists_finite_not_isSeparable :
    ∃ (k L : Type) (_ : Field k) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L),
      ¬ Algebra.IsSeparable k L := by
  have h := RatFunc.not_perfectField_zmod 2
  rw [perfectField_iff_isSeparable_algebraicClosure _ (AlgebraicClosure (RatFunc (ZMod 2))),
    Algebra.isSeparable_def] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  exact ⟨_, IntermediateField.adjoin (RatFunc (ZMod 2)) {x}, inferInstance, inferInstance,
    inferInstance, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
    fun h => hx ((IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).1 h)⟩

end DefectTQFT.FieldAlgebra
