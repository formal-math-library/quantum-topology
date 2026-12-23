import Canon.Lemmas.DerivedGeometry.DGModule.DegreeBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes

/-!
# The fibres along a map of points

Along a map of points `z ⟶ w`, with algebras `A` and `B`, the fibre at `w` of a module over the
operators is the extension of scalars from `A` to `B` of the fibre at `z`: the map of points
factors as one that respects the points followed by an invertible one.

## Main results

* `DerivedGeometry.SmoothCrystals.transport_of_comp_eq`;
* `DerivedGeometry.SmoothCrystals.bijective_extendLift_fibreMap`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open scoped ChangeOfRings

namespace DerivedGeometry.SmoothCrystals

section Transport

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
variable {B : Type*} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module (differentialOperators k R) M]
  (hM : ∀ (r : R) (m : M), (mulOperator r : differentialOperators k R) • m = r • m)

/-- Transport along a map of algebras over `R` is the map on the first factor. -/
theorem transport_of_comp_eq (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A)
    (h : ∀ r, φ (algebraMap R B r) = algebraMap R A r) (b : B) (m : M) :
    transport M hM φ hφ (b ⊗ₜ[R] m) = φ b ⊗ₜ[R] m := by
  let one : operators k R R := ⟨1, (mem_operators k R R).2 ⟨0, fun _ _ => rfl⟩⟩
  have ht : (1 : A) ⊗ₜ[R] one = taylor (φ.comp (IsScalarTower.toAlgHom k R B)) hφ :=
    eq_taylor _ hφ fun r => (Algebra.algebraMap_eq_smul_one r).symm.trans (h r).symm
  have hone : toDifferentialOperator k R one = 1 := rfl
  rw [transport_tmul]
  change φ b • LinearMap.lTensor A (actionMap M hM m) (taylor _ hφ) = _
  rw [← ht, LinearMap.lTensor_tmul, actionMap_apply, hone, one_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Transport

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

attribute [local instance] functionsModule

variable {z w : ClassicalPoint k R} (g : z ⟶ w)

namespace ClassicalPoint.Hom

/-- The point of the target algebra given by a map of points. -/
abbrev imagePoint : ClassicalPoint k R :=
  ⟨w.alg, g.toAlgHom.comp z.pt⟩

/-- The map of points to the image point. -/
def toImage : z ⟶ imagePoint g :=
  ⟨g.toAlgHom, fun r => by simp⟩

/-- The map from the image point. -/
def ofImage : imagePoint g ⟶ w :=
  ⟨AlgHom.id k w.alg, fun r => g.isNilpotent r⟩

/-- The inverse of the map from the image point. -/
def ofImageInv : w ⟶ imagePoint g :=
  ⟨AlgHom.id k w.alg, fun r => by
    have h := (g.isNilpotent r).neg
    rwa [neg_sub] at h⟩

end ClassicalPoint.Hom

open ClassicalPoint.Hom

/-- The transport between a point and the image point is bijective. -/
theorem bijective_fibreHom_ofImage (M : ModuleCat.{u} (differentialOperators k R)) :
    Function.Bijective (fibreHom (ofImage g) (𝟙 M)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fibreHom (ofImageInv g) (𝟙 M), fun x => ?_,
    fun x => ?_⟩
  · refine (fibreHom_comp (ofImage g) (ofImageInv g) (𝟙 M) (𝟙 M) x).symm.trans ?_
    rw [Category.id_comp, show ofImage g ≫ ofImageInv g = 𝟙 (imagePoint g) from
      ClassicalPoint.hom_ext rfl]
    exact fibreHom_id M x
  · refine (fibreHom_comp (ofImageInv g) (ofImage g) (𝟙 M) (𝟙 M) x).symm.trans ?_
    rw [Category.id_comp, show ofImageInv g ≫ ofImage g = 𝟙 w from ClassicalPoint.hom_ext rfl]
    exact fibreHom_id M x

/-- The map to the image point acts on the first factor. -/
theorem fibreHom_toImage_tmul (M : ModuleCat.{u} (differentialOperators k R)) (a : z.alg) (m : M) :
    fibreHom (toImage g) (𝟙 M) (a ⊗ₜ[R] m) = (show (imagePoint g).alg from g.toAlgHom a) ⊗ₜ[R] m := by
  rw [fibreHom_apply, show functionsMap (𝟙 M) = LinearMap.id from rfl, LinearMap.lTensor_id_apply]
  exact transport_of_comp_eq M (mulOperator_smul M) (toImage g).toAlgHom (toImage g).finiteOrder
    (fun _ => rfl) a m

/-- Along a map of points the fibres are extensions of scalars. -/
theorem bijective_extendLift_fibreMap
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) (n : ℤ) :
    Function.Bijective (ModuleCat.extendLift (N := (fibreComplex w L).X n)
      (fibreMap g (𝟙 L) n)) := by
  let M := L.X n
  let σ : (fibreComplex z L).X n →ₛₗ[g.toAlgHom.toRingHom] (fibreComplex (imagePoint g) L).X n :=
    fibreHom (toImage g) (𝟙 M)
  let e := ModuleCat.extendLift (N := (fibreComplex (imagePoint g) L).X n) σ
  let E := (ModuleCat.extendScalars g.toAlgHom.toRingHom).obj ((fibreComplex z L).X n)
  have hfac : ∀ x : E, ModuleCat.extendLift (N := (fibreComplex w L).X n) (fibreMap g (𝟙 L) n) x =
      fibreHom (ofImage g) (𝟙 M) (e x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans ((congrArg _ (map_zero e.hom)).trans (map_zero _)).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
        ((congrArg _ (map_add e.hom x y)).trans (map_add _ _ _)).symm)
    | tmul b y =>
      refine (ModuleCat.extendLift_tmul _ (show w.alg from b) y).trans (Eq.trans ?_ ((congrArg _
        (ModuleCat.extendLift_tmul σ (show w.alg from b) y)).trans ((fibreHom (ofImage g) (𝟙 M)).map_smulₛₗ
          (show w.alg from b) (σ y))).symm)
      refine congrArg ((show w.alg from b) • ·) ?_
      refine Eq.trans ?_ (fibreHom_comp (toImage g) (ofImage g) (𝟙 M) (𝟙 M) y)
      rw [Category.id_comp, show toImage g ≫ ofImage g = g from ClassicalPoint.hom_ext rfl]
      exact fibreHom_apply g (𝟙 M) y
  have hinj : Function.Bijective e := by
    let tm : w.alg → z.alg ⊗[R] M →+ E := fun b =>
      AddMonoidHom.mk' (fun y => (b ⊗ₜ[z.alg,g.toAlgHom.toRingHom] y : E))
        fun c d => TensorProduct.tmul_add _ _ _
    let back : (imagePoint g).alg ⊗[R] M →+ E := TensorProduct.liftAddHom
      { toFun := fun b => (tm b).comp
          ((TensorProduct.mk R z.alg M (1 : z.alg)).toAddMonoidHom)
        map_zero' := AddMonoidHom.ext fun m => TensorProduct.zero_tmul _ _
        map_add' := fun b b' => AddMonoidHom.ext fun m => TensorProduct.add_tmul _ _ _ }
      fun r b m => by
        show (g.toAlgHom (z.pt r) * b) ⊗ₜ[z.alg,g.toAlgHom.toRingHom] ((1 : z.alg) ⊗ₜ[R] m) =
          b ⊗ₜ[z.alg,g.toAlgHom.toRingHom] ((1 : z.alg) ⊗ₜ[R] (r • m))
        rw [← TensorProduct.smul_tmul (R := R) r (1 : z.alg) m,
          Algebra.smul_def r (1 : z.alg)]
        exact (TensorProduct.smul_tmul (R := z.alg) (z.pt r)
          (show (ModuleCat.restrictScalars g.toAlgHom.toRingHom).obj (ModuleCat.of w.alg w.alg)
            from b) ((1 : z.alg) ⊗ₜ[R] m)).trans (congrArg _ rfl)
    refine Function.bijective_iff_has_inverse.2 ⟨back, fun x => ?_, fun x => ?_⟩
    · induction x using TensorProduct.induction_on with
      | zero => exact (congrArg back (map_zero e.hom)).trans (map_zero back)
      | add x y hx hy =>
        exact ((congrArg back (map_add e.hom x y)).trans (map_add back _ _)).trans
          (congrArg₂ (· + ·) hx hy)
      | tmul b y =>
        induction y using TensorProduct.induction_on with
        | zero => exact ((congrArg back ((congrArg e (TensorProduct.tmul_zero _ b)).trans
            (map_zero e.hom))).trans (map_zero back)).trans (TensorProduct.tmul_zero _ b).symm
        | add y y' hy hy' =>
          exact ((congrArg back ((congrArg e (TensorProduct.tmul_add b y y')).trans
            (map_add e.hom _ _))).trans (map_add back _ _)).trans
              ((congrArg₂ (· + ·) hy hy').trans (TensorProduct.tmul_add b y y').symm)
        | tmul a m =>
          refine (congrArg back ((ModuleCat.extendLift_tmul σ (show w.alg from b)
            (a ⊗ₜ[R] m)).trans
            (congrArg _ (fibreHom_toImage_tmul g M a m)))).trans ?_
          show ((show w.alg from b) * g.toAlgHom a) ⊗ₜ[z.alg,g.toAlgHom.toRingHom]
            ((1 : z.alg) ⊗ₜ[R] m) = _
          rw [mul_comm]
          refine Eq.trans ?_ ((TensorProduct.smul_tmul (R := z.alg) a
            (show (ModuleCat.restrictScalars g.toAlgHom.toRingHom).obj (ModuleCat.of w.alg w.alg)
              from b) ((1 : z.alg) ⊗ₜ[R] m)).trans (congrArg _ ?_))
          · rfl
          exact (TensorProduct.smul_tmul' a (1 : z.alg) m).trans
            (congrArg (· ⊗ₜ[R] m) ((smul_eq_mul a (1 : z.alg)).trans (mul_one a)))
    · induction x using TensorProduct.induction_on with
      | zero => exact (congrArg e (map_zero back)).trans (map_zero e.hom)
      | add x y hx hy =>
        exact ((congrArg e (map_add back x y)).trans (map_add e.hom _ _)).trans
          (congrArg₂ (· + ·) hx hy)
      | tmul b m =>
        refine (ModuleCat.extendLift_tmul σ (show w.alg from b) _).trans ?_
        refine (congrArg _ (fibreHom_toImage_tmul g M 1 m)).trans ?_
        show ((show (imagePoint g).alg from b) * (show (imagePoint g).alg from g.toAlgHom 1))
          ⊗ₜ[R] m = (show (imagePoint g).alg from b) ⊗ₜ[R] m
        exact congrArg (· ⊗ₜ[R] m) ((congrArg (fun t => (show w.alg from b) * t)
          (map_one g.toAlgHom)).trans (mul_one (show w.alg from b)))
  have h := (bijective_fibreHom_ofImage g M).comp hinj
  exact (funext hfac : _ = _) ▸ h

end DerivedGeometry.SmoothCrystals
