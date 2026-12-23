import Canon.Lemmas.DerivedGeometry.DGModule.GroundDual
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.GroundModules

/-!
# Maps into shifts of the field in the homotopy category

In the homotopy category of modules over the ground algebra of a field, maps from a module `M`
into the field shifted by `n` are the functionals on `Hₙ(M)`, multiplication by a scalar on the
target being multiplication of the functional.

## Main results

* `DerivedGeometry.GroundDual.homFunctional_smul`: the functional is linear.
* `DerivedGeometry.GroundDual.exists_hom_bijective_dual`: maps as functionals.
-/

universe u

open CategoryTheory Limits InfinityCat

noncomputable section

namespace DerivedGeometry

/-- The class of a multiple is the class composed with the multiplication. -/
theorem hoClass_smul {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreeModule R.1.obj}
    (r : CommDGAlgCat.zeroHomology R.1)
    (y : DGModule.homHomology P.toDGModule Q.toDGModule 0) :
    hoClass (r • y) = hoClass y ≫ scalarEnd r (SSet.hoObj (moduleObject R Q)) := by
  rw [smul_eq_homComp, hoClass_homComp, scalarEnd_moduleObject]

namespace GroundDual

open DGModule (homClass homHomology)

variable {k : Type u} [Field k]

/-- The functional of a class is linear in the class. -/
theorem homFunctional_smul (M : DGModule (groundAlgebra k).obj) (n : ℤ)
    [Module k (M.homology n)]
    (hsmul : ∀ (c : k) (z : M.homology n),
      c • z = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • z)
    (c : k) (y : homHomology M (shiftedField n) 0) :
    homFunctional M n hsmul (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • y) =
      c • homFunctional M n hsmul y := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact coef_smul n c _

variable [Algebra ℚ k]
  [Preadditive (SSet.hoFunctor.obj (moduleCategory (GroundModules.ground k)))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory (GroundModules.ground k)))]

/-- **Maps into a shift of the field are the functionals on homology**, linearly. -/
theorem exists_hom_bijective_dual (M : SemifreeModule (groundAlgebra k).obj) (n : ℤ)
    {Q : SSet.hoFunctor.obj (moduleCategory (GroundModules.ground k))}
    (e : Q ≅ SSet.hoObj (moduleObject (GroundModules.ground k)
      ((SemifreeModule.unit (groundAlgebra k).obj).shift n)))
    [Module k (M.toDGModule.homology n)]
    (hsmul : ∀ (c : k) (z : M.toDGModule.homology n),
      c • z = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • z) :
    ∃ φ : ((SSet.hoObj (moduleObject (GroundModules.ground k) M) :
        SSet.hoFunctor.obj (moduleCategory (GroundModules.ground k))) ⟶ Q) →+
          Module.Dual k (M.toDGModule.homology n),
      Function.Bijective φ ∧ ∀ (c : k) f,
        φ (f ≫ scalarEnd (R := GroundModules.ground k) (algebraMap k _ c) Q) = c • φ f := by
  let η := hoHomEquiv (R := GroundModules.ground k) (P := M)
    (Q := (SemifreeModule.unit (groundAlgebra k).obj).shift n)
  refine ⟨(homFunctional M.toDGModule n hsmul).comp
    (η.symm.toAddMonoidHom.comp (Preadditive.rightComp _ e.hom)),
    (homFunctional_bijective M.toDGModule n hsmul).comp (η.symm.bijective.comp
      (Iso.homToEquiv e (Z := _)).bijective), fun c f => ?_⟩
  obtain ⟨y, hy⟩ := η.surjective (f ≫ e.hom)
  have key : (f ≫ scalarEnd (R := GroundModules.ground k) (algebraMap k _ c) Q) ≫ e.hom =
      η (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • y) := by
    rw [Category.assoc, ← scalarEnd_naturality, ← Category.assoc, ← hy]
    exact (hoClass_smul (R := GroundModules.ground k) _ y).symm
  calc
    _ = homFunctional _ n hsmul (η.symm (η (algebraMap k
          (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • y))) :=
      congrArg (fun g => homFunctional M.toDGModule n hsmul (η.symm g)) key
    _ = c • homFunctional _ n hsmul (η.symm (η y)) := by
      rw [η.symm_apply_apply, η.symm_apply_apply]
      exact homFunctional_smul _ n hsmul c y
    _ = _ := congrArg (fun g => c • homFunctional M.toDGModule n hsmul (η.symm g)) hy

end GroundDual

end DerivedGeometry

end
