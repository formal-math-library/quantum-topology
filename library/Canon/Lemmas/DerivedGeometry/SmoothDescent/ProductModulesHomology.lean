import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesBaseChange

/-!
# Finite products of algebras up to quasi-isomorphism

Finitely many maps of commutative dg algebras out of `R` that identify the homology of `R` with
the product of the homologies of the targets are flat.  Semilinear maps out of one dg module over
them induce base changes on homology exactly when they identify its homology with the product.

## Main results

* `CommDGAlgCat.isFlatMap_of_bijective_pi`;
* `DerivedGeometry.DGModule.forall_isSemilinearBaseChange_iff_bijective_pi`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {ι : Type*} {R : CommDGAlgCat.{u} k}
  {T : ι → CommDGAlgCat.{u} k} {φ : ∀ i, R ⟶ T i}
  (hφ : ∀ n, Function.Bijective fun c i => homologyModuleMap (φ i) n c)

include hφ

/-- The maps on homology in degree zero identify the ring with the product. -/
theorem bijective_pi_homologyZeroMap :
    Function.Bijective fun r i => homologyZeroMap (φ i) r := by
  refine ⟨fun r s h => Subtype.ext (congrArg Subtype.val ((hφ 0).1
      (a₁ := (⟨r.1, r.2⟩ : R.homologyModule 0)) (a₂ := ⟨s.1, s.2⟩)
      (funext fun i => Subtype.ext ?_))), fun y => ?_⟩
  · exact congrArg Subtype.val (congrFun h i)
  · obtain ⟨c, hc⟩ := (hφ 0).2 fun i => (⟨(y i).1, (y i).2⟩ : (T i).homologyModule 0)
    exact ⟨⟨c.1, c.2⟩, funext fun i =>
      Subtype.ext (congrArg Subtype.val (congrFun hc i) : (homologyModuleMap (φ i) 0 c).1 = (y i).1)⟩

/-- The maps on the homology rings identify the ring with the product. -/
theorem bijective_pi_zeroHomologyMap :
    Function.Bijective fun r i => (zeroHomologyMap (φ i)).toRingHom r := by
  have h : (fun r i => (zeroHomologyMap (φ i)).toRingHom r) =
      (fun y i => (zeroClassEquiv (T i)).symm (y i)) ∘
        (fun r i => homologyZeroMap (φ i) r) ∘ zeroClassEquiv R :=
    funext fun r => funext fun i => ((zeroClassEquiv (T i)).symm_apply_apply _).symm.trans
      (congrArg (zeroClassEquiv (T i)).symm (zeroClassEquiv_zeroHomologyMap (φ i) r))
  rw [h]
  exact (Equiv.piCongrRight fun i => (zeroClassEquiv (T i)).toEquiv.symm).bijective.comp
    ((bijective_pi_homologyZeroMap hφ).comp (zeroClassEquiv R).bijective)

/-- Each of the maps induces base changes on homology. -/
theorem isHomologyBaseChange_of_bijective_pi (i : ι) : IsHomologyBaseChange (φ i) := fun n => by
  have h₀ := bijective_pi_homologyZeroMap hφ
  have h := hφ n
  exact @LinearMap.isSemilinearBaseChange_of_bijective_pi ι R.homologyZero _
    (fun i => (T i).homologyZero) _ (fun i => homologyZeroMap (φ i)) (R.homologyModule n) _ _
    (fun i => (T i).homologyModule n) _ _ h₀ (fun i => homologyModuleMap (φ i) n) h i

/-- Each of the maps is flat. -/
theorem isFlatMap_of_bijective_pi (i : ι) : IsFlatMap (φ i) :=
  ⟨@RingHom.flat_of_bijective_pi ι R.homologyZero _ (fun i => (T i).homologyZero) _
      (fun i => homologyZeroMap (φ i)) (bijective_pi_homologyZeroMap hφ) i,
    isHomologyBaseChange_of_bijective_pi hφ i⟩

end CommDGAlgCat

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {ι : Type*} [Fintype ι] {R : CommDGAlgCat.{u} k}
  {T : ι → CommDGAlgCat.{u} k} {φ : ∀ i, R ⟶ T i}
  (hφ : ∀ n, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (φ i) n c)
  {M : DGModule R.obj} {N : ∀ i, DGModule (T i).obj}
  (g : ∀ i, M ⟶ (N i).restrictScalars (φ i).hom)

include hφ

/-- Semilinear maps over the maps of algebras are base changes on homology exactly when they
identify the homology with the product. -/
theorem forall_isSemilinearBaseChange_iff_bijective_pi (n : ℤ) :
    (∀ i, (homologyMapAlong (φ i) (g i) n).IsSemilinearBaseChange) ↔
      Function.Bijective fun c i => homologyMapAlong (φ i) (g i) n c := by
  have h := CommDGAlgCat.bijective_pi_zeroHomologyMap hφ
  exact ⟨LinearMap.bijective_pi_of_isSemilinearBaseChange h,
    fun hg i => LinearMap.isSemilinearBaseChange_of_bijective_pi h _ hg i⟩

end DerivedGeometry.DGModule
