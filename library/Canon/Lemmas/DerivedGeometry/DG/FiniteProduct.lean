import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Finite products of commutative dg algebras

The product of the underlying algebras of a finite family, graded degree by degree and with the
differential of each factor, is a commutative dg algebra, whose homology is the product of the
homologies.

* `CommDGAlgCat.finiteProduct S`: the product, with `finiteProj` and `finiteLift`.
* `CommDGAlgCat.bijective_homologyModuleMap_finiteProj`: its homology.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type v} [CommRing k] {n : ℕ} (S : Fin n → CommDGAlgCat.{u} k)

/-- The degree `m` of the product. -/
def finiteDeg (m : ℤ) : Submodule k (∀ i, (S i).obj.carrier) :=
  Submodule.pi Set.univ fun i => (S i).obj.deg m

/-- An element lies in a degree when its components do. -/
theorem mem_finiteDeg {m : ℤ} {x : ∀ i, (S i).obj.carrier} :
    x ∈ finiteDeg S m ↔ ∀ i, x i ∈ (S i).obj.deg m :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

/-- The degrees of the product decompose it. -/
theorem isInternal_finiteDeg : DirectSum.IsInternal (finiteDeg S) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun m => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => funext fun i => ?_
    have hle : (⨆ (j) (_ : j ≠ m), finiteDeg S j) ≤
        (⨆ (j) (_ : j ≠ m), (S i).obj.deg j).comap (LinearMap.proj i) :=
      iSup₂_le fun j hj y hy =>
        le_iSup₂ (f := fun j (_ : j ≠ m) => (S i).obj.deg j) j hj ((mem_finiteDeg S).1 hy i)
    exact Submodule.disjoint_def.1
      ((DirectSum.Decomposition.isInternal (S i).obj.deg).submodule_iSupIndep m) (x i)
      ((mem_finiteDeg S).1 hx i) (hle hx')
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun i _ => ?_
    rw [← sum_support_decompose (S i).obj.deg (x i),
      ← LinearMap.single_apply (R := k) (φ := fun i => (S i).obj.carrier), map_sum]
    refine sum_mem fun m _ => Submodule.mem_iSup_of_mem m ((mem_finiteDeg S).2 fun j => ?_)
    obtain rfl | hj := eq_or_ne j i
    · rw [LinearMap.single_apply, Pi.single_eq_same]
      exact (decompose (S j).obj.deg (x j) m).2
    · rw [LinearMap.single_apply, Pi.single_eq_of_ne hj]
      exact zero_mem _

/-- The grading of the product. -/
@[reducible] noncomputable def finiteGradedAlgebra : GradedAlgebra (finiteDeg S) :=
  { toGradedMonoid :=
      { one_mem := (mem_finiteDeg S).2 fun i => SetLike.one_mem_graded (S i).obj.deg
        mul_mem := fun _ _ _ _ hx hy => (mem_finiteDeg S).2 fun i =>
          SetLike.mul_mem_graded ((mem_finiteDeg S).1 hx i) ((mem_finiteDeg S).1 hy i) }
    __ := (isInternal_finiteDeg S).chooseDecomposition }

/-- The product of a finite family of commutative dg algebras. -/
noncomputable def finiteProduct : CommDGAlgCat.{u} k where
  obj :=
    { carrier := ∀ i, (S i).obj.carrier
      deg := finiteDeg S
      gradedAlgebra := finiteGradedAlgebra S
      d := LinearMap.pi fun i => (S i).obj.d.comp (LinearMap.proj i)
      d_mem := fun hx => (mem_finiteDeg S).2 fun i => (S i).obj.d_mem ((mem_finiteDeg S).1 hx i)
      d_d := fun x => funext fun i => (S i).obj.d_d (x i)
      d_mul := fun y hx => funext fun i =>
        ((S i).obj.d_mul (y i) ((mem_finiteDeg S).1 hx i)).trans (by simp) }
  property := fun hx hy => funext fun i =>
    ((S i).property ((mem_finiteDeg S).1 hx i) ((mem_finiteDeg S).1 hy i)).trans (by simp)

/-- The projection to a factor. -/
noncomputable def finiteProj (i : Fin n) : finiteProduct S ⟶ S i :=
  ObjectProperty.homMk
    { toAlgHom := Pi.evalAlgHom k (fun i => (S i).obj.carrier) i
      map_mem := fun hx => (mem_finiteDeg S).1 hx i
      map_d := fun _ => rfl }

variable {S} {R : CommDGAlgCat.{u} k}

/-- The map to the product given by maps to the factors. -/
noncomputable def finiteLift (φ : ∀ i, R ⟶ S i) : R ⟶ finiteProduct S :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.pi fun i => (φ i).hom.toAlgHom
      map_mem := fun hx => (mem_finiteDeg S).2 fun i => (φ i).hom.map_mem hx
      map_d := fun x => funext fun i => (φ i).hom.map_d x }

/-- The map to the product followed by a projection. -/
@[reassoc]
theorem finiteLift_finiteProj (φ : ∀ i, R ⟶ S i) (i : Fin n) :
    finiteLift φ ≫ finiteProj S i = φ i :=
  rfl

/-- The homology of a finite product is the product of the homologies. -/
theorem bijective_homologyModuleMap_finiteProj (m : ℤ) :
    Function.Bijective fun (c : (finiteProduct S).homologyModule m) i =>
      homologyModuleMap (finiteProj S i) m c := by
  refine ⟨fun c c' h => sub_eq_zero.1 ?_, fun d => ?_⟩
  · have h' : ∀ i, homologyModuleMap (finiteProj S i) m (c - c') = 0 := fun i =>
      (map_sub _ c c').trans (sub_eq_zero.2 (congrFun h i))
    obtain ⟨z, hz⟩ := toHomologyModule_surjective (A := finiteProduct S) m (c - c')
    rw [← hz] at h' ⊢
    choose b hb e using fun i => (toHomologyModule_eq_zero_iff _).1
      ((homologyModuleMap_toHomologyModule (finiteProj S i) m z).symm.trans (h' i))
    exact (toHomologyModule_eq_zero_iff z).2 ⟨b, (mem_finiteDeg S).2 hb, funext e⟩
  · choose z hz using fun i => toHomologyModule_surjective (A := S i) m (d i)
    refine ⟨toHomologyModule (finiteProduct S) m
      ⟨fun i => (z i).1, (mem_finiteDeg S).2 fun i => (z i).2.1, funext fun i => (z i).2.2⟩,
      funext fun i => ?_⟩
    exact (homologyModuleMap_toHomologyModule (finiteProj S i) m _).trans (hz i)

end CommDGAlgCat
