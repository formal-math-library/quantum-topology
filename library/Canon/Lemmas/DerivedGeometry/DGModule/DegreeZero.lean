import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearMaps
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Complexes of modules as dg modules over an algebra in degree zero

A cochain complex of modules over a commutative algebra `A` is a dg module over `A` placed in
degree zero, its cochain degree `-n` being the degree `n`; semilinear maps of complexes give maps
of dg modules over the map of algebras.

## Main definitions

* `DerivedGeometry.DGModule.ofComplex k L`: the dg module of a complex;
* `DerivedGeometry.DGModule.ofComplexHom`: the map given by a semilinear map of complexes.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.DGModule

variable (k : Type u) [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- The differential on the direct sum of the terms. -/
noncomputable def sumDifferential (L : CochainComplex (ModuleCat.{u} A) ℤ) :
    (⨁ n : ℤ, L.X (-n)) →ₗ[A] ⨁ n : ℤ, L.X (-n) :=
  DirectSum.toModule A ℤ (⨁ n : ℤ, L.X (-n)) fun n =>
    (DirectSum.lof A ℤ (fun n => L.X (-n)) (n - 1)).comp (L.d (-n) (-(n - 1))).hom

theorem sumDifferential_of (L : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) (y : L.X (-n)) :
    sumDifferential L (DirectSum.of (fun n => L.X (-n)) n y) =
      DirectSum.of (fun n => L.X (-n)) (n - 1) ((L.d (-n) (-(n - 1))).hom y) := by
  rw [sumDifferential, ← DirectSum.lof_eq_of A, DirectSum.toModule_lof]
  rfl

/-- The dg module of a complex. -/
noncomputable def ofComplex (L : CochainComplex (ModuleCat.{u} A) ℤ) :
    DGModule (CommDGAlgCat.ofAlgebra k A).obj where
  carrier := ⨁ n : ℤ, L.X (-n)
  addCommGroup := inferInstance
  module := (inferInstance : Module A (⨁ n : ℤ, L.X (-n)))
  deg n := (DirectSum.of (fun n : ℤ => L.X (-n)) n).range
  isInternal := by
    classical
    let r : (⨁ n : ℤ, L.X (-n)) →+ ⨁ n, (DirectSum.of (fun n : ℤ => L.X (-n)) n).range :=
      DirectSum.map fun n => (DirectSum.of (fun n : ℤ => L.X (-n)) n).rangeRestrict
    have hr : Function.Surjective r :=
      (DirectSum.map_surjective _).2 fun n =>
        (DirectSum.of (fun n : ℤ => L.X (-n)) n).rangeRestrict_surjective
    have hid : ∀ x, DirectSum.coeAddMonoidHom
        (fun n => (DirectSum.of (fun n : ℤ => L.X (-n)) n).range) (r x) = x :=
      fun x => DFunLike.congr_fun (show (DirectSum.coeAddMonoidHom _).comp r = AddMonoidHom.id _
        from DirectSum.addHom_ext fun n y => by simp [r]) x
    refine ⟨fun x y hxy => ?_, fun x => ⟨r x, hid x⟩⟩
    obtain ⟨a, rfl⟩ := hr x
    obtain ⟨b, rfl⟩ := hr y
    exact congrArg r ((hid a).symm.trans (hxy.trans (hid b)))
  smul_mem {m n a x} ha hx := by
    by_cases hm : m = 0
    · subst hm
      obtain ⟨y, rfl⟩ := hx
      rw [zero_add]
      exact ⟨(show A from a) • y, by
        rw [← DirectSum.lof_eq_of A, map_smul]
        rfl⟩
    · obtain rfl : a = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm ha
      exact (zero_smul A x).symm ▸ zero_mem _
  d := (sumDifferential L).toAddMonoidHom
  d_mem {n x} hx := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨(L.d (-n) (-(n - 1))).hom y, (sumDifferential_of L n y).symm⟩
  d_d x := by
    show sumDifferential L (sumDifferential L x) = 0
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | of n y =>
      rw [sumDifferential_of, sumDifferential_of,
        show (L.d (-(n - 1)) (-(n - 1 - 1))).hom ((L.d (-n) (-(n - 1))).hom y) = 0 from
        congrArg (fun f => f.hom y) (L.d_comp_d (-n) (-(n - 1)) (-(n - 1 - 1))), map_zero]
  d_smul {m a} x ha := by
    by_cases hm : m = 0
    · subst hm
      simp
    · obtain rfl : a = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm ha
      simp

variable {k} {B : Type u} [CommRing B] [Algebra k B]

/-- A map of algebras as a map of dg algebras in degree zero. -/
def degreeZeroHom (φ : A →ₐ[k] B) :
    (CommDGAlgCat.ofAlgebra k A).obj ⟶ (CommDGAlgCat.ofAlgebra k B).obj :=
  { toAlgHom := φ
    map_mem := fun {n a} ha => by
      by_cases hn : n = 0
      · subst hn
        exact CommDGAlgCat.mem_degreeZeroDeg_zero _
      · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn ha, map_zero]
        exact zero_mem _
    map_d := fun _ => map_zero φ }

theorem degreeZeroHom_id :
    degreeZeroHom (AlgHom.id k A) = 𝟙 (CommDGAlgCat.ofAlgebra k A).obj := rfl

theorem degreeZeroHom_comp {C : Type u} [CommRing C] [Algebra k C] (φ : A →ₐ[k] B)
    (ψ : B →ₐ[k] C) : degreeZeroHom (ψ.comp φ) = degreeZeroHom φ ≫ degreeZeroHom ψ := rfl

variable {L : CochainComplex (ModuleCat.{u} A) ℤ} {L' : CochainComplex (ModuleCat.{u} B) ℤ}
  (φ : A →ₐ[k] B) (f : ∀ n, L.X n →ₛₗ[φ.toRingHom] L'.X n)
  (hf : ∀ n n' (x : L.X n), f n' ((L.d n n').hom x) = (L'.d n n').hom (f n x))

/-- A semilinear map of complexes on the direct sums. -/
noncomputable def sumMap : (⨁ n : ℤ, L.X (-n)) →ₛₗ[φ.toRingHom] ⨁ n : ℤ, L'.X (-n) where
  toFun := DirectSum.map fun n => (f (-n)).toAddMonoidHom
  map_add' := map_add _
  map_smul' a x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | of n y =>
      rw [← DirectSum.lof_eq_of A, ← map_smul, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        DirectSum.map_of, DirectSum.map_of, LinearMap.toAddMonoidHom_coe, LinearMap.map_smulₛₗ,
        ← DirectSum.lof_eq_of B, map_smul, DirectSum.lof_eq_of]

theorem sumMap_of (n : ℤ) (y : L.X (-n)) :
    sumMap φ f (DirectSum.of (fun n : ℤ => L.X (-n)) n y) =
      DirectSum.of (fun n : ℤ => L'.X (-n)) n (f (-n) y) :=
  DirectSum.map_of _ _ _

/-- Maps that are the identity in each degree give the identity. -/
theorem sumMap_eq_self (χ : A →ₐ[k] A) (e : ∀ n, L.X n →ₛₗ[χ.toRingHom] L.X n)
    (h : ∀ n x, e n x = x) (x : ⨁ n : ℤ, L.X (-n)) : sumMap χ e x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | of n y => rw [sumMap_of, h]

/-- Maps that compose in each degree compose on the sums. -/
theorem sumMap_sumMap {C : Type u} [CommRing C] [Algebra k C]
    {L'' : CochainComplex (ModuleCat.{u} C) ℤ} (ψ : B →ₐ[k] C)
    (g : ∀ n, L'.X n →ₛₗ[ψ.toRingHom] L''.X n) (χ : A →ₐ[k] C)
    (e : ∀ n, L.X n →ₛₗ[χ.toRingHom] L''.X n) (h : ∀ n x, e n x = g n (f n x))
    (x : ⨁ n : ℤ, L.X (-n)) : sumMap χ e x = sumMap ψ g (sumMap φ f x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n y => rw [sumMap_of, sumMap_of, sumMap_of, h]

include hf in
theorem sumMap_sumDifferential (x : ⨁ n : ℤ, L.X (-n)) :
    sumMap φ f (sumDifferential L x) = sumDifferential L' (sumMap φ f x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n y => rw [sumDifferential_of, sumMap_of, sumMap_of, sumDifferential_of, hf]

/-- The map of dg modules of a semilinear map of complexes. -/
noncomputable def ofComplexHom :
    (⟨_, ofComplex k L⟩ : DGModuleOver.{u} k) ⟶ ⟨_, ofComplex k L'⟩ :=
  DGModuleOver.homMk (X := ⟨_, ofComplex k L⟩) (Y := ⟨_, ofComplex k L'⟩) (degreeZeroHom φ)
    (sumMap φ f).toAddMonoidHom
    (fun a x => (sumMap φ f).map_smulₛₗ a x)
    (fun {n x} hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨f (-n) y, (sumMap_of φ f n y).symm⟩)
    (sumMap_sumDifferential φ f hf)

theorem ofComplexHom_apply (x : ⨁ n : ℤ, L.X (-n)) :
    (ofComplexHom φ f hf).apply x = sumMap φ f x := rfl

end DerivedGeometry.DGModule
