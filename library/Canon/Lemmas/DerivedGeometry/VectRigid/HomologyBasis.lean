import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.FreeModels
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.SmallRetract
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Semifree modules over a field

Over a field every semifree module is homotopy equivalent to a free module with zero differential,
on representatives of a basis of its homology.  If it is a retract up to homotopy of a finite
semifree module, that basis is finite, as homotopic maps between modules with zero differential
are equal.

## Main results

* `DerivedGeometry.exists_free_homotopyEquiv`: the homotopy equivalence.
* `DerivedGeometry.finite_of_isRetractOfFinite`: the basis is finite.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

open DGModule (IsHomotopicTo toHomCycle gradedHom homD quasiIsomorphisms)

namespace DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N P : DGModule A}

/-- Homotopies compose with maps on the left. -/
theorem IsHomotopicTo.comp_left {f g : N ⟶ P} (h : IsHomotopicTo f g) (p : M ⟶ N) :
    IsHomotopicTo (p ≫ f) (p ≫ g) := by
  have := comp_boundary_left (l := 0) (zero_add 0) h (toHomCycle p).2
  rwa [AddMonoidHom.sub_comp] at this

/-- A homotopy given on elements. -/
theorem isHomotopicTo_of_apply {f g : M ⟶ N} {h : M.carrier →+ N.carrier}
    (hh : h ∈ gradedHom M N 1)
    (e : ∀ x, f.toLinearMap x - g.toLinearMap x = N.d (h x) + h (M.d x)) : IsHomotopicTo f g := by
  refine ⟨h, by rwa [zero_add], AddMonoidHom.ext fun x => ?_⟩
  rw [zero_add, homD_apply, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
    sub_neg_eq_add, ← e]
  rfl

end DGModule

variable {k : Type u} [Field k]

/-- The differential of a free module over the ground ring vanishes. -/
theorem d_free_ground {ι : Type u} (d : ι → ℤ)
    (x : (SemifreeModule.free (groundAlgebra k).obj d).toDGModule.carrier) :
    (SemifreeModule.free (groundAlgebra k).obj d).toDGModule.d x = 0 := by
  have h : SemifreeModule.extendD (groundAlgebra k).obj
      (SemifreeModule.free (groundAlgebra k).obj d).differential = 0 :=
    Finsupp.addHom_ext fun i c => by
      rw [SemifreeModule.extendD_single]
      show Finsupp.single i (0 : (groundAlgebra k).obj.carrier) + _ • (0 : _ →₀ _) = 0
      rw [Finsupp.single_zero, smul_zero, add_zero]
  exact DFunLike.congr_fun h x

/-- A semifree module over a field is homotopy equivalent to a free module with zero
differential. -/
theorem exists_free_homotopyEquiv (Q : SemifreeModule (groundAlgebra k).obj) :
    ∃ (ι : Type u) (d : ι → ℤ)
      (f : (SemifreeModule.free (groundAlgebra k).obj d).toDGModule ⟶ Q.toDGModule)
      (g : Q.toDGModule ⟶ (SemifreeModule.free (groundAlgebra k).obj d).toDGModule),
      IsHomotopicTo (f ≫ g) (𝟙 _) ∧ IsHomotopicTo (g ≫ f) (𝟙 _) := by
  obtain ⟨ι, d, f, hf, -⟩ := exists_free_quasiIso Q.toDGModule
  obtain ⟨g, ⟨h₁, hh₁, e₁⟩, h₂, hh₂, e₂⟩ := DGModule.exists_homotopy_inverse hf
  exact ⟨ι, d, f, g, DGModule.isHomotopicTo_of_apply hh₁ e₁,
    DGModule.isHomotopicTo_of_apply hh₂ e₂⟩

/-- A free module with zero differential that is homotopy equivalent to a retract of a finite
module has finitely many generators. -/
theorem finite_of_isRetractOfFinite {Q : SemifreeModule (groundAlgebra k).obj}
    (hQ : Q.IsRetractOfFinite) {ι : Type u} (d : ι → ℤ)
    (f : (SemifreeModule.free (groundAlgebra k).obj d).toDGModule ⟶ Q.toDGModule)
    (g : Q.toDGModule ⟶ (SemifreeModule.free (groundAlgebra k).obj d).toDGModule)
    (hfg : IsHomotopicTo (f ≫ g) (𝟙 _)) : Finite ι := by
  let N := (SemifreeModule.free (groundAlgebra k).obj d).toDGModule
  obtain ⟨P, hP, i, hi, r, hr, hir⟩ := hQ
  obtain ⟨i', hi'⟩ := DGModule.exists_toHomCycle hi.1 hi.2
  obtain ⟨r', hr'⟩ := DGModule.exists_toHomCycle hr.1 hr.2
  have hir' : IsHomotopicTo (𝟙 Q.toDGModule) (i' ≫ r') := by
    refine Eq.mp (congrArg (· ∈ DGModule.homBoundaries _ _ _) ?_) hir
    refine AddMonoidHom.ext fun x => ?_
    show x - r (i x) = x - r'.toLinearMap (i'.toLinearMap x)
    rw [hi', hr']
  have hN : IsHomotopicTo (𝟙 N) ((f ≫ i') ≫ r' ≫ g) := by
    refine hfg.symm.trans ?_
    have := (hir'.comp g).comp_left f
    rwa [Category.id_comp, Category.assoc, ← Category.assoc f] at this
  have heq : (f ≫ i') ≫ r' ≫ g = 𝟙 N := by
    obtain ⟨h, -, hh⟩ := hN
    refine DGModule.hom_ext fun x => ?_
    have e := DFunLike.congr_fun hh x
    rw [DGModule.homD_apply, d_free_ground, d_free_ground, map_zero, smul_zero, sub_zero] at e
    exact (sub_eq_zero.1 e.symm).symm
  have hinj : Function.Injective (f ≫ i').toLinearMap := fun x y h => by
    have := congrArg (r' ≫ g).toLinearMap h
    rwa [← DGModule.comp_apply, ← DGModule.comp_apply, heq, DGModule.id_apply,
      DGModule.id_apply] at this
  have : Module.Finite k (P.basis →₀ k) := inferInstance
  have : Module.Finite k (ι →₀ k) :=
    Module.Finite.of_injective (show (ι →₀ k) →ₗ[k] (P.basis →₀ k) from (f ≫ i').toLinearMap) hinj
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ι))

end DerivedGeometry
