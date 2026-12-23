import Canon.Lemmas.Algebra.Homology.FreeChainClasses
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange

/-!
# The base change of the unit to homology in degree zero

Base changed to `H₀(R)` and read as a complex, the free module of rank one over `R` is `H₀(R)`
placed in degree zero: the generator corresponds to one.

## Main results

* `DerivedGeometry.nonempty_zeroBaseChange_unit_iso`: the isomorphism.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The base change of the unit has no elements outside degree zero. -/
theorem subsingleton_zeroBaseChange_unit_X (hA : ∀ m < 0, R.obj.deg m = ⊥) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (((zeroBaseChange hA).obj (SemifreeModule.unit R.obj)).X n) := by
  let U := ((SemifreeModule.unit R.obj).baseChange (toZeroHomologyHom hA)).toDGModule
  refine ⟨fun x y => degVal_injective (M := U) n ?_⟩
  have h : ∀ z : (degComplex U).X n, degVal n z = 0 := fun z => Finsupp.ext fun i =>
    eq_zero_of_mem_zeroHomologyDeg R (n := n - 0) (by rwa [sub_zero]) (degVal_mem n z i)
  exact (h x).trans (h y).symm

/-- **The base change of the unit is `H₀(R)` in degree zero.** -/
theorem nonempty_zeroBaseChange_unit_iso (hA : ∀ m < 0, R.obj.deg m = ⊥) :
    Nonempty ((zeroBaseChange hA).obj (SemifreeModule.unit R.obj) ≅
      ModuleCat.freeSingle (CommDGAlgCat.zeroHomology R) 0) := by
  let U := (SemifreeModule.unit R.obj).baseChange (toZeroHomologyHom hA)
  let C := (zeroBaseChange hA).obj (SemifreeModule.unit R.obj)
  let g : C.X 0 := degMk (M := U.toDGModule) 0 (U.gen PUnit.unit).val (U.gen_mem PUnit.unit)
  have hg : C.d 0 (0 - 1) g = 0 :=
    (subsingleton_zeroBaseChange_unit_X hA (by norm_num)).elim _ _
  obtain ⟨φ, hφ⟩ := ModuleCat.exists_freeSingle_hom g hg
  have : ∀ n, IsIso (φ.f n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (0 : ℤ)
        (ModuleCat.of (CommDGAlgCat.zeroHomology R) (CommDGAlgCat.zeroHomology R))
      suffices h : IsIso (e.inv ≫ φ.f 0) from
        IsIso.of_isIso_comp_left e.inv (φ.f 0)
      refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
      have hval : ∀ b : CommDGAlgCat.zeroHomology R,
          degVal (M := U.toDGModule) 0 ((e.inv ≫ φ.f 0) b) =
            Finsupp.single PUnit.unit b := by
        intro b
        let b' : ModuleCat.of (CommDGAlgCat.zeroHomology R) (CommDGAlgCat.zeroHomology R) := b
        have h1 : (e.inv ≫ φ.f 0) b' = b • g := by
          refine (congrArg (e.inv ≫ φ.f 0) (mul_one b').symm).trans ?_
          exact ((e.inv ≫ φ.f 0).hom.map_smul b 1).trans (congrArg (b • ·) hφ)
        refine (congrArg (degVal (M := U.toDGModule) 0) h1).trans ?_
        exact (Finsupp.smul_single b PUnit.unit 1).trans (congrArg (Finsupp.single _) (mul_one b))
      refine ⟨fun b b' h => Finsupp.single_injective PUnit.unit
        ((hval b).symm.trans ((congrArg _ h).trans (hval b'))), fun x => ?_⟩
      let c : PUnit →₀ CommDGAlgCat.zeroHomology R := degVal (M := U.toDGModule) 0 x
      exact ⟨c PUnit.unit, degVal_injective (M := U.toDGModule) 0
        ((hval _).trans (Finsupp.unique_single c).symm)⟩
    · have h₁ := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) (0 : ℤ)
        (ModuleCat.of (CommDGAlgCat.zeroHomology R) (CommDGAlgCat.zeroHomology R)) n hn
      have h₂ : IsZero (C.X n) :=
        have := subsingleton_zeroBaseChange_unit_X hA hn
        ModuleCat.isZero_of_subsingleton _
      exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  have := HomologicalComplex.Hom.isIso_of_components φ
  exact ⟨(asIso φ).symm⟩

end DerivedGeometry

end
