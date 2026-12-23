import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses

/-!
# Scalars on the shifts of the algebra

A cycle of degree zero of a semifree algebra acts on each shift of the algebra by multiplication.
In the homotopy category of modules the action depends on the class of the cycle alone and is
invertible when the class is a unit.  Along a map of algebras the shift goes to the shift, so maps
out of its base change are told apart by their values at the generator.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.unitShiftScalar a n`: multiplication on a shift.
* `DerivedGeometry.isIso_moduleClass_unitShiftScalar`: units act invertibly.
* `DerivedGeometry.moduleClass_eq_iff_unitShiftBaseChange`: maps out of a base changed shift.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeModule

variable {A : CommDGAlgCat.{u} k} (n : ℤ)

/-- Multiplication by a cycle of degree zero on a shift of the algebra. -/
def unitShiftScalar (a : CommDGAlgCat.zeroCycles A) :
    ((unit A.obj).shift n).toDGModule ⟶ ((unit A.obj).shift n).toDGModule :=
  ((unit A.obj).shift n).lift (fun i => a.1 • (((unit A.obj).shift n).gen i).val)
    (fun i => by
      have h := ((unit A.obj).shift n).toDGModule.smul_mem a.2.1
        (((unit A.obj).shift n).gen_mem i)
      rwa [zero_add] at h)
    fun i => by
      rw [d_gen_unitShift, map_zero, DGModule.d_smul _ _ a.2.1,
        (gen_mem_cycles_unitShift (A := A.obj) (n := n) i).2, show A.obj.d a.1 = 0 from a.2.2,
        zero_smul, smul_zero, smul_zero, add_zero]

theorem unitShiftScalar_gen (a : CommDGAlgCat.zeroCycles A) (i : ((unit A.obj).shift n).basis) :
    (unitShiftScalar n a).toLinearMap (((unit A.obj).shift n).gen i).val =
      a.1 • (((unit A.obj).shift n).gen i).val :=
  lift_gen _ _ _ _ i

theorem unitShiftScalar_comp_apply (a : CommDGAlgCat.zeroCycles A)
    {N : DGModule A.obj} (f : ((unit A.obj).shift n).toDGModule ⟶ N)
    (i : ((unit A.obj).shift n).basis) :
    (unitShiftScalar n a ≫ f).toLinearMap (((unit A.obj).shift n).gen i).val =
      a.1 • f.toLinearMap (((unit A.obj).shift n).gen i).val := by
  rw [DGModule.comp_apply, unitShiftScalar_gen, map_smul]

theorem unitShiftScalar_comp (a b : CommDGAlgCat.zeroCycles A) :
    unitShiftScalar n a ≫ unitShiftScalar n b = unitShiftScalar n (a * b) :=
  hom_ext _ fun i => by
    rw [unitShiftScalar_comp_apply, unitShiftScalar_gen, unitShiftScalar_gen, ← mul_smul]
    rfl

theorem unitShiftScalar_one :
    unitShiftScalar n (1 : CommDGAlgCat.zeroCycles A) = 𝟙 _ :=
  hom_ext _ fun i => (unitShiftScalar_gen n 1 i).trans (one_smul _ _)

variable {A' : CommDGAlgCat.{u} k} (φ : A ⟶ A')

theorem differential_unitShiftBaseChange (i : PUnit.{u + 1}) :
    (((unit A.obj).shift n).baseChange φ.hom).differential i = 0 :=
  (congrArg (Finsupp.mapRange φ.hom.toAlgHom (map_zero _)) (d_gen_unitShift i)).trans
    Finsupp.mapRange_zero

theorem d_gen_unitShiftBaseChange (i : (((unit A.obj).shift n).baseChange φ.hom).basis) :
    (((unit A.obj).shift n).baseChange φ.hom).toDGModule.d
      ((((unit A.obj).shift n).baseChange φ.hom).gen i).val = 0 :=
  ((((unit A.obj).shift n).baseChange φ.hom).d_gen i).trans
    (differential_unitShiftBaseChange n φ i)

/-- The shift over the target goes to the base change of the shift. -/
def toUnitShiftBaseChange :
    ((unit A'.obj).shift n).toDGModule ⟶ (((unit A.obj).shift n).baseChange φ.hom).toDGModule :=
  ((unit A'.obj).shift n).lift (fun i => ((((unit A.obj).shift n).baseChange φ.hom).gen i).val)
    (fun i => (((unit A.obj).shift n).baseChange φ.hom).gen_mem i)
    fun i => (d_gen_unitShiftBaseChange n φ i).trans
      (by rw [d_gen_unitShift (A := A'.obj) (n := n) i, map_zero])

theorem toUnitShiftBaseChange_gen (i : ((unit A'.obj).shift n).basis) :
    (toUnitShiftBaseChange n φ).toLinearMap (((unit A'.obj).shift n).gen i).val =
      ((((unit A.obj).shift n).baseChange φ.hom).gen i).val :=
  lift_gen _ _ _ _ i

/-- The base change of the shift goes to the shift over the target. -/
def ofUnitShiftBaseChange :
    (((unit A.obj).shift n).baseChange φ.hom).toDGModule ⟶ ((unit A'.obj).shift n).toDGModule :=
  (((unit A.obj).shift n).baseChange φ.hom).lift
    (fun i => (((unit A'.obj).shift n).gen i).val)
    (fun i => ((unit A'.obj).shift n).gen_mem i)
    fun i => (gen_mem_cycles_unitShift (A := A'.obj) (n := n) i).2.trans
      (by rw [differential_unitShiftBaseChange n φ i, map_zero])

theorem ofUnitShiftBaseChange_gen (i : (((unit A.obj).shift n).baseChange φ.hom).basis) :
    (ofUnitShiftBaseChange n φ).toLinearMap
        ((((unit A.obj).shift n).baseChange φ.hom).gen i).val =
      (((unit A'.obj).shift n).gen i).val :=
  lift_gen _ _ _ _ i

theorem ofUnitShiftBaseChange_comp_to :
    ofUnitShiftBaseChange n φ ≫ toUnitShiftBaseChange n φ = 𝟙 _ :=
  hom_ext _ fun i => (DGModule.comp_apply _ _ _).trans
    ((congrArg (toUnitShiftBaseChange n φ).toLinearMap (ofUnitShiftBaseChange_gen n φ i)).trans
      (toUnitShiftBaseChange_gen n φ i))

theorem toUnitShiftBaseChange_comp_of :
    toUnitShiftBaseChange n φ ≫ ofUnitShiftBaseChange n φ = 𝟙 _ :=
  hom_ext _ fun i => (DGModule.comp_apply _ _ _).trans
    ((congrArg (ofUnitShiftBaseChange n φ).toLinearMap (toUnitShiftBaseChange_gen n φ i)).trans
      (ofUnitShiftBaseChange_gen n φ i))

end SemifreeModule

variable [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {n : ℤ}

open SemifreeModule

/-- Cycles with one class act alike on the shifts. -/
theorem moduleClass_unitShiftScalar_congr {a b : CommDGAlgCat.zeroCycles R.1}
    (h : CommDGAlgCat.toZeroHomology R.1 a = CommDGAlgCat.toZeroHomology R.1 b) :
    moduleClass (R := R) (unitShiftScalar n a) = moduleClass (unitShiftScalar n b) := by
  obtain ⟨y, hy, hyd⟩ := Ideal.Quotient.eq.1 h
  let i : ((SemifreeModule.unit R.1.obj).shift n).basis := PUnit.unit
  refine homMk_chainMapEdge_eq_iff.2 ((homClass_eq_iff_unitShift _ _ i).2 ?_)
  rw [unitShiftScalar_gen, unitShiftScalar_gen, ← sub_smul]
  have hg := gen_mem_cycles_unitShift (A := R.1.obj) (n := n) i
  refine ⟨y • (((SemifreeModule.unit R.1.obj).shift n).gen i).val, ?_, ?_⟩
  · have h := ((SemifreeModule.unit R.1.obj).shift n).toDGModule.smul_mem hy hg.1
    rwa [add_comm] at h
  · rw [DGModule.d_smul _ _ hy, hg.2, smul_zero, smul_zero, add_zero, hyd]
    rfl

/-- A cycle with invertible class acts invertibly on the shifts. -/
theorem isIso_moduleClass_unitShiftScalar {a : CommDGAlgCat.zeroCycles R.1}
    (ha : IsUnit (CommDGAlgCat.toZeroHomology R.1 a)) :
    IsIso (moduleClass (R := R) (unitShiftScalar n a)) := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ha.unit⁻¹ : (R.1.zeroHomology)ˣ).1
  have key : ∀ x y : CommDGAlgCat.zeroCycles R.1,
      CommDGAlgCat.toZeroHomology R.1 (x * y) = 1 →
        moduleClass (R := R) (unitShiftScalar n x) ≫ moduleClass (unitShiftScalar n y) = 𝟙 _ := by
    intro x y hxy
    rw [moduleClass_comp, unitShiftScalar_comp,
      moduleClass_unitShiftScalar_congr (b := 1) (hxy.trans (map_one _).symm),
      unitShiftScalar_one]
    exact homMk_chainMapEdge_id
  have hb' : CommDGAlgCat.toZeroHomology R.1 b = (ha.unit⁻¹ : (R.1.zeroHomology)ˣ).1 := hb
  exact ⟨moduleClass (unitShiftScalar n b),
    key a b (by rw [map_mul, hb']; exact ha.mul_val_inv),
    key b a (by rw [map_mul, hb']; exact ha.val_inv_mul)⟩

/-- Maps out of the base change of a shift have one class exactly when their values at the
generator are homologous. -/
theorem moduleClass_eq_iff_unitShiftBaseChange (φ : R.1 ⟶ S.1) {Q : SemifreeModule S.1.obj}
    (f g : (((SemifreeModule.unit R.1.obj).shift n).baseChange φ.hom).toDGModule ⟶ Q.toDGModule)
    (i : (((SemifreeModule.unit R.1.obj).shift n).baseChange φ.hom).basis) :
    moduleClass (R := S) f = moduleClass g ↔
      f.toLinearMap ((((SemifreeModule.unit R.1.obj).shift n).baseChange φ.hom).gen i).val -
        g.toLinearMap ((((SemifreeModule.unit R.1.obj).shift n).baseChange φ.hom).gen i).val ∈
          Q.toDGModule.boundaries n := by
  let j : ((SemifreeModule.unit S.1.obj).shift n).basis := i
  have hj := toUnitShiftBaseChange_gen n φ j
  refine Iff.trans ?_ (Iff.of_eq (congrArg₂ (fun x y => f.toLinearMap x - g.toLinearMap y ∈
    Q.toDGModule.boundaries n) hj hj))
  refine Iff.trans ?_ (homMk_chainMapEdge_eq_iff.trans (homClass_eq_iff_unitShift
    (toUnitShiftBaseChange n φ ≫ f) (toUnitShiftBaseChange n φ ≫ g) j))
  change _ ↔ moduleClass _ = moduleClass _
  rw [← moduleClass_comp, ← moduleClass_comp]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have : Epi (moduleClass (R := S) (toUnitShiftBaseChange n φ)) := by
    refine @IsIso.epi_of_iso _ _ _ _ _ ⟨moduleClass (ofUnitShiftBaseChange n φ), ?_, ?_⟩
    · rw [moduleClass_comp, toUnitShiftBaseChange_comp_of]
      exact homMk_chainMapEdge_id
    · rw [moduleClass_comp, ofUnitShiftBaseChange_comp_to]
      exact homMk_chainMapEdge_id
  exact (cancel_epi _).1 h

end DerivedGeometry
