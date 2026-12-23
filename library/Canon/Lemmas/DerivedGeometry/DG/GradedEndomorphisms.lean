import Canon.Lemmas.DerivedGeometry.SingularSupport.CentralAction

/-!
# The ring of graded endomorphisms of a semifree dg module

The homotopy classes of maps of all degrees from a semifree module to itself form a ring under
composition, an algebra over the homology of the base in degree zero.

## Main definitions

* `DerivedGeometry.DG.GradedEnd F`: the algebra of graded endomorphisms of `F`.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

namespace TotalHom

variable {E F G H : SemifreeModule R.obj}

theorem comp_assoc (x : TotalHom G H) (y : TotalHom F G) (z : TotalHom E F) :
    comp (comp x y) z = comp x (comp y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
  | of l x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']
    | of m y =>
      induction z using DirectSum.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | of n z =>
        rw [comp_of rfl, comp_of rfl, comp_of rfl, comp_of (add_assoc n m l)]
        exact congrArg _ (homComp_assoc _ _ _ _ x y z).symm

theorem homology_smul_comp (a : R.zeroHomology) (x : TotalHom G H) (y : TotalHom F G) :
    comp (a • x) y = a • comp x y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [smul_add, map_add, AddMonoidHom.add_apply, hx, hx']
  | of m x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
    | of n y =>
      obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
      rw [← DirectSum.of_smul, comp_of rfl, comp_of rfl, ← DirectSum.of_smul, smul_homHomology,
        smul_homHomology]
      exact congrArg _ (homComp_assoc _ _ _ _ _ x y).symm

theorem comp_homology_smul (a : R.zeroHomology) (x : TotalHom G H) (y : TotalHom F G) :
    comp x (a • y) = a • comp x y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [smul_add, map_add, AddMonoidHom.add_apply, hx, hx']
  | of m x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
    | of n y =>
      obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
      rw [← DirectSum.of_smul, comp_of rfl, comp_of rfl, ← DirectSum.of_smul, smul_homHomology,
        smul_homHomology]
      exact congrArg _ ((homComp_assoc (add_zero n) (zero_add m) rfl rfl x _ y).trans
        ((congrArg (fun t => homComp rfl t y) (scalarCycle_comm a x)).trans
          (homComp_assoc rfl (add_zero m) (add_zero (n + m)) rfl _ x y).symm))

theorem comp_homId (x : TotalHom F G) :
    comp x (DirectSum.of (fun n => homHomology F.toDGModule F.toDGModule n) 0
      (homId F.toDGModule)) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, AddMonoidHom.add_apply, hx, hy]
  | of n x =>
    rw [comp_of (zero_add n)]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rfl

theorem homId_comp (x : TotalHom F G) :
    comp (DirectSum.of (fun n => homHomology G.toDGModule G.toDGModule n) 0
      (homId G.toDGModule)) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | of n x =>
    rw [comp_of (add_zero n)]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rfl

end TotalHom

/-- The *graded endomorphisms* of a semifree module: the homotopy classes of maps of all degrees
from the module to itself.  The product is the composition. -/
def GradedEnd (F : SemifreeModule R.obj) : Type u := TotalHom F F

namespace GradedEnd

variable {F : SemifreeModule R.obj}

noncomputable instance : AddCommGroup (GradedEnd F) :=
  inferInstanceAs (AddCommGroup (TotalHom F F))

noncomputable instance : Ring (GradedEnd F) :=
  { (inferInstance : AddCommGroup (GradedEnd F)) with
    mul x y := TotalHom.comp x y
    one := DirectSum.of (fun n => homHomology F.toDGModule F.toDGModule n) 0 (homId F.toDGModule)
    left_distrib x y z := map_add (TotalHom.comp x) y z
    right_distrib x y z := DFunLike.congr_fun (map_add TotalHom.comp x y) z
    zero_mul x := DFunLike.congr_fun (map_zero TotalHom.comp) x
    mul_zero x := map_zero (TotalHom.comp x)
    mul_assoc x y z := TotalHom.comp_assoc x y z
    one_mul x := TotalHom.homId_comp x
    mul_one x := TotalHom.comp_homId x }

noncomputable instance : Module R.zeroHomology (GradedEnd F) :=
  inferInstanceAs (Module R.zeroHomology (TotalHom F F))

noncomputable instance : Algebra R.zeroHomology (GradedEnd F) :=
  Algebra.ofModule TotalHom.homology_smul_comp TotalHom.comp_homology_smul

theorem algebraMap_toZeroHomology (a : CommDGAlgCat.zeroCycles R) :
    algebraMap R.zeroHomology (GradedEnd F) (CommDGAlgCat.toZeroHomology R a) =
      DirectSum.of (fun n => homHomology F.toDGModule F.toDGModule n) 0
        (homClass (scalarCycle F.toDGModule a)) :=
  (DirectSum.of_smul (M := fun n => homHomology F.toDGModule F.toDGModule n) _ _ _ _).symm

end GradedEnd

end DerivedGeometry.DG
