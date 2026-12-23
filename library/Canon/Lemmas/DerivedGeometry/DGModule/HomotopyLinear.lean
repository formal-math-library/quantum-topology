import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.SingularSupport
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The homotopy category of modules is linear over homology in degree zero

In any preadditive structure with biproducts on the homotopy category of modules over `R`, the
class of a sum of chain maps is the sum of the classes.  So maps there are the homology in degree
zero of the complexes of maps, and the category is linear over `H₀(R)`, a class acting by
multiplication.

## Main definitions and results

* `DerivedGeometry.hoHomEquiv`: maps of the homotopy category as homology of complexes of maps;
* `DerivedGeometry.scalarCenter`, `DerivedGeometry.moduleCategoryLinear`: the linear structure;
* `DerivedGeometry.smul_hoHomEquiv`: the identification is linear;
* `DerivedGeometry.hoUnitHomologyEquiv`: maps out of shifts of the algebra are homology.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P Q S : SemifreeModule R.1.obj}

/-- The map of the homotopy category of a class of maps of degree zero. -/
def hoClass (y : homHomology P.toDGModule Q.toDGModule 0) :
    (SSet.hoObj (moduleObject R P) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
      SSet.hoObj (moduleObject R Q) :=
  Quotient.liftOn' y
    (fun c => SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated)
    fun _ _ h => homMk_chainMapEdge_eq_iff.2 (Quotient.sound' h)

/-- The map of a class is that of the edge of any of its cycles. -/
theorem hoClass_homClass (c : homCycles P.toDGModule Q.toDGModule 0) :
    hoClass (homClass c) =
      SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated :=
  rfl

theorem hoClass_bijective : Function.Bijective (hoClass (R := R) (P := P) (Q := Q)) := by
  refine ⟨fun x y h => ?_, fun f => ?_⟩
  · induction x using QuotientAddGroup.induction_on with
    | H c => induction y using QuotientAddGroup.induction_on with
      | H c' => exact homMk_chainMapEdge_eq_iff.1 h
  · obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge f
    exact ⟨homClass c, rfl⟩

/-- Composites of classes give composites. -/
theorem hoClass_homComp (y : homHomology Q.toDGModule S.toDGModule 0)
    (x : homHomology P.toDGModule Q.toDGModule 0) :
    hoClass (homComp (add_zero 0) y x) = hoClass x ≫ hoClass y := by
  induction x using QuotientAddGroup.induction_on with
  | H c => induction y using QuotientAddGroup.induction_on with
    | H d => exact (homMk_chainMapEdge_comp c d).symm

omit [Algebra ℚ k] in
/-- Every object of the homotopy category is a semifree module. -/
theorem exists_hoObj_eq (X : SSet.hoFunctor.obj (moduleCategory R)) :
    ∃ M : SemifreeModule R.1.obj,
      (SSet.hoObj (moduleObject R M) : SSet.hoFunctor.obj (moduleCategory R)) = X :=
  exists_hoObj_moduleObject_eq X

theorem hoClass_homId :
    hoClass (R := R) (homId P.toDGModule) = 𝟙 _ :=
  (congrArg hoClass (congrArg homClass (Subtype.ext rfl) : homId P.toDGModule =
    homClass (homCycleOfHom (𝟙 P.toDGModule)))).trans homMk_chainMapEdge_id

omit [Algebra ℚ k] in
/-- A scalar acts on classes as composition with its class. -/
theorem smul_eq_homComp (r : CommDGAlgCat.zeroHomology R.1)
    (y : homHomology P.toDGModule Q.toDGModule 0) :
    r • y = homComp (add_zero 0) (r • homId Q.toDGModule) y := by
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
  induction y using QuotientAddGroup.induction_on with
  | H c => exact congrArg homClass (Subtype.ext rfl)

omit [Algebra ℚ k] in
/-- A class of degree zero commutes with scalars. -/
theorem homComp_smul_homId (r : CommDGAlgCat.zeroHomology R.1)
    (y : homHomology P.toDGModule Q.toDGModule 0) :
    homComp (add_zero 0) y (r • homId P.toDGModule) = r • y := by
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
  refine Eq.trans ?_ (DG.smul_homHomology 0 a y).symm
  refine Eq.trans ?_ (DG.scalarCycle_comm a y)
  exact congrArg (homComp (add_zero 0) y) (congrArg homClass (Subtype.ext rfl))

variable [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]

theorem hoClass_zero : hoClass (R := R) (P := P) (Q := Q) 0 = 0 := by
  exact (congrArg hoClass (congrArg homClass (Subtype.ext rfl) : (0 : homHomology _ _ 0) =
    homClass (homCycleOfHom (0 : P.toDGModule ⟶ Q.toDGModule)))).trans
      (@moduleClass_zero k _ R P Q
        (inferInstanceAs (HasZeroMorphisms (SSet.hoFunctor.obj (moduleCategory R)))))

variable [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))]

/-- The class of a sum is the sum of the classes. -/
theorem hoClass_add (a b : homHomology P.toDGModule Q.toDGModule 0) :
    hoClass (R := R) (a + b) = hoClass a + hoClass b := by
  let X : SSet.hoFunctor.obj (moduleCategory R) := SSet.hoObj (moduleObject R Q)
  obtain ⟨T, hT⟩ := exists_hoObj_eq (X ⊞ X)
  let e : (SSet.hoObj (moduleObject R T) : SSet.hoFunctor.obj (moduleCategory R)) ≅ X ⊞ X :=
    eqToIso hT
  obtain ⟨p₁, hp₁⟩ := hoClass_bijective.2 (e.hom ≫ biprod.fst)
  obtain ⟨p₂, hp₂⟩ := hoClass_bijective.2 (e.hom ≫ biprod.snd)
  obtain ⟨i₁, hi₁⟩ := hoClass_bijective.2 (biprod.inl ≫ e.inv)
  obtain ⟨i₂, hi₂⟩ := hoClass_bijective.2 (biprod.inr ≫ e.inv)
  have h₁₁ : homComp (add_zero 0) p₁ i₁ = homId Q.toDGModule := hoClass_bijective.1 (by
    rw [hoClass_homComp, hp₁, hi₁, hoClass_homId]; simp [X])
  have h₂₂ : homComp (add_zero 0) p₂ i₂ = homId Q.toDGModule := hoClass_bijective.1 (by
    rw [hoClass_homComp, hp₂, hi₂, hoClass_homId]; simp [X])
  have h₁₂ : homComp (add_zero 0) p₂ i₁ = 0 := hoClass_bijective.1 (by
    rw [hoClass_homComp, hp₂, hi₁, hoClass_zero]; simp [X])
  have h₂₁ : homComp (add_zero 0) p₁ i₂ = 0 := hoClass_bijective.1 (by
    rw [hoClass_homComp, hp₁, hi₂, hoClass_zero]; simp [X])
  have hid : ∀ {M : SemifreeModule R.1.obj} (x : homHomology M.toDGModule Q.toDGModule 0),
      homComp (add_zero 0) (homId Q.toDGModule) x = x := fun x => hoClass_bijective.1 (by
    rw [hoClass_homComp, hoClass_homId, Category.comp_id])
  let w := homComp (add_zero 0) i₁ a + homComp (add_zero 0) i₂ b
  have hw₁ : homComp (add_zero 0) p₁ w = a := by
    have e₁ : homComp (add_zero 0) p₁ (homComp (add_zero 0) i₁ a) = a := hoClass_bijective.1 (by
      rw [hoClass_homComp, hoClass_homComp, Category.assoc, ← hoClass_homComp p₁ i₁, h₁₁,
        hoClass_homId, Category.comp_id])
    have e₂ : homComp (add_zero 0) p₁ (homComp (add_zero 0) i₂ b) = 0 := hoClass_bijective.1 (by
      rw [hoClass_homComp, hoClass_homComp, Category.assoc, ← hoClass_homComp p₁ i₂, h₂₁,
        hoClass_zero, hoClass_zero, comp_zero])
    rw [map_add, e₁, e₂, add_zero]
  have hw₂ : homComp (add_zero 0) p₂ w = b := by
    have e₁ : homComp (add_zero 0) p₂ (homComp (add_zero 0) i₂ b) = b := hoClass_bijective.1 (by
      rw [hoClass_homComp, hoClass_homComp, Category.assoc, ← hoClass_homComp p₂ i₂, h₂₂,
        hoClass_homId, Category.comp_id])
    have e₂ : homComp (add_zero 0) p₂ (homComp (add_zero 0) i₁ a) = 0 := hoClass_bijective.1 (by
      rw [hoClass_homComp, hoClass_homComp, Category.assoc, ← hoClass_homComp p₂ i₁, h₁₂,
        hoClass_zero, hoClass_zero, comp_zero])
    rw [map_add, e₂, e₁, zero_add]
  have hw : hoClass w = hoClass a ≫ hoClass i₁ + hoClass b ≫ hoClass i₂ := by
    have ha : hoClass a = hoClass w ≫ e.hom ≫ biprod.fst := by rw [← hp₁, ← hoClass_homComp, hw₁]
    have hb : hoClass b = hoClass w ≫ e.hom ≫ biprod.snd := by rw [← hp₂, ← hoClass_homComp, hw₂]
    rw [ha, hb, hi₁, hi₂]
    simp only [Category.assoc, ← Preadditive.comp_add]
    rw [← Category.assoc biprod.fst, ← Category.assoc biprod.snd, ← Preadditive.add_comp,
      biprod.total, Category.id_comp, e.hom_inv_id, Category.comp_id]
  have hv₁ : hoClass i₁ ≫ hoClass (p₁ + p₂) = 𝟙 _ := by
    rw [← hoClass_homComp, map_add, AddMonoidHom.add_apply, h₁₁, h₁₂, add_zero, hoClass_homId]
  have hv₂ : hoClass i₂ ≫ hoClass (p₁ + p₂) = 𝟙 _ := by
    rw [← hoClass_homComp, map_add, AddMonoidHom.add_apply, h₂₁, h₂₂, zero_add, hoClass_homId]
  calc hoClass (a + b) = hoClass (homComp (add_zero 0) (p₁ + p₂) w) := by
        rw [map_add (homComp (add_zero 0)), AddMonoidHom.add_apply, hw₁, hw₂]
    _ = hoClass a + hoClass b := by
        rw [hoClass_homComp, hw, Preadditive.add_comp, Category.assoc, Category.assoc, hv₁, hv₂,
          Category.comp_id, Category.comp_id]

/-- Maps of the homotopy category are the homology in degree zero of the complex of maps. -/
def hoHomEquiv : homHomology P.toDGModule Q.toDGModule 0 ≃+
    ((SSet.hoObj (moduleObject R P) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
      SSet.hoObj (moduleObject R Q)) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' hoClass hoClass_add) hoClass_bijective

/-- The multiplication by a class on an object of the homotopy category. -/
def scalarEnd (r : CommDGAlgCat.zeroHomology R.1)
    (X : SSet.hoFunctor.obj (moduleCategory R)) : X ⟶ X :=
  eqToHom (exists_hoObj_eq X).choose_spec.symm ≫
    hoClass (r • homId (exists_hoObj_eq X).choose.toDGModule) ≫
      eqToHom (exists_hoObj_eq X).choose_spec

omit [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))] in
/-- At a module, multiplication is the class of multiplication. -/
theorem scalarEnd_moduleObject (r : CommDGAlgCat.zeroHomology R.1) :
    scalarEnd r (SSet.hoObj (moduleObject R P)) = hoClass (r • homId P.toDGModule) := by
  obtain ⟨y, hy⟩ := hoClass_bijective.2
    (eqToHom (exists_hoObj_eq (SSet.hoObj (moduleObject R P))).choose_spec)
  unfold scalarEnd
  rw [← hy, ← hoClass_homComp, homComp_smul_homId, smul_eq_homComp, hoClass_homComp, hy,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))] in
/-- Multiplication is natural. -/
theorem scalarEnd_naturality (r : CommDGAlgCat.zeroHomology R.1)
    {X Y : SSet.hoFunctor.obj (moduleCategory R)} (f : X ⟶ Y) :
    f ≫ scalarEnd r Y = scalarEnd r X ≫ f := by
  obtain ⟨P, rfl⟩ := exists_hoObj_eq X
  obtain ⟨Q, rfl⟩ := exists_hoObj_eq Y
  obtain ⟨y, rfl⟩ := hoClass_bijective.2 f
  erw [scalarEnd_moduleObject, scalarEnd_moduleObject, ← hoClass_homComp, ← hoClass_homComp,
    ← smul_eq_homComp, homComp_smul_homId]

variable (R) in
/-- Homology in degree zero acts on the homotopy category of modules. -/
def scalarCenter :
    CommDGAlgCat.zeroHomology R.1 →+* CatCenter (SSet.hoFunctor.obj (moduleCategory R)) where
  toFun r := { app := scalarEnd r, naturality := fun _ _ f => scalarEnd_naturality r f }
  map_one' := NatTrans.ext (funext fun X => by
    obtain ⟨P, rfl⟩ := exists_hoObj_eq X
    exact (scalarEnd_moduleObject 1).trans
      ((congrArg hoClass (one_smul _ _)).trans hoClass_homId))
  map_zero' := NatTrans.ext (funext fun X => by
    obtain ⟨P, rfl⟩ := exists_hoObj_eq X
    refine (scalarEnd_moduleObject 0).trans (Eq.trans ?_ hoClass_zero)
    exact congrArg hoClass (zero_smul (CommDGAlgCat.zeroHomology R.1)
      (homId P.toDGModule : homHomology P.toDGModule P.toDGModule 0)))
  map_add' r r' := NatTrans.ext (funext fun X => by
    obtain ⟨P, rfl⟩ := exists_hoObj_eq X
    refine (scalarEnd_moduleObject (r + r')).trans ?_
    rw [add_smul, hoClass_add]
    exact (congrArg₂ (· + ·) (scalarEnd_moduleObject r) (scalarEnd_moduleObject r')).symm)
  map_mul' r r' := NatTrans.ext (funext fun X => by
    obtain ⟨P, rfl⟩ := exists_hoObj_eq X
    refine (scalarEnd_moduleObject (r * r')).trans ?_
    rw [mul_smul, smul_eq_homComp r, hoClass_homComp]
    exact (congrArg₂ (· ≫ ·) (scalarEnd_moduleObject r') (scalarEnd_moduleObject r)).symm)

variable (R) in
/-- The homotopy category of modules over `R` is linear over `H₀(R)`. -/
@[instance_reducible]
def moduleCategoryLinear :
    Linear (CommDGAlgCat.zeroHomology R.1) (SSet.hoFunctor.obj (moduleCategory R)) :=
  Linear.ofRingMorphism (scalarCenter R)

/-- The identification of maps with homology is linear. -/
theorem smul_hoHomEquiv (r : CommDGAlgCat.zeroHomology R.1)
    (y : homHomology P.toDGModule Q.toDGModule 0) :
    letI := moduleCategoryLinear R
    r • hoHomEquiv y = hoHomEquiv (R := R) (r • y) := by
  let := moduleCategoryLinear R
  show scalarEnd r _ ≫ hoClass y = hoClass (r • y)
  rw [scalarEnd_moduleObject, ← hoClass_homComp, homComp_smul_homId]

variable (R) in
/-- The value at the generator, on classes of maps out of the shift by `n` of the algebra. -/
def unitEvaluation (n : ℤ) (M : SemifreeModule R.1.obj) :
    homHomology ((SemifreeModule.unit R.1.obj).shift n).toDGModule M.toDGModule 0
      →ₗ[CommDGAlgCat.zeroHomology R.1] M.toDGModule.homology n where
  toFun := QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun c => (QuotientAddGroup.mk
        (⟨c.1 (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val,
          (by
            simpa using apply_mem_cycles c
              (SemifreeModule.gen_mem_cycles_unitShift (A := R.1.obj) (n := n) PUnit.unit))⟩ : M.toDGModule.cycles n) : M.toDGModule.homology n))
      fun c c' => rfl)
    fun c hc => by
      refine (DGModule.mk_eq_zero_iff _).2 (AddSubgroup.mem_map.1 ?_)
      obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
      obtain ⟨y, hy⟩ := (SemifreeModule.homClass_eq_iff_unitShift f 0 PUnit.unit).1
        (((QuotientAddGroup.eq_zero_iff _).2 hc).trans (congrArg homClass (Subtype.ext rfl)))
      exact ⟨y, hy.1, hy.2.trans (sub_zero _)⟩
  map_add' := map_add _
  map_smul' r y := by
    obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
    induction y using QuotientAddGroup.induction_on with
    | H c => rfl

omit [Algebra ℚ k] [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))] in
/-- The evaluation at the generator is bijective. -/
theorem unitEvaluation_bijective (n : ℤ) (M : SemifreeModule R.1.obj) :
    Function.Bijective (unitEvaluation R n M) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun x => ?_⟩
  · induction y using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
      refine ((SemifreeModule.homClass_eq_iff_unitShift f 0 PUnit.unit).2 ?_).trans
        (congrArg homClass (Subtype.ext rfl))
      rw [DGModule.zero_apply, sub_zero]
      exact AddSubgroup.mem_map.2 ((DGModule.mk_eq_zero_iff _).1 hy)
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨f, hf⟩ := SemifreeModule.exists_hom_unitShift (A := R.1.obj) z.2
    exact ⟨homClass (homCycleOfHom f), congrArg QuotientAddGroup.mk (Subtype.ext (hf PUnit.unit))⟩

/-- Maps out of the shift by `n` of the algebra are the homology in degree `n`. -/
def hoUnitHomologyEquiv (n : ℤ) (M : SemifreeModule R.1.obj) :
    letI := moduleCategoryLinear R
    ((SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
        SSet.hoFunctor.obj (moduleCategory R)) ⟶ SSet.hoObj (moduleObject R M))
      ≃ₗ[CommDGAlgCat.zeroHomology R.1] M.toDGModule.homology n :=
  letI := moduleCategoryLinear R
  ({ hoHomEquiv with map_smul' := fun r y => (smul_hoHomEquiv r y).symm } :
      homHomology ((SemifreeModule.unit R.1.obj).shift n).toDGModule M.toDGModule 0
        ≃ₗ[CommDGAlgCat.zeroHomology R.1]
        ((SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
          SSet.hoFunctor.obj (moduleCategory R)) ⟶ SSet.hoObj (moduleObject R M))).symm.trans
    (LinearEquiv.ofBijective _ (unitEvaluation_bijective n M))

end DerivedGeometry

end
