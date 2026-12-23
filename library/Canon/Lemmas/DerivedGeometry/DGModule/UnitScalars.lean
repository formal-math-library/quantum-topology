import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleCategoryBaseChange
import Canon.Lemmas.DerivedGeometry.DG.UnitObject

/-!
# Scalars on the algebra and under base change

The endomorphisms of the algebra in the homotopy category of its modules are the multiplications
by the classes of degree zero, each by one class, and base change carries multiplication by a class
to multiplication by its image.

## Main results

* `DerivedGeometry.bijective_scalarEnd_unitObject`: the endomorphisms of the algebra.
* `DerivedGeometry.map_baseChange_scalarEnd`: base change of scalars.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.DGModule CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The shift by zero of the algebra is the algebra. -/
theorem SemifreeModule.unit_shift_zero (A : DGAlgCat.{u} k) :
    (SemifreeModule.unit A).shift 0 = SemifreeModule.unit A := by
  suffices key : ∀ M : SemifreeModule A, M.shiftDifferential 0 = M.differential → M.shift 0 = M from
    key _ (funext fun i => (SemifreeModule.d_gen_unitShift (A := A) (n := 0) i).trans rfl)
  intro M h
  cases M
  simp only [SemifreeModule.shift] at h ⊢
  congr
  funext i
  exact add_zero _

variable [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **The endomorphisms of the algebra are the scalars**, each one scalar. -/
theorem bijective_scalarEnd_unitObject :
    Function.Bijective fun t : zeroHomology R.1 =>
      scalarEnd t (SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R)) := by
  suffices h : Function.Bijective fun t : zeroHomology R.1 =>
      scalarEnd t (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :
        SSet.hoFunctor.obj (moduleCategory R)) by
    rwa [SemifreeModule.unit_shift_zero] at h
  let U := (SemifreeModule.unit R.1.obj).shift 0
  let i : U.basis := PUnit.unit
  refine (show (fun t : zeroHomology R.1 => scalarEnd t (SSet.hoObj (moduleObject R U))) =
    hoClass ∘ fun t => t • homId U.toDGModule from funext fun t => scalarEnd_moduleObject t) ▸
      hoClass_bijective.comp ?_
  refine (Function.Bijective.of_comp_iff' (unitEvaluation_bijective 0 U) _).1 ?_
  let g : U.toDGModule.homology 0 := unitEvaluation R 0 U (homId U.toDGModule)
  rw [show unitEvaluation R 0 U ∘ (fun t => t • homId U.toDGModule) = fun t => t • g from
    funext fun t => map_smul (unitEvaluation R 0 U) t _]
  have hgen : ∀ z : U.basis →₀ R.1.obj.carrier, z = z i • (U.gen i).val := fun z => by
    refine Finsupp.ext fun (j : PUnit.{u + 1}) => ?_
    obtain rfl : j = i := Subsingleton.elim j PUnit.unit
    show z i = z i * Finsupp.single i (1 : R.1.obj.carrier) i
    rw [Finsupp.single_eq_same, mul_one]
  have hval : ∀ c : R.1.obj.carrier,
      (show U.basis →₀ R.1.obj.carrier from c • (U.gen i).val) i = c := fun c => by
    show c * Finsupp.single i (1 : R.1.obj.carrier) i = c
    rw [Finsupp.single_eq_same, mul_one]
  have hd : ∀ {m : ℤ} {z : U.basis →₀ R.1.obj.carrier}, z ∈ U.degSubgroup m →
      (show U.basis →₀ R.1.obj.carrier from U.toDGModule.d z) i = R.1.obj.d (z i) ∧
        z i ∈ R.1.obj.deg m := fun {m z} hz => by
    have hm : z i ∈ R.1.obj.deg m := by
      simpa [SemifreeModule.degree_unitShift, U] using hz i
    refine ⟨?_, hm⟩
    conv_lhs => rw [hgen z]
    refine (congrArg (fun w : U.basis →₀ R.1.obj.carrier => w i)
      ((U.toDGModule.d_smul (U.gen i).val hm).trans ?_)).trans (hval _)
    rw [show U.toDGModule.d (U.gen i).val = 0 from
      (SemifreeModule.gen_mem_cycles_unitShift (A := R.1.obj) (n := 0) i).2, smul_zero,
      smul_zero, add_zero]
  refine ⟨fun s t h => sub_eq_zero.1 ?_, fun y => ?_⟩
  · have h0 : (s - t) • g = 0 := by rw [sub_smul, sub_eq_zero]; exact h
    obtain ⟨a, ha⟩ := DG.toZeroHomology_surjective (s - t)
    rw [← ha] at h0 ⊢
    obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.1 ((DGModule.mk_eq_zero_iff _).1 h0)
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨_, (hd hz).2, (hd hz).1.symm.trans
      ((congrArg (fun w : U.basis →₀ R.1.obj.carrier => w i) e).trans (hval a.1))⟩
  · obtain ⟨⟨z, hz, hz'⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨toZeroHomology R.1 ⟨_, (hd hz).2, (hd hz).1.symm.trans
      ((congrArg (fun w : U.basis →₀ R.1.obj.carrier => w i) hz').trans rfl)⟩,
      congrArg QuotientAddGroup.mk (Subtype.ext (hgen z).symm)⟩

/-- **Base change of scalars.** -/
theorem map_baseChange_scalarEnd (φ : R.1 ⟶ S.1) (t : zeroHomology R.1)
    (X : SSet.hoFunctor.obj (moduleCategory R)) :
    (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map (scalarEnd t X) =
      scalarEnd (zeroHomologyMap φ t)
        ((SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj X) := by
  obtain ⟨M, rfl⟩ := exists_hoObj_eq X
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective t
  obtain ⟨f, hf⟩ := exists_homCycleOfHom_eq (scalarCycle M.toDGModule a)
  have hM : toZeroHomology R.1 a • homId M.toDGModule = homClass (homCycleOfHom f) :=
    congrArg homClass (hf ▸ Subtype.ext rfl)
  let b : zeroCycles S.1 := ⟨φ.hom.toAlgHom a.1, (zeroCyclesMap φ a).2⟩
  have hN : toZeroHomology S.1 b • homId (M.baseChange φ.hom).toDGModule =
      homClass (homCycleOfHom (SemifreeModule.baseChangeHom φ.hom f)) := by
    obtain ⟨g, hg⟩ := exists_homCycleOfHom_eq (scalarCycle (M.baseChange φ.hom).toDGModule b)
    refine (congrArg homClass (hg ▸ Subtype.ext rfl) :
      toZeroHomology S.1 b • homId (M.baseChange φ.hom).toDGModule = homClass (homCycleOfHom g)).trans
      (congrArg (fun h => homClass (homCycleOfHom h)) ((M.baseChange φ.hom).hom_ext fun j => ?_))
    refine Eq.trans ?_ (SemifreeModule.baseChangeHom_gen φ.hom f j).symm
    rw [show f.toLinearMap (M.gen j).val = a.1 • (M.gen j).val from
      congrArg (fun c : homCycles _ _ 0 => c.1 (M.gen j).val) hf]
    refine Eq.trans ?_ (M.toBaseChange_smul φ.hom _ _).symm
    exact (congrArg (fun c : homCycles _ _ 0 => c.1 ((M.baseChange φ.hom).gen j).val) hg).trans
      (congrArg (b.1 • ·) (SemifreeModule.toBaseChange_gen φ.hom j).symm)
  rw [scalarEnd_moduleObject, hM, hoClass_homClass]
  refine (mapHomotopyCategory_baseChange_moduleClass φ f).trans ?_
  have key : ∀ (X : SSet.hoFunctor.obj (moduleCategory S))
      (e : X = SSet.hoObj (moduleObject S (M.baseChange φ.hom))),
      eqToHom e ≫ scalarEnd (toZeroHomology S.1 b) _ ≫ eqToHom e.symm =
        scalarEnd (toZeroHomology S.1 b) X := by
    rintro _ rfl
    simp
  refine Eq.trans ?_ (key _ (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M)))
  rw [scalarEnd_moduleObject, hN]
  rfl

end DerivedGeometry

end
