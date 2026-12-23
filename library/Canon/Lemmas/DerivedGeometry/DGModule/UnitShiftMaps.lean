import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellHomology
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology

/-!
# Maps between the algebra and its shifts

Over a semifree algebra `R` a map from the shift by `n` of the algebra to the algebra is, up to
homotopy, a class of degree `n`, and composition with an endomorphism of the algebra multiplies
it.  So there are no such maps in a degree without homology, the endomorphisms form a field when
the classes of degree zero do, and a class generating the homology of degree `n` over those of
degree zero gives a map from which every other is obtained by an endomorphism.

## Main results

* `DerivedGeometry.eq_zero_of_hom_unitShift`: vanishing.
* `DerivedGeometry.isIso_of_ne_zero_hom_unit`: the field.
* `DerivedGeometry.exists_hom_unitShift_generator`: the generator.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule CommDGAlgCat

noncomputable section

namespace DerivedGeometry

namespace SemifreeModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {n : ℤ}

/-- The coordinate of an element of the algebra as a module over itself. -/
def unitCoordinate (x : (unit A).toDGModule.carrier) : A.carrier :=
  (show PUnit.{u + 1} →₀ A.carrier from x) PUnit.unit

/-- The coordinate is linear. -/
theorem unitCoordinate_smul (a : A.carrier) (x : (unit A).toDGModule.carrier) :
    unitCoordinate (a • x) = a * unitCoordinate x :=
  Finsupp.smul_apply a (show PUnit.{u + 1} →₀ A.carrier from x) PUnit.unit

/-- An element is its coordinate times the generator. -/
theorem eq_unitCoordinate_smul_gen (x : (unit A).toDGModule.carrier) :
    x = unitCoordinate x • ((unit A).gen PUnit.unit).val :=
  (Finsupp.unique_single (show PUnit.{u + 1} →₀ A.carrier from x)).trans
    (((Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one _))).symm)

/-- The value at the generator of a map from a shift of the algebra to the algebra. -/
def shiftCoefficient (g : ((unit A).shift n).toDGModule ⟶ (unit A).toDGModule) : A.carrier :=
  unitCoordinate (g.toLinearMap (((unit A).shift n).gen PUnit.unit).val)

/-- The value at the generator of an endomorphism of the algebra. -/
def unitCoefficientOfEnd (h : (unit A).toDGModule ⟶ (unit A).toDGModule) : A.carrier :=
  unitCoordinate (h.toLinearMap ((unit A).gen PUnit.unit).val)

/-- Composition with an endomorphism multiplies the value at the generator. -/
theorem shiftCoefficient_comp (g : ((unit A).shift n).toDGModule ⟶ (unit A).toDGModule)
    (h : (unit A).toDGModule ⟶ (unit A).toDGModule) :
    shiftCoefficient (g ≫ h) = shiftCoefficient g * unitCoefficientOfEnd h := by
  unfold shiftCoefficient unitCoefficientOfEnd
  rw [DGModule.comp_apply]
  conv_lhs => rw [eq_unitCoordinate_smul_gen (g.toLinearMap _)]
  rw [map_smul, unitCoordinate_smul]

/-- The value at the generator of a map from a shift is a boundary of the algebra exactly when it
is one of the algebra as a module. -/
theorem mem_boundaries_iff_coefficient {x : (unit A).toDGModule.carrier} {m : ℤ} :
    x ∈ (unit A).toDGModule.boundaries m ↔
      ∃ b ∈ A.deg (m + 1), A.d b = unitCoordinate x := by
  change _ ↔ ∃ b ∈ A.deg (m + 1), A.d b = (show PUnit.{u + 1} →₀ A.carrier from x) PUnit.unit
  change PUnit.{u + 1} →₀ A.carrier at x
  constructor
  · rintro ⟨w, hw, hwx⟩
    change PUnit.{u + 1} →₀ A.carrier at w
    refine ⟨_, mem_deg_unit_iff.1 hw, ?_⟩
    rw [← hwx]
    conv_rhs => rw [Finsupp.unique_single w]
    exact (Finsupp.single_eq_same.symm.trans
      (congrArg (fun f : PUnit.{u + 1} →₀ A.carrier => f PUnit.unit) (unit_d_single _).symm))
  · rintro ⟨b, hb, hbx⟩
    refine ⟨Finsupp.single PUnit.unit b, single_mem_deg_unit hb, ?_⟩
    exact (unit_d_single b).trans ((congrArg _ hbx).trans (Finsupp.unique_single _).symm)

/-- The value at the generator is a cycle of degree `n`. -/
theorem shiftCoefficient_mem (g : ((unit A).shift n).toDGModule ⟶ (unit A).toDGModule) :
    shiftCoefficient g ∈ A.deg n ∧ A.d (shiftCoefficient g) = 0 := by
  have h := DGModule.map_mem_cycles g (gen_mem_cycles_unitShift (A := A) (n := n) PUnit.unit)
  refine ⟨mem_deg_unit_iff.1 h.1, ?_⟩
  have e := Finsupp.unique_single (show PUnit.{u + 1} →₀ A.carrier from
    g.toLinearMap (((unit A).shift n).gen PUnit.unit).val)
  exact Finsupp.single_injective PUnit.unit (((unit_d_single _).symm.trans
    ((congrArg _ e.symm).trans h.2)).trans (Finsupp.single_zero _).symm)

/-- Every cycle of degree zero is the value at the generator of an endomorphism. -/
theorem exists_end_coefficient {c : A.carrier} (hc : c ∈ A.deg 0) (hd : A.d c = 0) :
    ∃ h : (unit A).toDGModule ⟶ (unit A).toDGModule, unitCoefficientOfEnd h = c := by
  let v : (unit A).toDGModule.carrier :=
    show PUnit.{u + 1} →₀ A.carrier from Finsupp.single PUnit.unit c
  refine ⟨(unit A).lift (N := (unit A).toDGModule) (fun _ => v)
    (fun _ => single_mem_deg_unit hc) (fun _ => ?_), ?_⟩
  · refine ((unit_d_single c).trans ((congrArg _ hd).trans (Finsupp.single_zero _))).trans ?_
    exact (map_zero _).symm
  · exact (congrArg unitCoordinate ((unit A).lift_gen (N := (unit A).toDGModule) (fun _ => v) _ _
      PUnit.unit)).trans Finsupp.single_eq_same

/-- Every cycle of degree `n` is the value at the generator of a map from the shift. -/
theorem exists_hom_shiftCoefficient {z : A.carrier} (hz : z ∈ A.deg n) (hd : A.d z = 0) :
    ∃ g : ((unit A).shift n).toDGModule ⟶ (unit A).toDGModule, shiftCoefficient g = z := by
  obtain ⟨g, hg⟩ := exists_hom_unitShift (N := (unit A).toDGModule)
    (z := (Finsupp.single PUnit.unit z : PUnit.{u + 1} →₀ A.carrier))
    ⟨single_mem_deg_unit hz,
      (unit_d_single z).trans ((congrArg _ hd).trans (Finsupp.single_zero _))⟩
  exact ⟨g, (congrArg unitCoordinate (hg PUnit.unit)).trans Finsupp.single_eq_same⟩

end SemifreeModule

open SemifreeModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {n : ℤ}

/-- A map from a shift of the algebra to the algebra is zero exactly when the value at the
generator is a boundary. -/
theorem moduleClass_unitShift_eq_zero_iff
    [HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory]
    (g : ((SemifreeModule.unit R.1.obj).shift n).toDGModule ⟶
      (SemifreeModule.unit R.1.obj).toDGModule) :
    moduleClass g = 0 ↔ shiftCoefficient g ∈ homogeneousBoundaries R.1 n :=
  (moduleClass_eq_zero_iff g).trans mem_boundaries_iff_coefficient

/-- Maps from a shift with congruent values at the generator are equal. -/
theorem moduleClass_eq_of_sub_mem
    (g g' : ((SemifreeModule.unit R.1.obj).shift n).toDGModule ⟶
      (SemifreeModule.unit R.1.obj).toDGModule)
    (h : shiftCoefficient g - shiftCoefficient g' ∈ homogeneousBoundaries R.1 n) :
    moduleClass g = moduleClass g' :=
  homMk_chainMapEdge_eq_iff.2 ((homClass_eq_iff_unitShift g g' PUnit.unit).2
    (mem_boundaries_iff_coefficient.2 h))

variable [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]

/-- **Without homology in degree `n` there are no maps from the shift by `n`.** -/
theorem eq_zero_of_hom_unitShift
    (hn : homogeneousCycles R.1 n ≤ homogeneousBoundaries R.1 n)
    (f : (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
      SSet.hoFunctor.obj (moduleCategory R)) ⟶
        SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) : f = 0 :=
  (forall_hom_shift_unit_eq_zero_iff R n _).2
    ((homologyVanishes_unit_iff n).2 fun _ ha hd => hn ⟨ha, hd⟩) f

/-- **A generator of the homology of degree `n`** gives a map from the shift from which every
other is obtained by an endomorphism of the algebra. -/
theorem exists_hom_unitShift_generator {z : R.1.obj.carrier}
    (hz : z ∈ homogeneousCycles R.1 n) (hz₀ : z ∉ homogeneousBoundaries R.1 n)
    (hgen : ∀ x ∈ homogeneousCycles R.1 n, ∃ c ∈ homogeneousCycles R.1 0,
      x - z * c ∈ homogeneousBoundaries R.1 n) :
    ∃ g₀ : (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
      SSet.hoFunctor.obj (moduleCategory R)) ⟶
        SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj)),
      g₀ ≠ 0 ∧ ∀ f : (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
        SSet.hoFunctor.obj (moduleCategory R)) ⟶
          SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj)),
        ∃ a : (SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) :
          SSet.hoFunctor.obj (moduleCategory R)) ⟶ _, f = g₀ ≫ a := by
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (SSet.hoFunctor.obj (moduleCategory R)))
  obtain ⟨g, hg⟩ := exists_hom_shiftCoefficient hz.1 hz.2
  refine ⟨moduleClass g,
    fun h => hz₀ (hg ▸ (moduleClass_unitShift_eq_zero_iff g).1 h), fun f => ?_⟩
  obtain ⟨g', rfl⟩ := exists_moduleClass_eq f
  obtain ⟨c, hc, hx⟩ := hgen _ (shiftCoefficient_mem g')
  obtain ⟨a, ha⟩ := exists_end_coefficient hc.1 hc.2
  refine ⟨moduleClass a, Eq.trans ?_ (moduleClass_comp g a).symm⟩
  refine moduleClass_eq_of_sub_mem _ _ ?_
  rw [shiftCoefficient_comp, hg, ha]
  exact hx

/-- **The endomorphisms of the algebra form a field** when its classes of degree zero do. -/
theorem isIso_of_ne_zero_hom_unit
    (hfield : ∀ c ∈ homogeneousCycles R.1 0, c ∉ homogeneousBoundaries R.1 0 →
      ∃ c' ∈ homogeneousCycles R.1 0, c * c' - 1 ∈ homogeneousBoundaries R.1 0)
    (f : (SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) :
      SSet.hoFunctor.obj (moduleCategory R)) ⟶
        SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) (hf : f ≠ 0) : IsIso f := by
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (SSet.hoFunctor.obj (moduleCategory R)))
  let U := SemifreeModule.unit R.1.obj
  -- the unshifted copy
  let e : (U.shift 0).toDGModule ⟶ U.toDGModule :=
    SemifreeModule.mapBasis (M := U.shift 0) (M' := U) id
      (fun i => (degree_unitShift (A := R.1.obj) (n := 0) i).symm)
      (fun i => (Finsupp.mapDomain_zero (f := id)).symm.trans
        (congrArg (Finsupp.mapDomain id) (d_gen_unitShift (A := R.1.obj) (n := 0) i).symm))
  have he : shiftCoefficient e = 1 :=
    (congrArg unitCoordinate (SemifreeModule.mapBasis_gen (M := U.shift 0) (M' := U) id _ _
      PUnit.unit)).trans Finsupp.single_eq_same
  have : Subsingleton (U.shift 0).basis := inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton U.basis := inferInstanceAs (Subsingleton PUnit)
  have hei : IsIso (moduleClass e) := by
    let e' : U.toDGModule ⟶ (U.shift 0).toDGModule :=
      SemifreeModule.mapBasis (M := U) (M' := U.shift 0) id
        (fun i => degree_unitShift (A := R.1.obj) (n := 0) i)
        (fun i => (d_gen_unitShift (A := R.1.obj) (n := 0) i).trans
          (Finsupp.mapDomain_zero (f := id)).symm)
    refine ⟨moduleClass e', ?_, ?_⟩
    · rw [moduleClass_comp]
      refine Eq.trans (congrArg (fun m => moduleClass m) ?_) (homMk_chainMapEdge_id)
      exact (U.shift 0).hom_ext fun i => ((congrArg e'.toLinearMap
        (SemifreeModule.mapBasis_gen (M := U.shift 0) (M' := U) id _ _ i)).trans
          (SemifreeModule.mapBasis_gen (M := U) (M' := U.shift 0) id _ _ i))
    · rw [moduleClass_comp]
      refine Eq.trans (congrArg (fun m => moduleClass m) ?_) (homMk_chainMapEdge_id)
      exact U.hom_ext fun i => ((congrArg e.toLinearMap
        (SemifreeModule.mapBasis_gen (M := U) (M' := U.shift 0) id _ _ i)).trans
          (SemifreeModule.mapBasis_gen (M := U.shift 0) (M' := U) id _ _ i))
  obtain ⟨h, rfl⟩ := exists_moduleClass_eq f
  have hc : shiftCoefficient (e ≫ h) = unitCoefficientOfEnd h := by
    rw [shiftCoefficient_comp, he, one_mul]
  have hm := shiftCoefficient_mem (e ≫ h)
  rw [hc] at hm
  obtain ⟨c', hc', hcc⟩ := hfield _ hm fun hb => hf ((cancel_epi (moduleClass e)).1
    (((moduleClass_comp e h).trans
      ((moduleClass_unitShift_eq_zero_iff _).2 (hc.symm ▸ hb))).trans comp_zero.symm))
  obtain ⟨h', hh'⟩ := exists_end_coefficient hc'.1 hc'.2
  have key : ∀ q : U.toDGModule ⟶ U.toDGModule, unitCoefficientOfEnd q - 1 ∈
      homogeneousBoundaries R.1 0 → moduleClass q = 𝟙 _ := fun q hq =>
    (cancel_epi (moduleClass e)).1 (by
      rw [Category.comp_id, moduleClass_comp]
      refine moduleClass_eq_of_sub_mem _ _ ?_
      rw [shiftCoefficient_comp, he, one_mul]
      exact hq)
  have hmul : ∀ a b : U.toDGModule ⟶ U.toDGModule,
      unitCoefficientOfEnd (a ≫ b) = unitCoefficientOfEnd a * unitCoefficientOfEnd b :=
    fun a b => by
    have := shiftCoefficient_comp (e ≫ a) b
    rw [Category.assoc, shiftCoefficient_comp, shiftCoefficient_comp, he, one_mul, one_mul] at this
    exact this
  refine ⟨moduleClass h', (moduleClass_comp h h').trans (key _ ?_),
    (moduleClass_comp h' h).trans (key _ ?_)⟩ <;> rw [hmul, hh']
  · exact hcc
  · have e := R.1.property hm.1 hc'.1
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at e
    rwa [← e]

end DerivedGeometry

end
