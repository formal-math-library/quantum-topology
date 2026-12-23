import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.PointPrestack
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.Operators.InvertibleEnd
import Canon.Lemmas.InfinityCat.TensorOfUnit

/-!
# The zero sheaf of the point

Over a nontrivial ring the zero module has one endomorphism and the ground ring more, so on the
point neither a line bundle nor a unit is isomorphic to the zero sheaf.

## Main results

* `DerivedGeometry.Prestack.ZeroOnPoint.isEmpty_iso_zeroSheaf`
* `DerivedGeometry.Prestack.ZeroOnPoint.not_isTensorOf_empty_of_iso`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry.Prestack.ZeroOnPoint

variable {k : Type u} [CommRing k] [Algebra ℚ k]

variable (k) in
/-- A dg point of the point over the ground ring. -/
abbrev groundDGPointOfPoint : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)), rfl⟩

/-- A unit vertex is a tensor product of the empty family. -/
theorem isTensorOf_empty_of_isUnitVertex {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {t : V _⦋0⦌}
    (h : InfinityCat.IsUnitVertex q t) : InfinityCat.IsTensorOf q ![] t := by
  obtain ⟨e, he, hc, h0⟩ := h
  exact ⟨V.δ 1 e, fun i => i.elim0, SSet.Edge.mk e rfl h0, hc, he⟩

/-- A map keeps isomorphisms in the homotopy category. -/
theorem map_iso {A B : SSet.{u + 1}} (F : A ⟶ B) {x y : A _⦋0⦌}
    (h : Nonempty (hoObj x ≅ hoObj y)) :
    Nonempty (hoObj (F.app (op ⦋0⦌) x) ≅ hoObj (F.app (op ⦋0⦌) y)) :=
  ⟨(SSet.hoFunctor.map F).toFunctor.mapIso h.some⟩

omit [Algebra ℚ k] in
/-- The zero module has one endomorphism. -/
theorem subsingleton_end_zero :
    Subsingleton (hoObj (moduleObject (groundSemifree k) (zeroSemifree (groundSemifree k))) ⟶
      hoObj (moduleObject (groundSemifree k) (zeroSemifree (groundSemifree k)))) :=
  ⟨fun f g => by
    obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge f
    obtain ⟨d, rfl⟩ := exists_homMk_chainMapEdge g
    rw [show c = d from Subtype.ext (AddMonoidHom.ext fun x =>
      Finsupp.ext fun i : PEmpty.{u + 1} => i.elim)]⟩

/-- The ground ring has more than one endomorphism. -/
theorem not_subsingleton_end_ground [Nontrivial k] :
    ¬ Subsingleton (hoObj (moduleObject (groundSemifree k)
      (SemifreeModule.unit (groundSemifree k).1.obj)) ⟶ hoObj (moduleObject (groundSemifree k)
      (SemifreeModule.unit (groundSemifree k).1.obj))) := by
  intro
  let R := groundSemifree k
  let o := moduleObject R (SemifreeModule.unit R.1.obj)
  let c : DGModule.homCycles (SemifreeModule.unit R.1.obj).toDGModule
      (SemifreeModule.unit R.1.obj).toDGModule 0 := DGModule.homCycleOfHom (𝟙 _)
  have hc : DGModule.homClass c = 0 :=
    homMk_chainMapEdge_eq_iff.1 (Subsingleton.elim (α := hoObj o ⟶ hoObj o)
      (SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated)
      (SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) 0).toTruncated))
  obtain ⟨g, hg, hgc⟩ := (DGModule.homClass_eq_zero_iff c).1 hc
  have key := DFunLike.congr_fun hgc ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val
  rw [DGModule.homD_apply, (SemifreeModule.unit R.1.obj).d_gen PUnit.unit] at key
  have h1 : g ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val = 0 :=
    Finsupp.ext fun i => eq_zero_of_mem_groundDeg k
      (show (0 + (0 + 1) - 0 : ℤ) ≠ 0 by norm_num)
      (hg.1 ((SemifreeModule.unit R.1.obj).gen PUnit.unit).mem i)
  have h2 : ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val = 0 := by
    refine key.symm.trans ?_
    rw [h1, map_zero]
    exact sub_eq_zero.2 ((congrArg _ (map_zero g)).trans (smul_zero _)).symm
  exact one_ne_zero (α := k) (Finsupp.single_eq_zero.1 h2)

/-- The restriction of a line bundle to a point is not isomorphic to the zero sheaf. -/
theorem isEmpty_iso_zeroSheaf [Nontrivial k] {Y : Prestack k} (f : point k ⟶ Y)
    {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle Y M) :
    IsEmpty (hoObj ((underlyingPullback f).app (op ⦋0⦌) M) ≅ hoObj (zeroSheaf (point k))) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨-, L', -, t, ht, ht₀⟩ := hM
  have := quasicategory_dgAlgebra k
  have hf := isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f
  let R := groundSemifree k
  let y := groundDGPointOfPoint k
  let C : SymmetricMonoidalInfinityCategory :=
    ⟨Mod (algebraVertex R), modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have hF : IsSymMonFunctor (qcohProj (point k)) C.proj (evaluation _ y) :=
    isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) _ y
  let z : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := moduleObject R (zeroSemifree R)
  let o : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := moduleObject R (SemifreeModule.unit R.1.obj)
  let m : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ :=
    (underlyingEvaluation _ y).app (op ⦋0⦌) ((underlyingPullback f).app (op ⦋0⦌) M)
  let b : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ :=
    (underlyingEvaluation _ y).app (op ⦋0⦌) ((underlyingPullback f).app (op ⦋0⦌) L')
  have hz : (underlyingEvaluation _ y).app (op ⦋0⦌) (zeroSheaf (point k)) = z :=
    Subtype.ext (Subtype.ext ((evaluation_zeroSheaf _ y).trans
      ((CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans
        (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) z.1.1).symm)))
  have e : Nonempty (hoObj m ≅ hoObj z) := by
    have h := map_iso (underlyingEvaluation _ y) ⟨i⟩
    rw [hz] at h
    exact h
  have : Subsingleton (hoObj z ⟶ hoObj z) := subsingleton_end_zero
  have : Subsingleton (hoObj m ⟶ hoObj m) := (e.some.homCongr e.some).subsingleton
  let t' := (evaluation _ y).app (op ⦋0⦌) ((Prestack.pullback f).app (op ⦋0⦌) t)
  have h₁ : InfinityCat.IsTensorOf C.proj ![m.1, b.1] t' := by
    refine (congrArg (fun x => InfinityCat.IsTensorOf C.proj x _) ?_).mp ((ht.map hf).map hF)
    funext i
    fin_cases i <;> rfl
  have h₀ : InfinityCat.IsTensorOf C.proj ![] t' :=
    (congrArg (fun x => InfinityCat.IsTensorOf C.proj x _) (funext fun i => i.elim0)).mp
      ((ht₀.map hf).map hF)
  exact not_subsingleton_end_ground (Operators.subsingleton_end_of_isTensorOf (C := C) (o := o) h₁ h₀
    (isTensorOf_empty_of_isUnitVertex (isUnitVertex_unitObject R)))

/-- If one unit has one endomorphism then so has each. -/
theorem subsingleton_end_of_units {C : SymmetricMonoidalInfinityCategory.{u}}
    {x o : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : InfinityCat.IsTensorOf C.proj ![] x.1)
    (ho : InfinityCat.IsTensorOf C.proj ![] o.1) [Subsingleton (hoObj x ⟶ hoObj x)] :
    Subsingleton (hoObj o ⟶ hoObj o) := by
  obtain ⟨a⟩ := Operators.nonempty_iso_unit_of_isTensorOf hx (Operators.underlyingColour x).2
  obtain ⟨c⟩ := Operators.nonempty_iso_unit_of_isTensorOf ho (Operators.underlyingColour o).2
  have hG : ∀ z : (underlying C.proj : SSet.{u}) _⦋0⦌,
      (Operators.underlyingColour z ⟶ Operators.underlyingColour z) ≃ (hoObj z ⟶ hoObj z) :=
    fun z => (Functor.FullyFaithful.ofFullyFaithful (Operators.underlyingToColours C)).homEquiv.symm
  have : Subsingleton (Operators.underlyingColour x ⟶ Operators.underlyingColour x) :=
    (hG x).subsingleton
  let i : Operators.underlyingColour o ≅ Operators.underlyingColour x := c ≪≫ a.symm
  exact ((hG o).symm.trans (i.homCongr i)).subsingleton

/-- A unit of the sheaves on the point is not isomorphic to the zero sheaf. -/
theorem not_isTensorOf_empty_of_iso [Nontrivial k]
    {o : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} (i : hoObj o ≅ hoObj (zeroSheaf (point k))) :
    ¬ InfinityCat.IsTensorOf (qcohProj (point k)) ![] o.1 := fun ho => by
  have := quasicategory_dgAlgebra k
  let R := groundSemifree k
  let y := groundDGPointOfPoint k
  let C : SymmetricMonoidalInfinityCategory :=
    ⟨Mod (algebraVertex R), modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have hF : IsSymMonFunctor (qcohProj (point k)) C.proj (evaluation _ y) :=
    isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) _ y
  let z : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := moduleObject R (zeroSemifree R)
  let m : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := (underlyingEvaluation _ y).app (op ⦋0⦌) o
  have hz : (underlyingEvaluation _ y).app (op ⦋0⦌) (zeroSheaf (point k)) = z :=
    Subtype.ext (Subtype.ext ((evaluation_zeroSheaf _ y).trans
      ((CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans
        (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) z.1.1).symm)))
  have e : Nonempty (hoObj m ≅ hoObj z) := by
    have h := map_iso (underlyingEvaluation _ y) ⟨i⟩
    rw [hz] at h
    exact h
  have : Subsingleton (hoObj z ⟶ hoObj z) := subsingleton_end_zero
  have : Subsingleton (hoObj m ⟶ hoObj m) := (e.some.homCongr e.some).subsingleton
  have hm : InfinityCat.IsTensorOf C.proj ![] m.1 :=
    (congrArg (fun x => InfinityCat.IsTensorOf C.proj x _) (funext fun j => j.elim0)).mp (ho.map hF)
  exact not_subsingleton_end_ground (subsingleton_end_of_units (C := C) (x := m) hm
    (o := moduleObject R (SemifreeModule.unit R.1.obj))
    (isTensorOf_empty_of_isUnitVertex (isUnitVertex_unitObject R)))

end DerivedGeometry.Prestack.ZeroOnPoint

end
