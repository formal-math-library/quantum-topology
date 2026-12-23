import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.GroundModules

/-!
# Modules over the ground ring as values of D-modules on the point

Every module over the algebra of a strongly initial dg point is the value there of a sheaf, and
the free module on one generator has the ground ring as homology in the degree of the generator
and none in the other degrees.

## Main results

* `DerivedGeometry.Prestack.exists_underlyingEvaluation_eq`: the sheaf with a given value.
* `DerivedGeometry.GroundModules.exists_homologyEquiv_shift`,
  `DerivedGeometry.GroundModules.subsingleton_homology_shift`: the homology of one generator.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace Prestack

/-- Every single module over the algebra of a strongly initial dg point is the value there of a
sheaf. -/
theorem exists_underlyingEvaluation_eq [Algebra ℚ k] (Y : Prestack k)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : InfinityCat.IsStronglyInitial y)
    (M : (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) _⦋0⦌) :
    ∃ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌, (underlyingEvaluation Y y).app _ x = M := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  have := rlp_evaluation_of_isStronglyInitial
    (isCoCartesianFibration_moduleFamilyProj k) Y hy _
      (MorphismProperty.monomorphisms.infer_property (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι)
  have sq : CommSq ((Subcomplex.isInitialBot).to _) (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
      (evaluation Y y) (SSet.yonedaEquiv.symm M.1) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hv : (evaluation Y y).app _ (SSet.yonedaEquiv sq.lift) = M.1 := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨⟨SSet.yonedaEquiv sq.lift, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 ?_⟩, ?_⟩
  · rw [← evaluation_proj Y y, NatTrans.comp_app_apply, hv]
    exact (InfinityCat.vertex_mem_fibre_iff _ _ _).1 M.2
  · exact Subtype.ext hv

/-- A dg point over the ground ring of the de Rham prestack of the point is strongly initial. -/
theorem isStronglyInitial_deRham_point (y : (dgPoints (deRham (point k)) : SSet.{u + 1}) _⦋0⦌)
    (hy : (dgPoints.algebra _).app _ y = algebraVertex (GroundModules.ground k)) :
    InfinityCat.IsStronglyInitial y :=
  (isStronglyInitial_dgPoint_iff _ (trivialFibrations_deRham _ trivialFibrations_point) y).1
    (hy ▸ isStronglyInitial_groundSemifree k)

end Prestack

namespace GroundModules

variable (k)

/-- The free module on one generator of degree `n`. -/
noncomputable abbrev shiftModule (n : ℤ) : SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.free (groundAlgebra k).obj fun _ : PUnit.{u + 1} => n

/-- The tuple that consists of one free generator of degree `n`. -/
noncomputable abbrev shiftTuple (n : ℤ) : SemifreeTuple k :=
  ⟨ground k, InfinityCat.FinPtd.of 1, fun _ => shiftModule k n⟩

/-- The differential of the module on one generator vanishes. -/
theorem shift_d_eq_zero (n : ℤ) (x : (shiftModule k n).toDGModule.carrier) :
    (shiftModule k n).toDGModule.d x = 0 := by
  have h : SemifreeModule.extendD (groundAlgebra k).obj (shiftModule k n).differential = 0 :=
    Finsupp.addHom_ext fun i c => by
      rw [SemifreeModule.extendD_single]
      show Finsupp.single i (0 : (groundAlgebra k).obj.carrier) + _ • (0 : _ →₀ _) = 0
      rw [Finsupp.single_zero, smul_zero, add_zero]
  exact DFunLike.congr_fun h x

/-- One generator has the ground ring as homology in its degree, linearly. -/
theorem exists_homologyEquiv_shift (n : ℤ) :
    ∃ e : (shiftModule k n).toDGModule.homology n ≃+ k,
      ∀ (c : k) (h : (shiftModule k n).toDGModule.homology n),
        e (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • h) = c * e h := by
  let M := shiftModule k n
  have hm : ∀ x : PUnit.{u + 1} →₀ k, x ∈ M.toDGModule.cycles n := fun x =>
    ⟨fun j => by
      change x j ∈ groundDeg k (n - n)
      simp [groundDeg], shift_d_eq_zero k n x⟩
  let f : M.toDGModule.cycles n →+ k :=
    { toFun := fun x => (show PUnit.{u + 1} →₀ k from x.1) PUnit.unit
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hb : (M.toDGModule.boundaries n).addSubgroupOf (M.toDGModule.cycles n) ≤ f.ker := by
    intro x hx
    obtain ⟨y, -, e⟩ := AddSubgroup.mem_map.1 hx
    change (show PUnit.{u + 1} →₀ k from x.1) PUnit.unit = 0
    rw [← show M.toDGModule.d y = x.1 from e, shift_d_eq_zero]
    rfl
  refine ⟨AddEquiv.ofBijective (QuotientAddGroup.lift _ f hb) ⟨?_, fun c =>
    ⟨QuotientAddGroup.mk (⟨Finsupp.single PUnit.unit c, hm _⟩ : M.toDGModule.cycles n),
      Finsupp.single_eq_same⟩⟩, fun c h => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun h => ?_
    induction h using QuotientAddGroup.induction_on with
    | H x =>
      intro hx
      have h0 : x = 0 := Subtype.ext (Finsupp.ext fun _ => hx)
      rw [h0]
      rfl
  · induction h using QuotientAddGroup.induction_on with
    | H x => rfl

/-- One generator has no homology outside its degree. -/
theorem subsingleton_homology_shift {n m : ℤ} (h : m ≠ n) :
    Subsingleton ((shiftModule k n).toDGModule.homology m) := by
  refine ⟨fun a b => ?_⟩
  suffices hz : ∀ x, x = (0 : (shiftModule k n).toDGModule.homology m) from
    (hz a).trans (hz b).symm
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    have h0 : x = 0 := Subtype.ext (Finsupp.ext fun j =>
      eq_zero_of_mem_groundDeg k (sub_ne_zero.2 h) (x.2.1 j))
    rw [h0]
    rfl

/-- A tuple that is one generator has the ground ring as homology in its degree, linearly. -/
theorem exists_homologyEquiv_of_eq {T : SemifreeTuple k} {n m : ℤ} (hT : T = shiftTuple k n)
    (hm : m = n) (a : Fin T.index.card) :
    ∃ e : (T.obj a).toDGModule.homology m ≃+ k,
      ∀ (c : k) (h : (T.obj a).toDGModule.homology m),
        e (algebraMap k (CommDGAlgCat.zeroHomology T.alg.1) c • h) = c * e h := by
  subst hT hm
  exact exists_homologyEquiv_shift k _

/-- A tuple that is one generator has no homology outside its degree. -/
theorem subsingleton_homology_of_eq {T : SemifreeTuple k} {n m : ℤ} (hT : T = shiftTuple k n)
    (h : m ≠ n) (a : Fin T.index.card) : Subsingleton ((T.obj a).toDGModule.homology m) := by
  subst hT
  exact subsingleton_homology_shift k h

end GroundModules

end DerivedGeometry
