import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SheafHomology
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Sheaves with a given module at an initial dg point

On a prestack with an initial dg point evaluation there is an equivalence, so every semifree module
over its algebra is the value of a quasi-coherent sheaf, up to isomorphism on homology.

## Main results

* `DerivedGeometry.Prestack.exists_sheaf_of_module`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

/-- An equivalence reaches every object up to isomorphism. -/
theorem InfinityCat.IsEquivalence.exists_mk_iso {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsEquivalence f)
    (y : Y _⦋0⦌) : ∃ x : X _⦋0⦌, Nonempty
      (HomotopyCategory.mk (V := (truncation 2).obj Y) (f.app _ x) ≅ HomotopyCategory.mk y) := by
  have := isEquivalence_hoFunctor_map hf
  let y' : hoFunctor.obj Y := HomotopyCategory.mk y
  obtain ⟨x, hx⟩ := HomotopyCategory.mk_surjective ((hoFunctor.map f).toFunctor.objPreimage y')
  exact ⟨x, ⟨eqToIso (congrArg (hoFunctor.map f).toFunctor.obj hx) ≪≫
    (hoFunctor.map f).toFunctor.objObjPreimageIso y'⟩⟩

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The modules over an algebra among all single modules. -/
def underlyingToSingle (v : (DGAlgebra k) _⦋0⦌) :
    (InfinityCat.underlying (modProj v) : SSet.{u + 1}) ⟶ singleModules k :=
  SSet.Subcomplex.lift ((InfinityCat.underlying (modProj v)).ι ≫ (Mod v).ι)
    (InfinityCat.range_le_fibre _ _ _ (by
      rw [Category.assoc]
      exact InfinityCat.fibre_ι_comp _ _))

/-- A semifree module among all single modules is its pair with the algebra. -/
theorem underlyingToSingle_moduleObject (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (M : SemifreeModule R.1.obj) :
    (underlyingToSingle (algebraVertex R)).app _ (moduleObject R M) =
      (SemifreePair.toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨R, M⟩) := by
  refine Subtype.ext ?_
  show tupleVertex (⟨R, FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k) = _
  exact (CoherentNerve.eq_ofNerve_zero _).trans
    (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))

variable [Algebra ℚ k] {Y : Prestack k}

/-- The value of a sheaf at a dg point, among all single modules. -/
theorem underlyingToSingle_underlyingEvaluation (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (underlyingToSingle _).app _ ((underlyingEvaluation Y y).app _ F) =
      (qcohSingle Y).app _ (y, F) := by
  refine Subtype.ext ?_
  have h₁ := congrArg (fun g => g.app (op ⦋0⦌) (y, F)) (qcohSingle_ι Y)
  have h₂ : (qcohFamily Y).app _ (y, F) = (sectionMap Y F).app _ y := by
    rw [sectionMap_eq_qcohFamily]
    exact congrArg (fun G => (qcohFamily Y).app (op ⦋0⦌) (y, G)) (const_app_zero F y).symm
  exact (evaluation_eq_section Y y F.1).trans (h₁.trans h₂).symm

/-- Isomorphic single modules have isomorphic homology. -/
theorem nonempty_ringHomologyIn_iso {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (n : ℤ)
    (i : HomotopyCategory.mk (V := (truncation 2).obj (singleModules k : SSet.{u + 1})) a ≅
      HomotopyCategory.mk b) :
    Nonempty ((SemifreePair.ofVertex a).ringHomologyIn n ≅
      (SemifreePair.ofVertex b).ringHomologyIn n) :=
  ⟨(singleHomologyIn k n).mapIso i⟩

/-- **Sheaves with a given module.**  At an initial dg point every semifree module over its algebra
is the value of a quasi-coherent sheaf, up to isomorphism on homology. -/
theorem exists_sheaf_of_module {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) (M : SemifreeModule R.1.obj) :
    ∃ F : (QCoh Y : SSet.{u + 1}) _⦋0⦌, ∀ n,
      Nonempty (sheafHomologyAt F n y ≅ SemifreePair.ringHomologyIn n ⟨R, M⟩) := by
  obtain ⟨w, hw⟩ : ∃ w : (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) _⦋0⦌, (underlyingToSingle _).app _ w =
        (SemifreePair.toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨R, M⟩) := by
    rw [hR]
    exact ⟨moduleObject R M, underlyingToSingle_moduleObject R M⟩
  obtain ⟨F, ⟨i⟩⟩ := (isEquivalence_underlyingEvaluation_of_isStronglyInitial Y hy).exists_mk_iso w
  refine ⟨F, fun n => ?_⟩
  have h := nonempty_ringHomologyIn_iso n
    (a := (underlyingToSingle _).app _ ((underlyingEvaluation Y y).app _ F))
    (b := (underlyingToSingle _).app _ w)
    ((hoFunctor.map (underlyingToSingle ((dgPoints.algebra Y).app _ y))).toFunctor.mapIso i)
  rwa [underlyingToSingle_underlyingEvaluation, hw, SemifreePair.ofVertex_toSingle] at h

end DerivedGeometry.Prestack

end
