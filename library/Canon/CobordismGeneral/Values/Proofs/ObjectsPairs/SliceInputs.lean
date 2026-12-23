import Canon.CobordismGeneral.Slices.Proofs.Cover
import Canon.CobordismGeneral.Slices.Proofs.LabelledPoint
import Canon.CobordismGeneral.Slices.Proofs.SlicedValues
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.HalfDirections
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.SlicedPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPoints

/-!
# Theories without critical points as pairs of halves

The theories on the labelled bordisms without critical points of the last time are theories of
sliced bordisms, and these are the pairs of theories on the two halves of the last times which
agree on the overlap.  A stable frame of determinant one pointing down gives evaluation on the
lower half, and it agrees up to homotopy with evaluation at the labelled point.

## Main definitions

* `CobordismGeneral.Values.restrictOverlap`: restriction from a half to the overlap.
* `CobordismGeneral.Values.restrictHalves`: restriction to the two halves.
* `CobordismGeneral.Values.lowerEvaluation`: evaluation on the lower half.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_precomp_regularMap`
* `CobordismGeneral.Values.isWeakEquivalence_restrictHalves`
* `CobordismGeneral.Values.isWeakEquivalence_lowerEvaluation`
* `CobordismGeneral.Values.isHomotopic_evaluation_labelledPoint`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord Canon.Bordism Matrix
open CobordismLow (objectIndex)
open CobordismLow.Opens (fieldBord valueSub)
open CobordismLow.Slices (elementMap)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes Directions StableFrames slicedType slicedOver slicedPoint forgetLast
  regularMap labelledPoint)
open CobordismLow (Local.Sub.homOfLE Local.Sub.union Local.Diagram Local.corep Local.model
  Local.IsLocal)

variable (n : ℕ)

/-- The sliced bordisms with last times in a half, read in one direction more. -/
abbrev halfDiagram (ε : ℝ) : Local.Diagram (n + 2) :=
  forgetLast (n + 1) ⋙ (halfSub n ε).toDiagram

/-- The sliced bordisms with last times off the axis, read in one direction more. -/
abbrev overlapDiagram : Local.Diagram (n + 2) :=
  forgetLast (n + 1) ⋙ (overlapSub n).toDiagram

/-- Restriction of the maps out of a half to the overlap. -/
def restrictOverlap (ε : ℝ) (Z : Local.Diagram (n + 2)) :
    mapSpace (halfDiagram n ε) Z ⟶ mapSpace (overlapDiagram n) Z :=
  mapSpace.precomp (Functor.whiskerLeft (forgetLast (n + 1))
    (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := ε)))) Z

/-- Restriction of a half to the overlap is a Kan fibration. -/
theorem fibration_restrictOverlap (ε : ℝ) {Z : Local.Diagram (n + 2)}
    (hZ : Canon.IsInjectivelyFibrant Z) :
    open scoped SSet.modelCategoryQuillen in
    HomotopicalAlgebra.Fibration (restrictOverlap n ε Z) :=
  Slices.fibration_precomp_homOfLE Z _ hZ

/-- Restriction of the maps out of the sliced bordisms to the two halves. -/
def restrictHalves (Z : Local.Diagram (n + 2)) :
    mapSpace (forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))) Z ⟶
      pullback (restrictOverlap n (-1) Z) (restrictOverlap n 1 Z) :=
  pullback.lift (mapSpace.precomp (Functor.whiskerLeft (forgetLast (n + 1)) (halfSub n (-1)).ι) Z)
    (mapSpace.precomp (Functor.whiskerLeft (forgetLast (n + 1)) (halfSub n 1).ι) Z)
    (by rw [restrictOverlap, restrictOverlap, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp]; rfl)

variable {n}

/-- The two halves include locally in all sliced bordisms. -/
theorem isLocal_union_halfSub
    (hle : Local.Sub.union (halfSub n (-1)) (halfSub n 1) ≤
      valueSub (slicedType (n + 1)) fun _ ↦ True) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  let U : (slicedType (n + 1)).Value → Prop := fun v ↦ v.2 ∈ halfTimes n (-1)
  let V : (slicedType (n + 1)).Value → Prop := fun v ↦ v.2 ∈ halfTimes n 1
  have hopen : ∀ ε : ℝ,
      IsOpen (Prod.snd ⁻¹' halfTimes n ε : Set (slicedType (n + 1)).Value) := fun ε ↦
    isOpen_halfTimes.preimage continuous_snd
  have e : Local.Sub.union (valueSub (slicedType (n + 1)) fun v ↦ True ∧ U v)
      (valueSub (slicedType (n + 1)) fun v ↦ True ∧ V v) =
      Local.Sub.union (halfSub n (-1)) (halfSub n 1) := by
    simp only [true_and]
    rfl
  have key : ∀ {a b : CobordismLow.Local.Sub (fieldBord (slicedType (n + 1)))}
      (ha : a ≤ valueSub (slicedType (n + 1)) fun _ ↦ True)
      (hb : b ≤ valueSub (slicedType (n + 1)) fun _ ↦ True),
      a = b → Local.IsLocal (Local.Sub.homOfLE ha) → Local.IsLocal (Local.Sub.homOfLE hb) := by
    rintro a b ha hb rfl hl
    exact hl
  exact key (e ▸ hle) hle e (Slices.isLocal_union_valueSub_le (fun _ ↦ True) U V
    (fun _ _ _ ↦ trivial) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (hopen _) (hopen _)
    (fun v _ ↦ (Set.eq_univ_iff_forall.1 (halfTimes_union (n := n)) v.2)) _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}

/-- **Theories of labelled bordisms without critical points are theories of their slices.** -/
theorem isWeakEquivalence_precomp_regularMap (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (mapSpace.precomp (regularMap (n + 1)) (Local.model C)) :=
  (Slices.isLocal_regularMap (n + 1)).isWeakEquivalence
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)

/-- **Theories of sliced bordisms are pairs of theories on the two halves agreeing on the
overlap.** -/
theorem isWeakEquivalence_restrictHalves (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (restrictHalves n (Local.model C)) := by
  let w : CobordismLow.Local.Sub (fieldBord (slicedType (n + 1))) :=
    valueSub (slicedType (n + 1)) fun _ ↦ True
  have hw : ∀ ε, halfSub n ε ≤ w := fun ε _ _ _ _ _ ↦ trivial
  have hunion : Local.Sub.union (halfSub n (-1)) (halfSub n 1) ≤ w := fun _ _ _ _ _ ↦ trivial
  have h := Slices.isWeakEquivalence_restrictCover
    (overlapSub_le (n := n) (ε := -1)) (overlapSub_le (n := n) (ε := 1)) (hw _) (hw _)
    (fun _ _ _ hz p ↦ halfTimes_inter (n := n) ▸ ⟨hz.1 p, hz.2 p⟩)
    hunion (isLocal_union_halfSub hunion) hC
  have : IsIso w.ι := ⟨CobordismLow.Local.Sub.lift (𝟙 _) w fun {_ _} _ _ ↦ trivial,
    (cancel_mono w.ι).1 rfl, rfl⟩
  have : IsIso (Functor.whiskerLeft (forgetLast (n + 1)) w.ι) := inferInstance
  have e : restrictHalves n (Local.model C) =
      mapSpace.precomp (Functor.whiskerLeft (forgetLast (n + 1)) w.ι) (Local.model C) ≫
        Slices.restrictCover (overlapSub_le (n := n) (ε := -1)) (overlapSub_le (n := n) (ε := 1))
          (hw _) (hw _) (Local.model C) := by
    refine pullback.hom_ext ?_ ?_
    · rw [restrictHalves, pullback.lift_fst]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
      rw [← Canon.mapSpace.precomp_comp]
      rfl
    · rw [restrictHalves, pullback.lift_snd]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
      rw [← Canon.mapSpace.precomp_comp]
      rfl
  rw [e]
  exact ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp h

variable (n) in
/-- The stable frame of determinant one whose direction is the last basis vector negated: the
identity with the last two diagonal entries negated. -/
def lowerFrame : StableFrames (n + 1) :=
  ⟨Matrix.diagonal (Fin.snoc (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) (-1)) (-1)),
    (Matrix.mem_orthogonalGroup_iff _ _).2 <| by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      congr 1
      refine funext (Fin.lastCases (by simp) (Fin.lastCases (by simp) fun i ↦ by simp))⟩

/-- The lower frame has determinant one. -/
theorem det_lowerFrame : (lowerFrame n).matrix.det = 1 := by
  change (Matrix.diagonal _).det = 1
  simp [Matrix.det_diagonal, Fin.prod_univ_castSucc]

/-- The lower frame points into the lower half. -/
theorem direction_lowerFrame :
    StableFrames.direction (lowerFrame n) ∈ halfDirections n (-1) := by
  refine Or.inl ?_
  change 0 < (-1 : ℝ) * (lowerFrame n).matrix (Fin.last (n + 1)) (Fin.last (n + 1))
  simp [lowerFrame, StableFrames.matrix]

variable (n) in
/-- The point of the lower half with the value of the lower frame. -/
def lowerPoint : ((halfDiagram n (-1)).obj (objectIndex (n + 2))) _⦋0⦌ :=
  ⟨slicedPoint (lowerFrame n), fun _ ↦ (toDirections_mem_halfTimes_iff _).1
    (Set.mem_of_eq_of_mem (Slices.toDirections_toLastTimes _) direction_lowerFrame)⟩

variable (n) in
/-- Evaluation of the maps out of the lower half at the lower point. -/
def lowerEvaluation (Z : Local.Diagram (n + 2)) :
    mapSpace (halfDiagram n (-1)) Z ⟶ mapSpace (Local.corep (objectIndex (n + 2))) Z :=
  mapSpace.precomp (elementMap (lowerPoint n)) Z

/-- The bordisms over the lower directions are those of the lower half. -/
theorem slicedOver_halfDirections (ε : ℝ) :
    slicedOver (halfDirections n ε) = halfSub n ε :=
  CobordismLow.Local.Sub.ext fun _ ↦
    forall_congr' fun _ ↦ toDirections_mem_halfTimes_iff _

/-- **Theories on the lower half are objects**, for targets with duals, given the framed theorem
one dimension lower. -/
theorem isWeakEquivalence_lowerEvaluation
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1),
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) D))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    Canon.IsWeakEquivalence (lowerEvaluation n (Local.model C)) := by
  have key : ∀ (s : CobordismLow.Local.Sub (fieldBord (slicedType (n + 1))))
      (_ : slicedOver (halfDirections n (-1)) = s)
      (hs : s.Mem (d := objectIndex (n + 1)) (l := op ⦋0⦌) (slicedPoint (lowerFrame n))),
      Canon.IsWeakEquivalence (mapSpace.precomp
        (elementMap (F := forgetLast (n + 1) ⋙ s.toDiagram) (d := objectIndex (n + 2))
          ⟨slicedPoint (lowerFrame n), hs⟩) (Local.model C)) := by
    rintro _ rfl hs
    have : ContractibleSpace (halfDirections n (-1)) :=
      contractibleSpace_halfDirections (by norm_num)
    exact (Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).1
      ((Slices.isWeakEquivalence_evalAt_iff_precomp _).1
        (Slices.isWeakEquivalence_evalAt_slicedPointOver_forgetLast _ n.succ_pos hframed
          (exists_section_halfDirections (by norm_num)) direction_lowerFrame hC hd))
  exact key _ (slicedOver_halfDirections (-1)) (lowerPoint n).2

/-- **Evaluation at the labelled point is evaluation on the lower half**, up to homotopy. -/
theorem isHomotopic_evaluation_labelledPoint (Z : Local.Diagram (n + 2)) :
    Canon.IsHomotopic (mapSpace.precomp (elementMap (labelledPoint (n + 1))) Z)
      (mapSpace.precomp (regularMap (n + 1)) Z ≫ restrictHalves n Z ≫
        pullback.fst _ _ ≫ lowerEvaluation n Z) := by
  rw [restrictHalves, pullback.lift_fst_assoc, lowerEvaluation, ← Canon.mapSpace.precomp_comp,
    ← Canon.mapSpace.precomp_comp, Slices.elementMap_comp, Slices.elementMap_comp]
  refine CobordismLow.Slices.isHomotopic_precomp_elementMap ?_ Z
  have h := congrArg (SSet.mapπ₀ ((regularMap (n + 1)).app (objectIndex (n + 2))))
    (π₀_mk_slicedPoint_eq_default (A := lowerFrame n) (by rw [det_lowerFrame]; exact one_pos))
  exact ((SSet.mapπ₀_mk _ _).symm.trans (h.symm.trans (SSet.mapπ₀_mk _ _)))

end CobordismGeneral.Values
