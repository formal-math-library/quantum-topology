import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismGeneral.Values.Proofs.Configuration.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.UnitTranslation

/-!
# The classes of a truncated target, read in the target

A cap of the truncation of a target in `j + 3` directions is read in the last two of the first
`j + 2` directions.  In the target these are the first two of the last three directions, the last
index being zero.  The two readings differ by a levelwise weak equivalence of fibrant complete
diagrams, which keeps and reflects units.  So the chosen components of the truncation are those of
maps which, read in the first two of the last three directions of the target, have a unit.

## Main definitions

* `CobordismGeneral.Values.truncatedTwo j Z`: a diagram read in the first two of its last three
  directions, the last index being zero.
* `CobordismGeneral.Values.truncatedMaps j W Z`: maps out of cubes read in one direction more, as
  maps into that reading.
* `CobordismGeneral.Values.readTruncated j s Z`: the same for the parts of the configuration.

## Main results

* `CobordismGeneral.Values.lastTwo_comp_appendLast`: the two orders of reading agree.
* `CobordismGeneral.Values.mapπ₀_preimage_unitCorners`: levelwise weak equivalences keep and
  reflect units.
* `CobordismGeneral.Values.truncationReading_preimage_capClasses`: **the classes of the
  truncation in the target.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- Fixing the first index commutes with appending a zero. -/
theorem fixIndex_comp_appendLast (q : SimplexCategory) (m : ℕ) :
    fixIndex q m ⋙ Slices.appendLast (m + 1) = Slices.appendLast m ⋙ fixIndex q (m + 1) := by
  have e : consIndex q m ⋙ appendZeroFunctor (m + 1) 1 =
      appendZeroFunctor m 1 ⋙ consIndex q (m + 1) := by
    refine Functor.pi_ext _ _ fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      rw [Functor.assoc, appendZeroFunctor_comp_eval_last]
      exact (appendZeroFunctor_comp_eval_last m).symm
    | cast i =>
      rw [Functor.assoc, appendZeroFunctor_comp_eval_castSucc]
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact (appendZeroFunctor_comp_eval_castSucc m i).symm
  exact congrArg (fun F : (Fin m → SimplexCategory) ⥤ (Fin (m + 2) → SimplexCategory) ↦
    (𝟭 SegalGamma).prod F.op) e

/-- The last two directions before an appended zero are the first two of the last three. -/
theorem lastTwo_comp_appendLast (j : ℕ) :
    lastTwo j ⋙ Slices.appendLast (j + 2) = Slices.appendLast 2 ⋙ lastThree j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change lastTwo j ⋙ (fixIndex (.mk 1) (j + 2) ⋙ Slices.appendLast (j + 2 + 1)) =
      (Slices.appendLast 2 ⋙ lastThree j) ⋙ fixIndex (.mk 1) (j + 3)
    rw [fixIndex_comp_appendLast, ← ih]
    rfl

/-- A diagram read in the first two of its last three directions, the last index being zero. -/
abbrev truncatedTwo (j : ℕ) (Z : Local.Diagram (j + 3)) : Local.Diagram 2 :=
  Slices.appendLast 2 ⋙ lastThree j ⋙ Z

/-- Truncating a diagram is truncating its curried target. -/
theorem curry_appendLast {m : ℕ} (Z : Local.Diagram (m + 1)) :
    Functor.curry.obj (Slices.appendLast m ⋙ Z) =
      Functor.curry.obj Z ⋙ NUpleSimplicialSpace.truncation m 1 :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ by
    erw [Category.id_comp, Category.comp_id]
    ext k : 2
    change Z.map ((Slices.appendLast m).map ((f, 𝟙 k) : (a, k) ⟶ (b, k))) =
      Z.map (f, 𝟙 ((appendZeroFunctor m 1).op.obj k))
    exact congrArg Z.map (Prod.ext rfl ((appendZeroFunctor m 1).op.map_id k))

variable {j : ℕ}

/-- The reading is complete when the diagram is. -/
theorem isSymmetricMonoidalComplete_truncatedTwo {Z : Local.Diagram (j + 3)}
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (truncatedTwo j Z)) :=
  (curry_appendLast (lastThree j ⋙ Z)).symm ▸
    Slices.isSymmetricMonoidalComplete_truncation (isSymmetricMonoidalComplete_curry_lastThree hZ)

/-- The reading is injectively fibrant when the diagram is. -/
theorem isInjectivelyFibrant_truncatedTwo {Z : Local.Diagram (j + 3)}
    (hZ : Canon.IsInjectivelyFibrant Z) : Canon.IsInjectivelyFibrant (truncatedTwo j Z) :=
  Canon.IsInjectivelyFibrant.of_adjunction ((Slices.appendLastAdjunction 2).whiskerLeft SSet.{0})
    (isInjectivelyFibrant_lastThree j hZ)

/-- The model of a complete target, read in the first two of its last three directions, is
complete. -/
theorem isSymmetricMonoidalComplete_truncatedTwo_model
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (truncatedTwo j (Local.model C))) :=
  isSymmetricMonoidalComplete_truncatedTwo (Local.isSymmetricMonoidalComplete_curry_model hC)

/-- Maps out of a cube read in one direction more are maps into the reading in the first two of
the last three directions. -/
def truncatedMaps (j : ℕ) (W : Local.Diagram 2) (Z : Local.Diagram (j + 3)) :
    mapSpace (Slices.forgetLast (j + 2) ⋙ (cubeTwo j).obj W) Z ≅
      mapSpace W (truncatedTwo j Z) :=
  (Canon.mapSpace.adjointIso
      ((Slices.appendLastAdjunction (j + 2)).whiskerLeft SSet.{0}) ((cubeTwo j).obj W) Z).symm ≪≫
    cubeTwoMaps j W (Slices.appendLast (j + 2) ⋙ Z) ≪≫
      eqToIso (congrArg (fun G ↦ mapSpace W (G ⋙ Z)) (lastTwo_comp_appendLast j))

/-- A map out of a part of the configuration times the cube, in one direction more, read in the
first two of the last three directions. -/
abbrev readTruncated (j : ℕ) (s : LowerSet (Local.Face 1 Local.pairIndex))
    (Z : Local.Diagram (j + 3)) :
    mapSpace (Slices.forgetLast (j + 2) ⋙ cubePart j s) Z ⟶
      mapSpace (Local.part s).toDiagram (truncatedTwo j Z) :=
  (truncatedMaps j (Local.part s).toDiagram Z).hom

/-! ### Units along levelwise weak equivalences -/

section Invariance

variable {X Y : Local.Diagram 2} (φ : X ⟶ Y)

/-- A levelwise weak equivalence into a diagram has, on a fibrant source, a left inverse on
components of maps. -/
theorem exists_leftInverse_mapπ₀_postcomp {J : Type} [SmallCategory J] {A B : J ⥤ SSet.{0}}
    (hA : Canon.IsInjectivelyFibrant A) {w : A ⟶ B} (hw : Canon.IsLevelwiseWeakEquivalence w) :
    ∃ g : B ⟶ A, ∀ (W : J ⥤ SSet.{0}) (c : SSet.π₀ (mapSpace W A)),
      SSet.mapπ₀ (mapSpace.postcomp W g) (SSet.mapπ₀ (mapSpace.postcomp W w) c) = c := by
  obtain ⟨g, hg⟩ := mapSpace.exists_comp_eq_of_levelwise hA hw (𝟙 A)
  refine ⟨g, fun W c ↦ ?_⟩
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨h, rfl⟩ := mapSpace.ofHom_surjective y
  have e := congrArg (SSet.mapπ₀ (mapSpace.precomp h A)) hg
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
    Category.comp_id] at e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.postcomp_ofHom, mapSpace.postcomp_ofHom,
    Category.assoc]
  exact e

variable (hX : IsSymmetricMonoidalComplete (Functor.curry.obj X))
  (hY : IsSymmetricMonoidalComplete (Functor.curry.obj Y))
  (hF : Canon.IsInjectivelyFibrant X) (hφ : Canon.IsLevelwiseWeakEquivalence φ)

include hF hφ in
/-- **Levelwise weak equivalences keep and reflect universal caps.** -/
theorem mapπ₀_preimage_unitCorners :
    SSet.mapπ₀ (mapSpace.postcomp (Local.part Local.pairCorner).toDiagram φ) ⁻¹' unitCorners hY =
      unitCorners hX := by
  obtain ⟨g, hg⟩ := exists_leftInverse_mapπ₀_postcomp hF hφ
  refine Set.ext fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨o, ho, hu⟩
    refine ⟨(mapSpace.postcomp _ g).app (op ⦋0⦌) o, ?_, hu.postcomp g hX⟩
    rw [← SSet.mapπ₀_mk, ho, hg]
  · rintro ⟨o, rfl, hu⟩
    exact ⟨_, (SSet.mapπ₀_mk _ o).symm, hu.postcomp φ hY⟩

end Invariance

/-! ### The classes of the truncation -/

section Target

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C)

variable (C) in
/-- The comparison of the two models, read in the last two directions. -/
abbrev lastTwoComparison : lastTwo j ⋙ Slices.appendLast (j + 2) ⋙ Local.model C ⟶
    lastTwo j ⋙ Local.model (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1) :=
  Functor.whiskerLeft (lastTwo j)
    (Canon.InjectiveReplacement.reindex (Slices.appendLast (j + 2)) (Functor.uncurry.obj C))

/-- Unit components of equal readings correspond. -/
theorem mapπ₀_eqToHom_preimage (s : LowerSet (Local.Face 1 Local.pairIndex))
    (P : ∀ X : Local.Diagram 2, IsSymmetricMonoidalComplete (Functor.curry.obj X) →
      Set (SSet.π₀ (mapSpace (Local.part s).toDiagram X)))
    {X X' : Local.Diagram 2} (e : X = X') (hX : IsSymmetricMonoidalComplete (Functor.curry.obj X))
    (hX' : IsSymmetricMonoidalComplete (Functor.curry.obj X')) :
    SSet.mapπ₀ (eqToHom (congrArg (mapSpace (Local.part s).toDiagram) e)) ⁻¹' P X' hX' =
      P X hX := by
  subst e
  refine Set.ext fun c ↦ ?_
  rw [eqToHom_refl, Set.mem_preimage, SSet.mapπ₀_id_apply]

/-- A family of unit components kept and reflected by levelwise weak equivalences is read in the
truncation as in the target. -/
theorem truncationReading_preimage (s : LowerSet (Local.Face 1 Local.pairIndex))
    (P : ∀ X : Local.Diagram 2, IsSymmetricMonoidalComplete (Functor.curry.obj X) →
      Set (SSet.π₀ (mapSpace (Local.part s).toDiagram X)))
    (hP : ∀ {X Y : Local.Diagram 2} (φ : X ⟶ Y)
      (hX : IsSymmetricMonoidalComplete (Functor.curry.obj X))
      (hY : IsSymmetricMonoidalComplete (Functor.curry.obj Y)),
      Canon.IsInjectivelyFibrant X → Canon.IsLevelwiseWeakEquivalence φ →
        SSet.mapπ₀ (mapSpace.postcomp _ φ) ⁻¹' P Y hY = P X hX)
    (hC : IsSymmetricMonoidalComplete C) :
    SSet.mapπ₀ (Slices.truncationReading C (cubePart j s)) ⁻¹'
        (SSet.mapπ₀ (readPart j s _) ⁻¹' P _ (isSymmetricMonoidalComplete_lastTwo_model
          (Slices.isSymmetricMonoidalComplete_truncation hC))) =
      SSet.mapπ₀ (readTruncated j s (Local.model C)) ⁻¹'
        P _ (isSymmetricMonoidalComplete_truncatedTwo_model hC) := by
  have e : lastTwo j ⋙ Slices.appendLast (j + 2) ⋙ Local.model C =
      truncatedTwo j (Local.model C) :=
    congrArg (· ⋙ Local.model C) (lastTwo_comp_appendLast j)
  have hF : Canon.IsInjectivelyFibrant
      (lastTwo j ⋙ Slices.appendLast (j + 2) ⋙ Local.model C) :=
    e ▸ isInjectivelyFibrant_truncatedTwo
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
  have hX : IsSymmetricMonoidalComplete
      (Functor.curry.obj (lastTwo j ⋙ Slices.appendLast (j + 2) ⋙ Local.model C)) :=
    e.symm ▸ isSymmetricMonoidalComplete_truncatedTwo_model hC
  have h := hP (lastTwoComparison C) hX (isSymmetricMonoidalComplete_lastTwo_model
    (Slices.isSymmetricMonoidalComplete_truncation hC)) hF fun d ↦
      Bridge.isLevelwiseWeakEquivalence_reindex (Slices.appendLast (j + 2))
        (Functor.uncurry.obj C) ((lastTwo j).obj d)
  refine Set.ext fun c ↦ ?_
  rw [← mapπ₀_eqToHom_preimage s P e hX (isSymmetricMonoidalComplete_truncatedTwo_model hC)] at h
  have hc := Set.ext_iff.1 h
  simp only [Set.mem_preimage] at hc ⊢
  rw [← SSet.mapπ₀_comp_apply, Slices.truncationReading, Category.assoc]
  erw [cubeTwoMaps_postcomp]
  rw [SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, hc]
  change _ ↔ SSet.mapπ₀ (_ ≫ _ ≫ _) c ∈ _
  rw [SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]
  rfl

/-- **The universal caps of the truncation** are the maps with a universal cap when read in the
first two of the last three directions of the target. -/
theorem truncationReading_preimage_capClasses :
    SSet.mapπ₀ (Slices.truncationReading C (cubePart j Local.pairCorner)) ⁻¹'
        capClasses (Slices.isSymmetricMonoidalComplete_truncation hC) =
      SSet.mapπ₀ (readTruncated j Local.pairCorner (Local.model C)) ⁻¹'
        unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC) :=
  truncationReading_preimage Local.pairCorner (fun _ hX ↦ unitCorners hX)
    (fun φ hX hY hF hφ ↦ mapπ₀_preimage_unitCorners φ hX hY hF hφ) hC

end Target

end CobordismGeneral.Values
