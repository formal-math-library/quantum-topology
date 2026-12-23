import Canon.LanglandsStatement.SpectralLocalisation
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.QCohTwoSheaves
import Canon.Lemmas.FurtherTheory.RestrictionOnPointCurve
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystem
import Canon.Lemmas.LanglandsStatement.RestrictionFamilyAdjoint
import Canon.Lemmas.LanglandsStatement.RestrictionFamilyFibre
import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.LanglandsStatement.SpreadOfPoint
import Canon.Lemmas.LanglandsStatement.SystemValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.RestrictedValues

/-!
# Tests of the maps of families behind spectral localisation

* `ev^*` and `pr^*` pull back along restriction and projection on the terms of each `I`, and lie
  over `I`; on every term `ev^*` is symmetric monoidal (`evaluationPullback_isSymMonFunctor`);
* over surjections too they pull back, and they carry Cartesian edges to Cartesian edges
  (`evaluationPullback_isCartesianEdge`, `forgetPullback_isCartesianEdge`);
* a sheaf of `W` read at the `i`-th point goes under `ev^*` to the pullback by the value of the
  universal local system at that point (`evaluationPullback_entryValue`), at a local system `g` to
  the pullback along `x ↦ g x_i` (`evaluationPullback_atSystem`);
* at a local system `g` the map `pr^*` gives the fibre of a sheaf at `g`, whatever the tuple
  (`forgetPullback_atSystem`);
* over distinct rational points `x` of a curve `W_{X^I}` is the power of `W`, and `ev^*` is pullback
  along `L ↦ (L(x_i))` (`evaluationPullback_distinctPoints`);
* a tuple with repetitions has one copy for each distinct point: over a field its incidence is the
  set of its entries (`incidence_field`), `W_{X^κ}` is the base change of `W_{X^ι}`
  (`evaluationPullback_repeated`), and equal entries have equal values (`repeated_entries`);
* both maps restrict those over the Ran space (`evaluationPullback_ranSpace`,
  `forgetPullback_ranSpace`); left adjoints of the single pullbacks `pr^*` give one relative to the
  base (`forgetPullback_hasRelativeLeftAdjoint`), and a rational point gives `pr^*` a retraction;
* with a rational point of `X` and a point of `W` neither map is constant
  (`pullbacks_not_constant`), so for every smooth projective curve, as the projective line, and
  `pt/G`; on `Spec k` the map `ev^*` is an isomorphism.
-/

namespace LanglandsStatement.SpectralLocalisationSanity

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory SSet LanglandsSpectral

noncomputable section

open FurtherTheory (groundScheme)
open SatakeTheory.Tori (entrySection_incidencePoint_proj entryValue tautologicalValue
  restrictToTuple_entryValue spreadDiagonal_entryValue rationalTuple withRationalTuple)

/-- The inclusion of a value into the family. -/
abbrev fibreInclusion (D : SurjectionIndex.{u} ⥤ SSet.{u + 1}) (I : SurjectionIndex.{u}) :
    D.obj I ⟶ restrictionFamily D :=
  opValueIncl D I

/-- The member over `I` of a constant family. -/
abbrev constantInclusion (C : SSet.{u + 1}) (I : SurjectionIndex.{u}) :
    C ⟶ C ⊗ surjectionBase.{u} :=
  lift (𝟙 _) (SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ I)))

/-- Pullback of sheaves, as a map of quasicategories. -/
abbrev sheafPullback {k : Type u} [CommRing k] [Algebra ℚ k] {Y Z : Prestack k} (f : Y ⟶ Z) :
    (⟨Prestack.QCoh Z, Prestack.quasicategory_qcoh Z⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨Prestack.QCoh Y, Prestack.quasicategory_qcoh Y⟩ :=
  ObjectProperty.homMk (Prestack.underlyingPullback f)

/-- A map with a left adjoint. -/
def IsRightAdjoint {C D : SSet.QCat.{u + 1}} (G : C ⟶ D) : Prop :=
  ∃ F : D ⟶ C, Nonempty (InfinityCat.Adjunction F G)

/-- A map over a base with a left adjoint relative to it. -/
def HasRelativeLeftAdjoint {B C D : SSet.{u + 1}} (p : D ⟶ B) (q : C ⟶ B) (G : C ⟶ D) : Prop :=
  ∃ (_ : C.Quasicategory) (_ : D.Quasicategory)
    (P : (⟨D, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ ⟨C, inferInstance⟩),
    IsRelativeLeftAdjoint p q (ObjectProperty.homMk G) P

/-- A map with two values. -/
def IsNonconstant {A B : SSet.{u + 1}} (f : A ⟶ B) : Prop :=
  ∃ s t : A _⦋0⦌, f.app _ s ≠ f.app _ t

/-- A map that restricts to one with two values is not constant. -/
theorem IsNonconstant.of_comp_eq {A B B' C : SSet.{u + 1}} {a : A ⟶ B} {f : B ⟶ C} {b : A ⟶ B'}
    {j : B' ⟶ C} (hj : Mono j) (h : a ≫ f = b ≫ j) (hb : IsNonconstant b) : IsNonconstant f := by
  obtain ⟨s, t, hst⟩ := hb
  refine ⟨a.app _ s, a.app _ t, fun e => hst ((mono_iff_injective (j.app (op ⦋0⦌))).1
    inferInstance ?_)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) s).symm.trans
    (e.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) t))

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

/-- On the fibre over `I`, `ev^*` is pullback along restriction to the tuple. -/
theorem fibre_evaluationPullback (I : SurjectionIndex.{u}) :
    fibreInclusion (spreadSheaves X W) I ≫ evaluationPullback X W =
      Prestack.underlyingPullback (restrictToTuple X W (ULift.down I).carrier) ≫
        fibreInclusion (sheavesWithTuples X W) I :=
  opValueIncl_restrictionFamilyMap I (evaluationTransformation X W)

/-- On the fibre over `I`, `pr^*` is pullback along forgetting the tuple. -/
theorem fibre_forgetPullback (I : SurjectionIndex.{u}) :
    constantInclusion _ I ≫ forgetPullback X W =
      Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier) ≫
        fibreInclusion (sheavesWithTuples X W) I :=
  lift_restrictionFamilyCone I (forgetConeTransformation X W)

section Edges

variable {D : SurjectionIndex.{u} ⥤ SSet.{u + 1}} {n : ℕ}

/-- The set at which the surjections below a simplex of the family end. -/
abbrev lastSet (s : (restrictionFamily D) _⦋n⦌) : SurjectionIndex.{u} :=
  (opObjEquiv s : Export.RelativeNerveSimplex (D ⋙ opFunctor) ⦋n⦌).chain.obj (Fin.last n)

/-- The simplex over that set between the restrictions of the vertices. -/
abbrev lastSimplex (s : (restrictionFamily D) _⦋n⦌) : (D.obj (lastSet s)) _⦋n⦌ :=
  opObjEquiv ((opObjEquiv s : Export.RelativeNerveSimplex (D ⋙ opFunctor) ⦋n⦌).family ⦋n⦌ (𝟙 _))

/-- On the simplices over surjections `ev^*` is the pullback over the last set. -/
theorem evaluationPullback_lastSimplex (s : (restrictionFamily (spreadSheaves X W)) _⦋n⦌) :
    lastSimplex ((evaluationPullback X W).app _ s) =
      (Prestack.underlyingPullback (restrictToTuple X W (ULift.down (lastSet s)).carrier)).app _
        (lastSimplex s) :=
  rfl

/-- `ev^*` carries Cartesian edges, the restrictions to diagonals, to Cartesian edges. -/
theorem evaluationPullback_isCartesianEdge {e : (restrictionFamily (spreadSheaves X W)) _⦋1⦌}
    (he : SSet.IsCartesianEdge (restrictionFamily.proj (spreadSheaves X W)) e) :
    SSet.IsCartesianEdge (restrictionFamily.proj (sheavesWithTuples X W))
      ((evaluationPullback X W).app _ e) :=
  isCartesianEdge_restrictionFamilyMap (fun _ => Prestack.quasicategory_qcoh _)
    (fun _ => Prestack.quasicategory_qcoh _) _ he

/-- On the simplices over surjections `pr^*` is the pullback over the last set. -/
theorem forgetPullback_lastSimplex
    (s : ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}) _⦋n⦌) :
    lastSimplex ((forgetPullback X W).app _ s) =
      (Prestack.underlyingPullback (forgetTuple X W
        (ULift.down (lastSet ((forgetPullback X W).app _ s))).carrier)).app _ s.1 :=
  congrArg opObjEquiv (congrArg ((opFunctor.map (Prestack.underlyingPullback _)).app _)
    ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}).op.map_id_apply _ _))

/-- `pr^*` carries Cartesian edges of the constant family to Cartesian edges. -/
theorem forgetPullback_isCartesianEdge
    {e : ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}) _⦋1⦌}
    (he : SSet.IsCartesianEdge (snd _ surjectionBase.{u}) e) :
    SSet.IsCartesianEdge (restrictionFamily.proj (sheavesWithTuples X W))
      ((forgetPullback X W).app _ e) :=
  isCartesianEdge_restrictionFamilyCone (Prestack.quasicategory_qcoh _)
    (fun _ => Prestack.quasicategory_qcoh _) _ he

end Edges

/-- For `W` the point `ev^*` is an isomorphism of families. -/
theorem isIso_evaluationPullback_point : IsIso (evaluationPullback X (Prestack.point k)) := by
  have (I : SurjectionIndex.{u}) :
      IsIso ((evaluationTransformation X (Prestack.point k)).app I) := by
    have h : IsIso (Prestack.Hom.points (restrictToTuple X (Prestack.point k)
      (ULift.down I).carrier)) := isIso_restrictToTuple_point X _
    have : IsIso ((Over.forget (animatedAlgebras k)).map (restrictToTuple X (Prestack.point k)
      (ULift.down I).carrier).hom) := h
    have := FurtherTheory.isIso_of_hom (restrictToTuple X (Prestack.point k)
      (ULift.down I).carrier) (isIso_of_reflects_iso _ (Over.forget (animatedAlgebras k)))
    exact FurtherTheory.isIso_underlyingPullback _
  have := NatIso.isIso_of_isIso_app (evaluationTransformation X (Prestack.point k))
  exact FurtherTheory.isIso_restrictionFamilyMap _

section Entries

/-- On the term of `I` the map `ev^*` takes a sheaf of `W` read at the `i`-th point to its pullback
along the value of the universal local system at that point. -/
theorem evaluationPullback_entryValue (I : SurjectionIndex.{u}) (i : (ULift.down I).carrier) :
    Prestack.underlyingPullback (entryValue X W i) ≫
        fibreInclusion (spreadSheaves X W) I ≫ evaluationPullback X W =
      Prestack.underlyingPullback (tautologicalValue X W i) ≫
        fibreInclusion (sheavesWithTuples X W) I := by
  refine (congrArg (_ ≫ ·) (fibre_evaluationPullback X W I)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (underlyingPullback_comp _ _).symm.trans
    (congrArg Prestack.underlyingPullback (restrictToTuple_entryValue X W i))

omit [Algebra ℚ k] in
/-- The constant local system at a point of `W` has that point as its value at every entry. -/
theorem exists_constant_tautologicalValue (ι : Type u) :
    ∃ c : pullback W.proj (tuplesDeRham X ι).proj ⟶ (localSystemsWithTuples X W ι).points,
      ∀ i : ι, c ≫ Prestack.Hom.points (tautologicalValue X W i) = pullback.fst _ _ := by
  obtain ⟨τ, hτ⟩ := mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj W.obj W.property
  refine ⟨pullback.lift (f := (localSystems X W).proj) (g := (tuplesDeRham X ι).proj)
    (pullback.fst _ _ ≫ τ.left) (pullback.snd _ _) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Over.w τ)).trans pullback.condition)), fun i => ?_⟩
  have hi : pullback.fst W.proj (tuplesDeRham X ι).proj ≫ W.proj =
      (pullback.snd _ _ ≫ entrySection X i ≫ (incidencePoint X ι).left) ≫
        (schemeDeRham X).obj.hom :=
    pullback.condition.trans ((congrArg (_ ≫ ·) (entrySection_incidencePoint_proj X i).symm).trans
      (Category.assoc _ _ _).symm)
  let l := pullback.lift (f := W.obj.hom) (g := (schemeDeRham X).obj.hom) (pullback.fst _ _)
    (pullback.snd _ _ ≫ entrySection X i ≫ (incidencePoint X ι).left) hi
  refine Eq.trans ?_ (((congrArg (l ≫ ·) hτ).trans (pullback.lift_fst _ _ _)))
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))).trans (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ τ.left) (pullback.lift_fst _ _ _)))))).symm
  · exact (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _)))))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _))).symm

/-- On a tuple with repetitions two labels of one point give one value: restricted along `f` the
sheaves read at `i` and `j` agree when `f i = f j`. -/
theorem repeated_entries {I J : SurjectionIndex.{u}} (f : I ⟶ J) (i j : (ULift.down I).carrier)
    (h : (ULift.down f).toFun i = (ULift.down f).toFun j) :
    Prestack.underlyingPullback (entryValue X W i) ≫ (spreadSheaves X W).map f =
      Prestack.underlyingPullback (entryValue X W j) ≫ (spreadSheaves X W).map f := by
  refine ((underlyingPullback_comp _ _).symm.trans
    (Eq.trans (congrArg Prestack.underlyingPullback ?_) (underlyingPullback_comp _ _)))
  exact (spreadDiagonal_entryValue X W _ i).trans
    ((congrArg (entryValue X W) h).trans (spreadDiagonal_entryValue X W _ j).symm)

end Entries

section LocalSystem

variable {W}

omit [Algebra ℚ k] in
/-- The `i`-th point of a tuple. -/
def entryPoint {ι : Type u} (i : ι) : tuplesDeRham X ι ⟶ schemeDeRham X :=
  ObjectProperty.homMk (Over.homMk (entrySection X i ≫ (incidencePoint X ι).left)
    (entrySection_incidencePoint_proj X i))

variable {X}

omit [Algebra ℚ k] in
/-- At a local system `g` the value at the `i`-th point `x_i` is `g x_i`. -/
theorem atSystem_tautologicalValue (g : schemeDeRham X ⟶ W) {ι : Type u} (i : ι) :
    atSystem g ι ≫ tautologicalValue X W i = entryPoint X i ≫ g :=
  (congrArg (atSystem g ι ≫ ·) (restrictToTuple_entryValue X W i)).symm.trans
    (atSystem_comap_entryValue g rfl)

/-- **At a local system** `g : X_dR ⟶ W` the map `ev^*` takes a sheaf of `W` read at the `i`-th
point `x_i` of a tuple to its pullback along `x ↦ g x_i`. -/
theorem evaluationPullback_atSystem (I : SurjectionIndex.{u}) :
    ∃ e : (Prestack.QCoh (spreadPrestack X W (ULift.down I).carrier) : SSet.{u + 1}) ⟶
        Prestack.QCoh (localSystemsWithTuples X W (ULift.down I).carrier),
      fibreInclusion (spreadSheaves X W) I ≫ evaluationPullback X W =
        e ≫ fibreInclusion (sheavesWithTuples X W) I ∧
      ∀ (g : schemeDeRham X ⟶ W) (i : (ULift.down I).carrier),
        Prestack.underlyingPullback (entryValue X W i) ≫ e ≫
            Prestack.underlyingPullback (atSystem g _) =
          Prestack.underlyingPullback g ≫ Prestack.underlyingPullback (entryPoint X i) := by
  refine ⟨_, fibre_evaluationPullback X W I, fun g i => ?_⟩
  rw [← underlyingPullback_comp, ← underlyingPullback_comp, ← underlyingPullback_comp]
  refine congrArg Prestack.underlyingPullback (Eq.trans ?_ (atSystem_tautologicalValue g i))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (restrictToTuple_entryValue X W i))

/-- **At a local system** `g : X_dR ⟶ W` the image of a sheaf under `pr^*` does not depend on the
tuple: it is the fibre of the sheaf at `g`. -/
theorem forgetPullback_atSystem (I : SurjectionIndex.{u}) :
    ∃ e : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⟶
        Prestack.QCoh (localSystemsWithTuples X W (ULift.down I).carrier),
      constantInclusion _ I ≫ forgetPullback X W = e ≫ fibreInclusion (sheavesWithTuples X W) I ∧
      ∀ g : schemeDeRham X ⟶ W, e ≫ Prestack.underlyingPullback (atSystem g _) =
        Prestack.underlyingPullback (pointOfSystem g) ≫
          Prestack.underlyingPullback (Prestack.toPoint (tuplesDeRham X _)) := by
  refine ⟨_, fibre_forgetPullback X W I, fun g => ?_⟩
  rw [← underlyingPullback_comp, ← underlyingPullback_comp, atSystem_forgetTuple]

end LocalSystem

section DistinctPoints

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}

/-- The value of a local system at a rational point. -/
abbrev valueAt (W : Prestack k) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    localSystems X W ⟶ W :=
  SatakeTheory.CoarseFunctor.evaluationAt (ObjectProperty.homMk (LanglandsTheory.deRhamSection x)) W

/-- The fibre of `W_{X^ι}` over a tuple of rational points. -/
def fibreAt (W : Prestack k) (x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) : Prestack k :=
  ⟨Over.mk (pullback.snd (Prestack.Hom.points (spreadProj X W ι))
      (Prestack.Hom.points (rationalTuple x)) ≫ (Prestack.point k).proj),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
        (mappingFibration.leftFibrations_hom (S := (tuplesDeRham X ι).points)
          (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property)))
      (Prestack.point k).property⟩

/-- The inclusion of the fibre. -/
def fibreAtInclusion (W : Prestack k) (x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) :
    fibreAt W x ⟶ spreadPrestack X W ι :=
  ObjectProperty.homMk (Over.homMk (pullback.fst _ _)
    ((congrArg (pullback.fst _ _ ≫ ·) (Prestack.Hom.points_proj (spreadProj X W ι)).symm).trans
      ((pullback.condition_assoc _).trans (congrArg (pullback.snd _ _ ≫ ·)
        (Prestack.Hom.points_proj (rationalTuple x))))))

/-- **Over distinct points**: let `x` be distinct rational points, labelled by `I`, of a curve or
any separated scheme.  The sheaves on the fibre of `W_{X^I}` over `x` are those on the power
`B = W^I` of the derived stack `W`, and there `ev^*` is pullback along `L ↦ (L(x_i))`. -/
theorem evaluationPullback_distinctPoints [CharZero k] [IsSeparated X.hom] {W B : Prestack k}
    (hW : IsDerivedStack W.obj) (I : SurjectionIndex.{u})
    {p : (ULift.down I).carrier → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    {x : (ULift.down I).carrier → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    (hx : Function.Injective x) :
    ∃ (e : (Prestack.QCoh (spreadPrestack X W _) : SSet.{u + 1}) ⟶
          Prestack.QCoh (localSystemsWithTuples X W _))
        (s : (Prestack.QCoh B : SSet.{u + 1}) ⟶ Prestack.QCoh (fibreAt W x))
        (r : (Prestack.QCoh (fibreAt W x) : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X W)),
      fibreInclusion (spreadSheaves X W) I ≫ evaluationPullback X W =
          e ≫ fibreInclusion (sheavesWithTuples X W) I ∧
        e ≫ Prestack.underlyingPullback (withRationalTuple W x) =
          Prestack.underlyingPullback (fibreAtInclusion W x) ≫ r ∧
        InfinityCat.IsEquivalence s ∧
          s ≫ r = Prestack.underlyingPullback (hB.lift (Fan.mk _ fun i => valueAt W (x i))) := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have sq : IsPullback (Prestack.Hom.points (fibreAtInclusion W x))
      (Prestack.Hom.points (Prestack.toPoint (fibreAt W x)))
      (Prestack.Hom.points (spreadProj X W _)) (Prestack.Hom.points (rationalTuple x)) :=
    (congrArg (IsPullback _ · _ _) (show Prestack.Hom.points (Prestack.toPoint (fibreAt W x)) =
      pullback.snd _ _ from Category.comp_id _)).mpr (IsPullback.of_hasPullback _ _)
  obtain ⟨r, h₁, h₂⟩ := SatakeTheory.Tori.exists_restrictToRationalFibre W x hB sq
  refine ⟨_, Prestack.underlyingPullback (hB.lift (Fan.mk _ fun i => fibreAtInclusion W x ≫
    entryValue X W i)), Prestack.underlyingPullback r, fibre_evaluationPullback X W I, ?_, ?_, ?_⟩
  · exact (underlyingPullback_comp _ _).symm.trans
      ((congrArg Prestack.underlyingPullback h₁.symm).trans (underlyingPullback_comp _ _))
  · exact Prestack.isEquivalence_underlying_pullback_of_fibrewise _
      (SatakeTheory.Tori.isPointwiseEquivalence_rationalFibre hW hB hx sq)
  · exact (underlyingPullback_comp _ _).symm.trans (congrArg Prestack.underlyingPullback h₂)

/-- Over the tuple `x` the map `ev^*` is `t`: the sheaves on the fibre of `W_{X^I}` over `x` are
those on `B`, and there it is the map `t` to the sheaves on the stack of local systems. -/
def IsEvaluationAt [CharZero k] {W B : Prestack k} (I : SurjectionIndex.{u})
    (x : (ULift.down I).carrier → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (t : (Prestack.QCoh B : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X W)) : Prop :=
  ∃ (e : (Prestack.QCoh (spreadPrestack X W _) : SSet.{u + 1}) ⟶
        Prestack.QCoh (localSystemsWithTuples X W _))
      (s : (Prestack.QCoh B : SSet.{u + 1}) ⟶ Prestack.QCoh (fibreAt W x))
      (r : (Prestack.QCoh (fibreAt W x) : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X W)),
    fibreInclusion (spreadSheaves X W) I ≫ evaluationPullback X W =
        e ≫ fibreInclusion (sheavesWithTuples X W) I ∧
      e ≫ Prestack.underlyingPullback (withRationalTuple W x) =
        Prestack.underlyingPullback (fibreAtInclusion W x) ≫ r ∧
      InfinityCat.IsEquivalence s ∧ s ≫ r = t

/-- So over distinct points `x` the map `ev^*` is pullback along `L ↦ (L(x_i))`. -/
theorem isEvaluationAt_distinctPoints [CharZero k] [IsSeparated X.hom] {W B : Prestack k}
    (hW : IsDerivedStack W.obj) (I : SurjectionIndex.{u})
    {p : (ULift.down I).carrier → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    {x : (ULift.down I).carrier → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    (hx : Function.Injective x) :
    IsEvaluationAt I x
      (Prestack.underlyingPullback (hB.lift (Fan.mk _ fun i => valueAt W (x i)))) :=
  evaluationPullback_distinctPoints hW I hB hx

end DistinctPoints

section CurvePoints

variable {X W}

/-- With a rational point of `X` and a point of `W`, neither `ev^*` nor `pr^*` is constant over
any finite set. -/
theorem pullbacks_not_constant (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (w : W.points _⦋0⦌)
    (hw : W.proj.app _ w = (toAnimated k).app _ (algebraVertex (groundSemifree k)))
    (I : SurjectionIndex.{u}) :
    IsNonconstant (fibreInclusion _ I ≫ evaluationPullback X W) ∧
      IsNonconstant (constantInclusion _ I ≫ forgetPullback X W) := by
  obtain ⟨τ, -⟩ := mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj W.obj W.property
  let c : W ⟶ localSystemsWithTuples X W (ULift.down I).carrier :=
    Prestack.prod.lift (ObjectProperty.homMk τ) (Prestack.toPoint W ≫ rationalTuple fun _ => s)
  have hc := Prestack.exists_two_sheaves _
    ((Prestack.dgPointsMap c).app _ ⟨(w, algebraVertex (groundSemifree k)), hw⟩) rfl
  have h {Z : Prestack k} (m : localSystemsWithTuples X W (ULift.down I).carrier ⟶ Z)
      {f : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ restrictionFamily (sheavesWithTuples X W)}
      (hf : f = Prestack.underlyingPullback m ≫ fibreInclusion (sheavesWithTuples X W) I) :
      IsNonconstant f := by
    refine .of_comp_eq (a := Prestack.underlyingPullback (Prestack.toPoint Z)) (mono_opValueIncl I)
      ((congrArg (_ ≫ ·) hf).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((underlyingPullback_comp _ _).symm.trans (congrArg Prestack.underlyingPullback ?_))))) hc
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Prestack.Hom.points_proj m))
  exact ⟨h _ (fibre_evaluationPullback X W I), h _ (fibre_forgetPullback X W I)⟩

/-- With a rational point `pr^*` has a retraction at each finite set: pullback along the section
that adjoins the constant tuple. -/
theorem forgetPullback_retraction (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (I : SurjectionIndex.{u}) :
    ∃ σ : localSystems X W ⟶ localSystemsWithTuples X W (ULift.down I).carrier,
      constantInclusion _ I ≫ forgetPullback X W =
          Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier) ≫
            fibreInclusion (sheavesWithTuples X W) I ∧
        Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier) ≫
          Prestack.underlyingPullback σ = 𝟙 _ := by
  let σ : localSystems X W ⟶ localSystemsWithTuples X W (ULift.down I).carrier :=
    Prestack.prod.lift (𝟙 _) (Prestack.toPoint _ ≫ rationalTuple fun _ => s)
  refine ⟨σ, fibre_forgetPullback X W I, (underlyingPullback_comp _ _).symm.trans ?_⟩
  rw [show σ ≫ forgetTuple X W (ULift.down I).carrier = 𝟙 _ from
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))]
  exact underlyingPullback_id _

end CurvePoints

section Curves

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (H : Type u) [CommRing H]
  [HopfAlgebra k H]

/-- For a smooth projective curve over an algebraically closed field and any `pt/G`, neither
pullback is constant over any finite set. -/
theorem pullbacks_not_constant_classifyingStack (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj)
    (I : SurjectionIndex.{u}) :
    IsNonconstant (fibreInclusion _ I ≫ evaluationPullback X BG) ∧
      IsNonconstant (constantInclusion _ I ≫ forgetPullback X BG) := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := X.left) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  obtain ⟨e⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
  have hw : BG.proj.app (op ⦋0⦌) (η.left.app _ (trivialTorsor k H)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  obtain ⟨d, -, hd⟩ := InfinityCat.exists_edge_from BG.property (η.left.app _ (trivialTorsor k H))
    e.edge (e.src_eq.trans hw.symm)
  exact pullbacks_not_constant
    (Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx))
    (BG.points.δ 0 d)
    ((NatTrans.naturality_apply BG.proj (SimplexCategory.δ (0 : Fin 2)).op d).trans
      ((congrArg _ hd).trans e.tgt_eq)) I

/-- The case of the source: on the projective line, with `pt/G` for any `G`, neither pullback is
constant. -/
theorem exists_projectiveLine_not_constant (I : SurjectionIndex.{u}) :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η ∧
      IsNonconstant (fibreInclusion _ I ≫ evaluationPullback (projectiveLine k) BG) ∧
        IsNonconstant (constantInclusion _ I ≫ forgetPullback (projectiveLine k) BG) := by
  obtain ⟨Z, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  exact ⟨⟨Z, hη.1⟩, η, hη, pullbacks_not_constant_classifyingStack k H _ _ η I⟩

end Curves

section Squares

omit [Algebra ℚ k] in
/-- Over a field the incidence of a tuple is the set of its entries, however often each occurs. -/
theorem incidence_field (K : Type u) [Field K] [Algebra k K] (ι : Type u)
    (x : ι → (unop (specOver.obj (CommAlgCat.of k K)) ⟶ X))
    (y : unop (specOver.obj (CommAlgCat.of k K)) ⟶ X) :
    (∃ p : (incidenceFunctor X ι).obj (CommAlgCat.of k K), p.down.1 = (x, y)) ↔
      y ∈ Set.range x := by
  constructor
  · rintro ⟨⟨⟨_, h⟩⟩, rfl⟩
    obtain ⟨i, hi⟩ := h (default : Spec (CommRingCat.of K))
    have : IsClosedImmersion ((Spec (CommRingCat.of K)).fromSpecResidueField default) :=
      .of_isPreimmersion _ (isClosed_discrete _)
    have : Surjective ((Spec (CommRingCat.of K)).fromSpecResidueField default) :=
      ⟨fun t => ⟨default, Subsingleton.elim _ _⟩⟩
    have : IsIso ((Spec (CommRingCat.of K)).fromSpecResidueField default) :=
      isIso_of_isClosedImmersion_of_surjective _
    refine ⟨i, Over.OverMorphism.ext ((cancel_epi
      ((Spec (CommRingCat.of K)).fromSpecResidueField default)).1 ?_)⟩
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans hi.symm :)
  · rintro ⟨i, rfl⟩
    exact ⟨ULift.up ⟨(x, x i), fun _ => ⟨i, rfl⟩⟩, rfl⟩

/-- Over a tuple with repetitions nothing is added: along a surjection of labels `W_{X^κ}` is the
base change of `W_{X^ι}`, restriction to tuples and the diagonals form a pullback square, and
`ev^*` commutes with the restrictions to diagonals. -/
theorem evaluationPullback_repeated {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    IsPullback (spreadDiagonal X W (ULift.down f).toFun).hom.left
        (spreadProj X W (ULift.down J).carrier).hom.left
        (spreadProj X W (ULift.down I).carrier).hom.left
        (tuplesDiagonal X (ULift.down f).toFun).hom.left ∧
      IsPullback (tupleChange X W (ULift.down f).toFun).hom.left
        (restrictToTuple X W (ULift.down J).carrier).hom.left
        (restrictToTuple X W (ULift.down I).carrier).hom.left
        (spreadDiagonal X W (ULift.down f).toFun).hom.left ∧
      (spreadSheaves X W).map f ≫ fibreInclusion (spreadSheaves X W) J ≫ evaluationPullback X W =
        Prestack.underlyingPullback (restrictToTuple X W (ULift.down I).carrier) ≫
          (sheavesWithTuples X W).map f ≫ fibreInclusion (sheavesWithTuples X W) J := by
  refine ⟨isPullback_spreadDiagonal X W (ULift.down f).surjective,
    isPullback_restrictToTuple X W (ULift.down f).surjective, ?_⟩
  refine (congrArg (_ ≫ ·) (fibre_evaluationPullback X W J)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((evaluationTransformation X W).naturality f)).trans (Category.assoc _ _ _))

/-- In particular `ev^*` commutes with the restrictions to diagonals. -/
theorem evaluationPullback_diagonal {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    (spreadSheaves X W).map f ≫ fibreInclusion (spreadSheaves X W) J ≫ evaluationPullback X W =
      Prestack.underlyingPullback (restrictToTuple X W (ULift.down I).carrier) ≫
        (sheavesWithTuples X W).map f ≫ fibreInclusion (sheavesWithTuples X W) J :=
  (evaluationPullback_repeated X W f).2.2

/-- Along the diagonals `pr^*` at one finite set gives `pr^*` at the other. -/
theorem forgetPullback_restrict {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier) ≫
        (sheavesWithTuples X W).map f ≫ fibreInclusion (sheavesWithTuples X W) J =
      constantInclusion _ J ≫ forgetPullback X W := by
  refine Eq.trans ?_ (fibre_forgetPullback X W J).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (((forgetConeTransformation X W).naturality f).symm.trans (Category.id_comp _)))

/-- A sheaf from the point has the same image by `ev^*` and by `pr^*`. -/
theorem evaluationPullback_eq_forgetPullback_of_point (I : SurjectionIndex.{u}) :
    Prestack.underlyingPullback (Prestack.toPoint (spreadPrestack X W (ULift.down I).carrier)) ≫
        fibreInclusion (spreadSheaves X W) I ≫ evaluationPullback X W =
      Prestack.underlyingPullback (Prestack.toPoint (localSystems X W)) ≫
        constantInclusion _ I ≫ forgetPullback X W := by
  refine (congrArg (_ ≫ ·) (fibre_evaluationPullback X W I)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (fibre_forgetPullback X W I)).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ((underlyingPullback_comp _ _).symm.trans
    (Eq.trans ?_ (underlyingPullback_comp _ _)))
  exact congrArg Prestack.underlyingPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Prestack.Hom.points_proj (restrictToTuple X W _)).trans
      (Prestack.Hom.points_proj (forgetTuple X W _)).symm)))

end Squares

section Ran

/-- On the term of `I` the map `ev^*` restricts the source's pullback along
`ev : Maps(X_dR, W) × Ran X ⟶ W_Ran`. -/
theorem evaluationPullback_ranSpace (I : SurjectionIndex.{u}) :
    Prestack.underlyingPullback (spreadRange X W (ULift.down I).carrier) ≫
        fibreInclusion (spreadSheaves X W) I ≫ evaluationPullback X W =
      Prestack.underlyingPullback (ranEvaluation X W) ≫
        Prestack.underlyingPullback (withTuplesRange X W (ULift.down I).carrier) ≫
          fibreInclusion (sheavesWithTuples X W) I := by
  refine (congrArg (_ ≫ ·) (fibre_evaluationPullback X W I)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ _) ((underlyingPullback_comp _ _).symm.trans
    ((congrArg Prestack.underlyingPullback (restrictToTuple_spreadRange X W _)).trans
      (underlyingPullback_comp _ _)))

/-- On the term of `I` the map `pr^*` restricts the source's pullback along the projection from
`Maps(X_dR, W) × Ran X`. -/
theorem forgetPullback_ranSpace (I : SurjectionIndex.{u}) :
    constantInclusion _ I ≫ forgetPullback X W =
      Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W) (Prestack.ranSpace X)) ≫
        Prestack.underlyingPullback (withTuplesRange X W (ULift.down I).carrier) ≫
          fibreInclusion (sheavesWithTuples X W) I := by
  refine (fibre_forgetPullback X W I).trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  exact (congrArg Prestack.underlyingPullback (withTuplesRange_fst X W _).symm).trans
    (underlyingPullback_comp _ _)

/-- On every term `ev^*` is a symmetric monoidal functor, read on single sheaves. -/
theorem evaluationPullback_isSymMonFunctor (I : SurjectionIndex.{u}) :
    ∃ (F : (Prestack.QCohTensor (spreadPrestack X W (ULift.down I).carrier) : SSet.{u + 1}) ⟶
          Prestack.QCohTensor (localSystemsWithTuples X W (ULift.down I).carrier))
      (hF : IsSymMonFunctor (Prestack.qcohProj _) (Prestack.qcohProj _) F),
      fibreInclusion (spreadSheaves X W) I ≫ evaluationPullback X W =
        underlyingMap F hF.1 ≫ fibreInclusion (sheavesWithTuples X W) I :=
  have := quasicategory_dgAlgebra k
  ⟨_, Prestack.isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k)
    (restrictToTuple X W _), fibre_evaluationPullback X W I⟩

omit [Algebra ℚ k] in
/-- The fibre of 4.2.2 over tuples with repetitions: on `Spec k`, where all entries of a tuple are
one point, `W_{X^ι}` is equivalent to one copy of `W`, however many labels there are. -/
theorem spreadPrestack_repeated (ι : Type u) [Nonempty ι] :
    ∃ e : W.points ⟶ (spreadPrestack (groundScheme k) W ι).points, InfinityCat.IsEquivalence e :=
  FurtherTheory.exists_isEquivalence_spreadPrestack_groundScheme W ι

/-- On `Spec k` the map `ev^*` is an isomorphism for every target, so for `pt/G`. -/
theorem isIso_evaluationPullback_groundScheme : IsIso (evaluationPullback (groundScheme k) W) :=
  FurtherTheory.isIso_evaluationPullback_groundScheme W

/-- If the pullbacks along the projections from the `Maps(X_dR, W) × (X^I)_dR` have left adjoints,
as for a proper curve, then `pr^*` has one relative to the base. -/
theorem forgetPullback_hasRelativeLeftAdjoint
    (h : ∀ I : SurjectionIndex.{u}, IsRightAdjoint (sheafPullback
      (forgetTuple X W (ULift.down I).carrier))) :
    HasRelativeLeftAdjoint (restrictionFamily.proj (sheavesWithTuples X W)) (snd _ _)
      (forgetPullback X W) :=
  exists_isRelativeLeftAdjoint_forgetPullback _ W (Prestack.quasicategory_qcoh _)
    (fun _ => Prestack.quasicategory_qcoh _) h

/-- On `Spec k` the map `pr^*` has a left adjoint relative to the base. -/
theorem forgetPullback_hasRelativeLeftAdjoint_groundScheme :
    HasRelativeLeftAdjoint (restrictionFamily.proj (sheavesWithTuples (groundScheme k) W))
      (snd _ _) (forgetPullback (groundScheme k) W) := by
  refine forgetPullback_hasRelativeLeftAdjoint _ W fun I => ?_
  have := FurtherTheory.isIso_forgetTuple_groundScheme W (ULift.down I).carrier
  let f := Prestack.underlyingPullback (forgetTuple (groundScheme k) W (ULift.down I).carrier)
  have : IsIso f := FurtherTheory.isIso_underlyingPullback _
  exact ⟨ObjectProperty.homMk (inv f),
    ⟨Adjunction.ofIso _ _ (IsIso.inv_hom_id f) (IsIso.hom_inv_id f)⟩⟩

end Ran

/-- A set with two elements. -/
abbrev pair : SurjectionIndex.{0} := ULift.up ⟨Fin 2⟩

/-- Over a pair `ev^*` stays over that pair: the small diagonal is not the whole base. -/
theorem evaluationPullback_over_pair {k : Type} [CommRing k] [Algebra ℚ k]
    (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    fibreInclusion (spreadSheaves X W) pair ≫ evaluationPullback X W ≫
        restrictionFamily.proj (sheavesWithTuples X W) =
      SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ pair)) :=
  (congrArg (_ ≫ ·) (evaluationPullback_proj X W)).trans (opValueIncl_proj _ _)

/-- Over a pair `pr^*` stays over that pair. -/
theorem forgetPullback_over_pair {k : Type} [CommRing k] [Algebra ℚ k]
    (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    constantInclusion _ pair ≫ forgetPullback X W ≫
        restrictionFamily.proj (sheavesWithTuples X W) =
      SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ pair)) :=
  (congrArg (_ ≫ ·) (forgetPullback_proj X W)).trans (lift_snd _ _)

end

end LanglandsStatement.SpectralLocalisationSanity
