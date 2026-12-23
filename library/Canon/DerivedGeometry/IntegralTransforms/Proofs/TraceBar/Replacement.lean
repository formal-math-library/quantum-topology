import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.Cone
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.SpanDiagram.InsertionTransformation

/-!
# Equivalent ends of the tuples of a bar construction

Maps `A' ⟶ A` and `B' ⟶ B` of stacks over a perfect stack `P` over `S` give a transformation from
the tuples `(A, P, …, P, B)` to the tuples `(A', P, …, P, B')`.  If they are equivalences, the
modules over the sheaves on `S` of these tuples are naturally equivalent.

## Main definitions and results

* `FurtherNotions.TraceBar.tuplesMap`
* `FurtherNotions.TraceBar.areNaturallyEquivalentOver_tuples`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SemiInertOver
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open FurtherNotions.BimoduleTuples IntegralTransform.Surface
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.TraceBar

variable {k : Type u} [CommRing k]

section Fold

variable {S : Prestack k} {A B R A' B' R' : PerfectOver S} {φA : R ⟶ A} {φB : R ⟶ B}
  {φA' : R' ⟶ A'} {φB' : R' ⟶ B'} (a : A' ⟶ A) (b : B' ⟶ B) (c : R' ⟶ R)

/-- Two maps, as a map of pairs. -/
def pairMap : pairTuple A B ⟶ pairTuple A' B' where
  index := some
  map i j h := match i, j, h with
    | 0, 0, _ => a
    | 1, 1, _ => b

variable (ha : c ≫ φA = φA' ≫ a) (hb : c ≫ φB = φB' ≫ b)

include ha hb in
/-- The maps of pairs and of single stacks are a map of folds. -/
theorem foldMap_comp_constant : foldMap φA φB ≫ (PointedTuple.constant 1).map c.op =
    pairMap a b ≫ foldMap φA' φB' := by
  refine Hom.ext' rfl fun i (j : Fin 1) h h' => ?_
  obtain rfl := Subsingleton.elim j 0
  refine (Hom.comp_map (foldMap φA φB) ((PointedTuple.constant 1).map c.op) (j := (0 : Fin 1)) rfl
    rfl h).trans (Eq.trans ?_ (Hom.comp_map (pairMap a b) (foldMap φA' φB') rfl rfl h').symm)
  match i with
  | ⟨0, _⟩ => exact ha
  | ⟨1, _⟩ => exact hb

/-- The map of folds. -/
def foldTransformation :
    ComposableArrows.mk₁ (foldMap φA φB) ⟶ ComposableArrows.mk₁ (foldMap φA' φB') :=
  ComposableArrows.homMk₁ (pairMap a b) ((PointedTuple.constant 1).map c.op)
    (foldMap_comp_constant a b c ha hb)

/-- The maps of folds keep the positions. -/
theorem foldTransformation_index (l : Fin 2) :
    eqToHom (Functor.congr_obj (foldMap_toFinPtd φA φB) l) =
      ((foldTransformation a b c ha hb).app l).index ≫
        eqToHom (Functor.congr_obj (foldMap_toFinPtd φA' φB') l) :=
  match l with
  | ⟨0, _⟩ => (Category.id_comp (𝟙 (FinPtd.of.{u + 2} 2))).symm
  | ⟨1, _⟩ => (Category.id_comp (𝟙 (FinPtd.of.{u + 2} 1))).symm

variable (hS : IsPerfectQC S)

/-- The semi-inert maps out of the positions are compatible. -/
theorem foldArrow_eq (x : SemiInertOver foldChain.{u + 2}) : foldArrow φA φB x =
    ((foldTransformation a b c ha hb).app x.obj.left).index ≫ foldArrow φA' φB' x :=
  (congrArg (· ≫ x.obj.hom) (foldTransformation_index a b c ha hb x.obj.left)).trans
    (Category.assoc _ _ _)

/-- The map of tuples inserted along all semi-inert maps out of the fold. -/
def foldTuplesMap : foldTuples hS φA φB ⟶ foldTuples hS φA' φB' :=
  insertTransformation (isTerminalBasePoint hS)
    (Functor.whiskerLeft (ObjectProperty.ι _ ⋙ Comma.fst foldChain (𝟭 FinPtd.{u + 2}))
      (foldTransformation a b c ha hb))
    (fun x => x.property.eqToHom_comp _) (fun x => x.property.eqToHom_comp _)
    (foldArrow_naturality φA φB) (foldArrow_naturality φA' φB') (foldArrow_eq a b c ha hb)

/-- On the bar construction its maps of entries are in every class of maps with identities that
contains the two given ones. -/
theorem foldTuplesMap_entries (W : MorphismProperty (PerfectOver S)) [W.ContainsIdentities]
    (ha' : W a) (hb' : W b) (X : (DeltaN.{u + 2} 1)ᵒᵖ) (j j')
    (h : ((foldTuplesMap a b c ha hb hS).app (foldBarObj X)).index j = some j') :
    W (((foldTuplesMap a b c ha hb hS).app (foldBarObj X)).map j j' h) := by
  have hW : ∀ (i i' : Fin 2) (h : (pairMap a b).index i = some i'), W ((pairMap a b).map i i' h) :=
    fun i i' h => match i, i', h with
    | 0, 0, _ => ha'
    | 1, 1, _ => hb'
  exact insertTransformation_entries (isTerminalBasePoint hS)
    (Functor.whiskerLeft (ObjectProperty.ι _ ⋙ Comma.fst foldChain (𝟭 FinPtd.{u + 2}))
      (foldTransformation a b c ha hb))
    (fun x => x.property.eqToHom_comp _) (fun x => x.property.eqToHom_comp _)
    (foldArrow_naturality φA φB) (foldArrow_naturality φA' φB') (foldArrow_eq a b c ha hb) W
    (foldBarObj X) (fun i' => ⟨i', rfl⟩) hW j j' h

end Fold

variable {S : Prestack k} {P : PerfectOver S} (hP : IsPerfectQC P.obj.left)
  {A B R A' B' R' : PerfectOver P.obj.left} {φA : R ⟶ A} {φB : R ⟶ B} {φA' : R' ⟶ A'}
  {φB' : R' ⟶ B'} (a : A' ⟶ A) (b : B' ⟶ B) (c : R' ⟶ R) (ha : c ≫ φA = φA' ≫ a)
  (hb : c ≫ φB = φB' ≫ b)

/-- The map from the tuples `(A, P, …, P, B)` to the tuples `(A', P, …, P, B')`. -/
def tuplesMap : tuples hP φA φB ⟶ tuples hP φA' φB' :=
  Functor.whiskerRight (Functor.whiskerLeft (Join.inclLeft _ (Fin 1) ⋙ foldBarCone)
    (foldTuplesMap a b c ha hb hP)) (PointedTuple.mapFunctor (overBase P))

/-- The maps over `P` that are equivalences of prestacks. -/
abbrev equivalencesOverBase (P : PerfectOver S) : MorphismProperty (PerfectOver P.obj.left) :=
  ((equivalencesOver S).inverseImage (isPerfectOver S).ι).inverseImage (overBase P)

/-- The maps of entries are equivalences if the two given ones are. -/
theorem tuplesMap_entries (ha' : equivalencesOverBase P a) (hb' : equivalencesOverBase P b)
    (X : (DeltaN.{u + 2} 1)ᵒᵖ) (j j') (h : ((tuplesMap hP a b c ha hb).app X).index j = some j') :
    ((equivalencesOver S).inverseImage (isPerfectOver S).ι)
      (((tuplesMap hP a b c ha hb).app X).map j j' h) :=
  foldTuplesMap_entries a b c ha hb hP (equivalencesOverBase P) ha' hb' X j j' h

/-- The map of tuples keeps the positions. -/
theorem whiskerRight_tuplesMap : Functor.whiskerRight (tuplesMap hP a b c ha hb) toFinPtd =
    𝟙 (tuples hP φA φB ⋙ toFinPtd) :=
  NatTrans.ext (funext fun _ => rfl)

variable (hS : IsPerfectQC S) (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))
  {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

include ha hb hΦ₀ hΦF in
/-- **Equivalent ends give equivalent modules.** -/
theorem areNaturallyEquivalentOver_tuples (ha' : equivalencesOverBase P a)
    (hb' : equivalencesOverBase P b) [InnerFibration (baseProj hS Φ hΦ hpure)] :
    AreNaturallyEquivalentOver (baseProj hS Φ hΦ hpure)
      (chains (tuples hP φA φB) ≫ tupleModules hS Φ hΦ hpure)
      (chains (tuples hP φA' φB') ≫ tupleModules hS Φ hΦ hpure) := by
  refine areNaturallyEquivalentOver_of_transformation
    (homotopy hS Φ hΦ hpure (tuplesMap hP a b c ha hb)) (ι₀_homotopy hS Φ hΦ hpure _)
    (ι₁_homotopy hS Φ hΦ hpure _) ?_ fun x => ?_
  · refine (homotopy_proj hS Φ hΦ hpure _).trans ((congrArg nerveHomotopy
      (whiskerRight_tuplesMap hP a b c ha hb)).trans ((nerveHomotopy_id _).trans ?_))
    exact congrArg (fst _ _ ≫ ·) (chains_tupleModules_proj hS Φ hΦ hpure _).symm
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    have : Quasicategory (commutativeModulesOver PrLTensor.proj.{u, u + 1}
        (baseAlgebra hS Φ hΦ hpure) : SSet.{u + 2}) :=
      quasicategory_of_innerFibration (baseProj hS Φ hΦ hpure)
    refine (isInvertibleEdge_iff_edge _).2 ((congrArg (SSet.IsInvertibleEdge _)
      (homotopy_component hS Φ hΦ hpure (tuplesMap hP a b c ha hb) X)).mpr ?_)
    exact spanDiagramsOver.isInvertibleEdge_forward (moduleMap hS Φ hΦ hpure)
      (fun e he hent => isInvertibleEdge_moduleMap hS Φ hΦ hpure hΦ₀ hΦF e he hent)
      isAdmissible_forward ((tuplesMap hP a b c ha hb).app X) (inferInstanceAs (IsIso (𝟙 _)))
      (tuplesMap_entries hP a b c ha hb ha' hb' X)

end FurtherNotions.TraceBar

end
