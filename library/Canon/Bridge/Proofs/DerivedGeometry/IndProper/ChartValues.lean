import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.CategoryTheory.Triangulated.PolynomialTransport
import Canon.Lemmas.DerivedGeometry.DGModule.LaurentModel
import Canon.Lemmas.DerivedGeometry.DGModule.ScalarEndomorphisms
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.IndProper.ProductPointValues
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence

/-!
# Values on the charts of a projective line over an affine prestack

At a strongly initial dg point over `R` sheaves are modules over `R`.  The sheaves whose value
there is the algebra are compact and detect zero.  On the product of an affine prestack with a
chart of the line the pullback of such a sheaf has an endomorphism, the action of the coordinate,
at which pullback is polynomial and at which restriction to the punctured chart localises; the
two restrictions of it are inverse to one another.

## Main definitions and results

* `DerivedGeometry.Prestack.HasUnitValue`: the value is the algebra;
* `DerivedGeometry.Prestack.factorsFiniteSums_of_hasUnitValue`: compactness;
* `DerivedGeometry.Prestack.isZero_of_forall_hasUnitValue_hom_eq_zero`,
  `DerivedGeometry.Prestack.isZero_of_forall_hom_shift_eq_zero`: detection;
* `DerivedGeometry.Prestack.locallySmall_qcohHo_of_isStronglyInitial`: small sets of maps;
* `DerivedGeometry.Prestack.hasUnitValue_pullback`: pullback along an edge of dg points;
* `DerivedGeometry.Prestack.exists_chartValues`: the charts.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
open InfinityCat InfinityFoundations
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]
  {Y Z : Prestack k} {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- The value at a dg point, on homotopy categories. -/
abbrev valueFunctor (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) :
    qcohHo.obj (op Z) ⥤ SSet.hoFunctor.obj (moduleCategory R) :=
  (SSet.hoFunctor.map (pointValue ha)).toFunctor

/-- The value of a sheaf at a dg point is the algebra. -/
def HasUnitValue (ha : (dgPoints.algebra Z).app _ a = algebraVertex R)
    (U : qcohHo.obj (op Z)) : Prop :=
  Nonempty ((valueFunctor ha).obj U ≅
    SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)))

/-- The value at a strongly initial dg point is an equivalence of homotopy categories. -/
theorem isEquivalence_valueFunctor (ha : (dgPoints.algebra Z).app _ a = algebraVertex R)
    (hai : IsStronglyInitial a) : (valueFunctor ha).IsEquivalence := by
  have := (isStableCategory_qcoh Z).quasicategory
  have := quasicategory_moduleCategory R
  exact isEquivalence_hoFunctor_map
    (isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) ha hai)

/-- Some sheaf has unit value. -/
theorem exists_hasUnitValue (ha : (dgPoints.algebra Z).app _ a = algebraVertex R)
    (hai : IsStronglyInitial a) : ∃ U, HasUnitValue ha U := by
  have := isEquivalence_valueFunctor ha hai
  exact ⟨_, ⟨(valueFunctor ha).objObjPreimageIso _⟩⟩

/-- Along an edge of dg points over `φ` pullback is base change on values. -/
theorem nonempty_valueFunctor_square (m : Y ⟶ Z) {φ : R.1 ⟶ S.1}
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R)
    (hb : (dgPoints.algebra Y).app _ b = algebraVertex S)
    (e : SSet.Edge a ((dgPointsMap m).app _ b))
    (he : (dgPoints.algebra Z).app _ e.edge = (algebraEdge φ).edge) :
    Nonempty (sheafPullback m ⋙ valueFunctor hb ≅
      valueFunctor ha ⋙ (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor) := by
  have := quasicategory_moduleCategory S
  have := (isStableCategory_qcoh Z).quasicategory
  obtain ⟨i⟩ :=
    (areNaturallyEquivalent_pointValue_pullback m ha hb e he).nonempty_iso_hoFunctor
  exact ⟨eqToIso (congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_comp (underlyingPullback m) (pointValue hb))).symm ≪≫ i ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_comp (pointValue ha) (moduleCategoryBaseChange φ)))⟩

/-- Pullback along an edge of dg points keeps unit values. -/
theorem hasUnitValue_pullback (m : Y ⟶ Z) {φ : R.1 ⟶ S.1}
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R)
    (hb : (dgPoints.algebra Y).app _ b = algebraVertex S)
    (e : SSet.Edge a ((dgPointsMap m).app _ b))
    (he : (dgPoints.algebra Z).app _ e.edge = (algebraEdge φ).edge) {U : qcohHo.obj (op Z)}
    (hU : HasUnitValue ha U) : HasUnitValue hb ((sheafPullback m).obj U) := by
  obtain ⟨ε⟩ := hU
  obtain ⟨i⟩ := nonempty_valueFunctor_square m ha hb e he
  exact ⟨i.app U ≪≫ (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.mapIso ε ≪≫
    (moduleBaseChangeUnitShiftIso φ 0).symm⟩

/-- With a strongly initial dg point the sheaves have small sets of maps up to homotopy. -/
theorem locallySmall_qcohHo_of_isStronglyInitial
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a) :
    LocallySmall.{u} (qcohHo.obj (op Z)) := by
  obtain ⟨_, hp⟩ := exists_isPresentable_moduleCategory R
  have : LocallySmall.{u} (SSet.hoFunctor.obj (moduleCategory R)) := locallySmall_hoFunctor hp.2.1
  have := isEquivalence_valueFunctor ha hai
  exact ⟨fun _ _ => small_map (Functor.FullyFaithful.ofFullyFaithful (valueFunctor ha)).homEquiv⟩

/-- The homotopy category of modules has binary biproducts. -/
theorem hasBinaryBiproducts_hoModule (Q : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    letI := hoPreadditive (isStableCategory_moduleCategory Q)
    HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory Q)) := by
  have hS := isStableCategory_moduleCategory Q
  have := hS.quasicategory
  let _ := suspensionHasShift hS
  let _ := hoPreadditive hS
  have := hasZeroObject_hoFunctor hS.exists_zero
  have := additive_shiftFunctor_hoFunctor hS
  let _ := cofiberPretriangulated hS (suspensionShiftIso hS)
  infer_instance

/-- The value at a strongly initial dg point is additive. -/
theorem additive_valueFunctor [Preadditive (qcohHo.obj (op Z))]
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a) :
    letI := hoPreadditive (isStableCategory_moduleCategory R)
    (valueFunctor ha).Additive := by
  let _ := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  have := isEquivalence_valueFunctor ha hai
  let E := (valueFunctor ha).asEquivalence
  have : E.symm.functor.Additive := Functor.additive_of_preserves_binary_products E.inverse
  exact inferInstanceAs E.symm.inverse.Additive

/-- **Sheaves with unit value are compact.** -/
theorem factorsFiniteSums_of_hasUnitValue [Preadditive (qcohHo.obj (op Z))]
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)
    {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) :
    CompactThick.factorsFiniteSums.{u} (qcohHo.obj (op Z)) U := by
  have := isEquivalence_valueFunctor ha hai
  have := quasicategory_moduleCategory R
  let _ := hoPreadditive (isStableCategory_moduleCategory R)
  have := additive_valueFunctor ha hai
  have hC : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have : HasCoproducts.{u} (SSet.hoFunctor.obj (moduleCategory R)) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hC
  obtain ⟨ε⟩ := hU
  exact CategoryTheory.Triangulated.factorsFiniteSums_of_fullyFaithful.{u}
    (F := valueFunctor ha)
    ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso ε.symm (factorsFiniteSums_shift_unit R 0))

/-- Detection by a sheaf with unit value, for cofibre triangulations of sheaves. -/
theorem isZero_of_forall_shift_hom_eq_zero_of_iso
    [HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
    [Preadditive (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
    [HasZeroObject (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
    [Pretriangulated (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
    (ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)))
    (hd : ∀ K : Triangle (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      K ∈ distTriang _ ↔ IsCofiberTriangle ψ K)
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)
    {U M : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})}
    (ε : (SSet.hoFunctor.map (pointValue ha)).toFunctor.obj U ≅
      SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)))
    (hM : ∀ (n : ℤ) (x : U⟦n⟧ ⟶ M), x = 0) : IsZero M := by
  have hZ := isStableCategory_qcoh Z
  have hS := isStableCategory_moduleCategory R
  have := hZ.quasicategory
  have := hS.quasicategory
  let _ := suspensionHasShift hS
  let _ := hoPreadditive hS
  have := hasZeroObject_hoFunctor hS.exists_zero
  have := additive_shiftFunctor_hoFunctor hS
  let φ := suspensionShiftIso hS
  let _ := cofiberPretriangulated hS φ
  have hF := isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) ha hai
  obtain ⟨hc, hexact⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh Z : SSet.{u + 1})) (D := moduleCategory R) (F := pointValue ha)
    (IsEquivalence.preservesSmallColimits hF) hS.exists_zero ψ φ hZ.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance)
    hd fun _ => Iff.rfl
  let V := (SSet.hoFunctor.map (pointValue ha)).toFunctor
  have : V.CommShift ℤ := hc
  have : V.IsEquivalence := isEquivalence_valueFunctor ha hai
  refine IsZero.of_full_of_faithful_of_isZero V M
    (isZero_of_forall_shift_unit_hom_eq_zero φ fun n f => ?_)
  let w : (SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) :
      SSet.hoFunctor.obj (moduleCategory R))⟦n⟧ ≅ V.obj (U⟦n⟧) :=
    (shiftFunctor _ n).mapIso (unitShiftZeroIso ≪≫ ε.symm) ≪≫ ((V.commShiftIso n).app U).symm
  obtain ⟨x, hx⟩ := V.map_surjective (w.inv ≫ f)
  rw [← cancel_epi w.inv, ← hx, hM n x, comp_zero, V.map_zero]

/-- **Sheaves with unit value detect zero.** -/
theorem isZero_of_forall_hasUnitValue_hom_eq_zero
    [i₁ : HasShift (qcohHo.obj (op Z)) ℤ] [i₂ : Preadditive (qcohHo.obj (op Z))]
    [i₃ : HasZeroObject (qcohHo.obj (op Z))]
    [i₄ : ∀ n : ℤ, (shiftFunctor (qcohHo.obj (op Z)) n).Additive]
    [i₅ : Pretriangulated (qcohHo.obj (op Z))]
    (hψ : letI : HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := i₁
      ∃ ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
        (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op Z)),
          K ∈ (distTriang (qcohHo.obj (op Z))) ↔ IsCofiberTriangle ψ K)
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)
    {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) {M : qcohHo.obj (op Z)}
    (hM : ∀ (n : ℤ) (x : U⟦n⟧ ⟶ M), x = 0) : IsZero M := by
  obtain ⟨ψ, hd⟩ := hψ
  obtain ⟨ε⟩ := hU
  exact @isZero_of_forall_shift_hom_eq_zero_of_iso k _ _ Z R a i₁ i₂ i₃ i₄ i₅ ψ hd ha hai U M ε hM

/-- **Sheaves with unit value detect zero**, by the maps into the shifts. -/
theorem isZero_of_forall_hom_shift_eq_zero
    [i₁ : HasShift (qcohHo.obj (op Z)) ℤ] [Preadditive (qcohHo.obj (op Z))]
    [HasZeroObject (qcohHo.obj (op Z))]
    [∀ n : ℤ, (shiftFunctor (qcohHo.obj (op Z)) n).Additive]
    [Pretriangulated (qcohHo.obj (op Z))]
    (hψ : letI : HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := i₁
      ∃ ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
        (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op Z)),
          K ∈ (distTriang (qcohHo.obj (op Z))) ↔ IsCofiberTriangle ψ K)
    (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)
    {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) {M : qcohHo.obj (op Z)}
    (hM : ∀ (n : ℤ) (x : U ⟶ M⟦n⟧), x = 0) : IsZero M :=
  isZero_of_forall_hasUnitValue_hom_eq_zero hψ ha hai hU fun n x => by
    refine (shiftFunctor (qcohHo.obj (op Z)) (-n)).map_injective ?_
    rw [Functor.map_zero, ← cancel_epi
      ((shiftFunctorCompIsoId (qcohHo.obj (op Z)) n (-n) (add_neg_cancel n)).inv.app U), comp_zero]
    exact hM (-n) _

section Square

variable [Preadditive (qcohHo.obj (op Y))] [Preadditive (qcohHo.obj (op Z))] {m : Y ⟶ Z}
  [(sheafPullback m).Additive] {φ : R.1 ⟶ S.1}
  (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)
  (hb : (dgPoints.algebra Y).app _ b = algebraVertex S) (hbi : IsStronglyInitial b)
  {e : SSet.Edge a ((dgPointsMap m).app _ b)}
  (he : (dgPoints.algebra Z).app _ e.edge = (algebraEdge φ).edge)
  {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U)

include ha hai hb hbi he hU

/-- Pullback is polynomial at an endomorphism acting on values as a polynomial generator. -/
theorem polynomialAt_of_valueFunctor_map (hφ : CommDGAlgCat.IsFlatMap φ)
    (c : CommDGAlgCat.zeroCycles S.1)
    (hc : Function.Bijective (Polynomial.eval₂ (CommDGAlgCat.zeroHomologyMap φ).toRingHom
      (CommDGAlgCat.toZeroHomology S.1 c)))
    {τ : End ((sheafPullback m).obj U)}
    (hτ : (valueFunctor hb).map τ = scalarEnd (CommDGAlgCat.toZeroHomology S.1 c) _) :
    (sheafPullback m).PolynomialAt τ := by
  let _ := hoPreadditive (isStableCategory_moduleCategory R)
  let _ := hoPreadditive (isStableCategory_moduleCategory S)
  have := hasBinaryBiproducts_hoModule R
  have := hasBinaryBiproducts_hoModule S
  have := isEquivalence_valueFunctor ha hai
  have := isEquivalence_valueFunctor hb hbi
  have := additive_valueFunctor ha hai
  have := additive_valueFunctor hb hbi
  obtain ⟨i⟩ := nonempty_valueFunctor_square m ha hb e he
  obtain ⟨ε⟩ := hU
  let G := (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  have : G.Additive := by
    have : (valueFunctor ha ⋙ G).Additive := Functor.additive_of_iso i
    exact Functor.additive_of_full_essSurj_comp (valueFunctor ha) G
  exact Functor.PolynomialAt.of_square i
    ((congrArg (· ≫ i.hom.app U) hτ).trans (scalarEnd_naturality _ _).symm)
    (polynomialAt_scalarEnd φ 0 hφ c hc ε)

omit [(sheafPullback m).Additive] in
/-- Pullback localises at an endomorphism acting on values as an element inverted. -/
theorem localizesAt_of_valueFunctor_map (hφ : CommDGAlgCat.IsFlatMap φ)
    (c : CommDGAlgCat.zeroCycles R.1)
    (hc : letI := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology R.1 c) S.1.zeroHomology)
    {τ : End U}
    (hτ : (valueFunctor ha).map τ = scalarEnd (CommDGAlgCat.toZeroHomology R.1 c) _) :
    (sheafPullback m).LocalizesAt τ := by
  let _ := hoPreadditive (isStableCategory_moduleCategory R)
  let _ := hoPreadditive (isStableCategory_moduleCategory S)
  have := hasBinaryBiproducts_hoModule R
  have := hasBinaryBiproducts_hoModule S
  have := isEquivalence_valueFunctor ha hai
  have := isEquivalence_valueFunctor hb hbi
  have := additive_valueFunctor ha hai
  have := additive_valueFunctor hb hbi
  obtain ⟨i⟩ := nonempty_valueFunctor_square m ha hb e he
  obtain ⟨ε⟩ := hU
  refine Functor.LocalizesAt.of_square i ?_
  rw [show (valueFunctor ha).mapEnd U τ = scalarEnd (CommDGAlgCat.toZeroHomology R.1 c) _ from hτ]
  exact localizesAt_scalarEnd φ 0 hφ c hc ε

omit [(sheafPullback m).Additive] [Preadditive (qcohHo.obj (op Y))]
  [Preadditive (qcohHo.obj (op Z))] hai hbi in
/-- Pullback takes the action of a class to that of its image. -/
theorem valueFunctor_map_pullback (c : CommDGAlgCat.zeroCycles R.1) {τ : End U}
    (hτ : (valueFunctor ha).map τ = scalarEnd (CommDGAlgCat.toZeroHomology R.1 c) _) :
    (valueFunctor hb).map ((sheafPullback m).map τ) =
      scalarEnd (CommDGAlgCat.toZeroHomology S.1 (CommDGAlgCat.zeroCyclesMap φ c)) _ := by
  let _ := hoPreadditive (isStableCategory_moduleCategory R)
  let _ := hoPreadditive (isStableCategory_moduleCategory S)
  have := hasBinaryBiproducts_hoModule R
  have := hasBinaryBiproducts_hoModule S
  obtain ⟨i⟩ := nonempty_valueFunctor_square m ha hb e he
  obtain ⟨ε⟩ := hU
  refine (cancel_mono (i.hom.app U)).1 ((i.hom.naturality τ).trans ?_)
  refine Eq.trans (congrArg (i.hom.app U ≫ ·) ?_) (scalarEnd_naturality _ _)
  exact (congrArg (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map hτ).trans
    (map_scalarEnd φ 0 ε c)

end Square

/-- The actions of inverse classes on isomorphic objects are inverse. -/
theorem scalarEnd_comp_scalarEnd {c d : CommDGAlgCat.zeroHomology R.1} (h : d * c = 1)
    {X W : SSet.hoFunctor.obj (moduleCategory R)} (v : X ⟶ W) :
    scalarEnd c X ≫ v ≫ scalarEnd d W = v := by
  let _ := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  rw [scalarEnd_naturality, ← Category.assoc]
  refine (congrArg (· ≫ v) ?_).trans (Category.id_comp _)
  have e := (map_mul (scalarCenter R) d c).symm.trans ((congrArg _ h).trans (map_one _))
  exact congrArg (fun F : CatCenter _ => F.app X) e

variable {X X' U : Prestack k}

/-- **The charts.**  For a polynomial chart `X` of the line with two localisations `X' → X` at the
coordinate which invert it, and a sheaf with unit value on an affine prestack: the pullback to
the product with `X` is polynomial at an endomorphism of the pullback of that sheaf, at which the
two restrictions localise and become inverse to one another. -/
theorem exists_chartValues
    [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
    [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).Additive]
    {f : X ⟶ point k} {f' : X' ⟶ point k} (g : U ⟶ point k)
    {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (hx : (dgPoints.algebra X).app _ x = algebraVertex (polynomialDGAlgebra k 1))
    (hxi : IsStronglyInitial x) {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {x' : (dgPoints X' : SSet.{u + 1}) _⦋0⦌}
    (hx' : (dgPoints.algebra X').app _ x' = algebraVertex B) (hxi' : IsStronglyInitial x')
    {j₀ j₁ : X' ⟶ X} (hj₀ : j₀ ≫ f = f') (hj₁ : j₁ ≫ f = f')
    {ψ₀ ψ₁ : (polynomialDGAlgebra k 1).1 ⟶ B.1}
    (ξ₀ : SSet.Edge x ((dgPointsMap j₀).app _ x'))
    (hξ₀ : (dgPoints.algebra X).app _ ξ₀.edge = (algebraEdge ψ₀).edge)
    (ξ₁ : SSet.Edge x ((dgPointsMap j₁).app _ x'))
    (hξ₁ : (dgPoints.algebra X).app _ ξ₁.edge = (algebraEdge ψ₁).edge)
    {t : CommDGAlgCat.zeroCycles (polynomialDGAlgebra k 1).1} (ht : t.1 = MvPolynomial.X 0)
    (hψ₀ : CommDGAlgCat.IsFlatMap ψ₀) (hψ₁ : CommDGAlgCat.IsFlatMap ψ₁)
    (hl₀ : letI := (CommDGAlgCat.zeroHomologyMap ψ₀).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology _ t) B.1.zeroHomology)
    (hl₁ : letI := (CommDGAlgCat.zeroHomologyMap ψ₁).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology _ t) B.1.zeroHomology)
    (hmul : CommDGAlgCat.zeroHomologyMap ψ₀ (CommDGAlgCat.toZeroHomology _ t) *
      CommDGAlgCat.zeroHomologyMap ψ₁ (CommDGAlgCat.toZeroHomology _ t) = 1)
    {y : (dgPoints (pathReplacement g) : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra (pathReplacement g)).app _ y = algebraVertex R)
    (hyi : IsStronglyInitial y) {M : qcohHo.obj (op (pathReplacement g))}
    (hM : HasUnitValue hy M) :
    (∃ (Q : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (z : (dgPoints (fibreProduct f g) : SSet.{u + 1}) _⦋0⦌)
      (hz : (dgPoints.algebra (fibreProduct f g)).app _ z = algebraVertex Q),
      IsStronglyInitial z ∧
        HasUnitValue hz ((sheafPullback (fibreProduct.toPathReplacement f g)).obj M)) ∧
    (∃ (Q : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (z : (dgPoints (fibreProduct f' g) : SSet.{u + 1}) _⦋0⦌)
      (hz : (dgPoints.algebra (fibreProduct f' g)).app _ z = algebraVertex Q),
      IsStronglyInitial z ∧
        HasUnitValue hz ((sheafPullback (fibreProduct.mapLeft (g := g) j₀ hj₀)).obj
          ((sheafPullback (fibreProduct.toPathReplacement f g)).obj M))) ∧
    ∃ τ : End ((sheafPullback (fibreProduct.toPathReplacement f g)).obj M),
      (sheafPullback (fibreProduct.toPathReplacement f g)).PolynomialAt τ ∧
      (sheafPullback (fibreProduct.mapLeft (g := g) j₀ hj₀)).LocalizesAt τ ∧
      (sheafPullback (fibreProduct.mapLeft (g := g) j₁ hj₁)).LocalizesAt τ ∧
      ∀ χ : (sheafPullback (fibreProduct.mapLeft (g := g) j₀ hj₀)).obj
            ((sheafPullback (fibreProduct.toPathReplacement f g)).obj M) ≅
          (sheafPullback (fibreProduct.mapLeft (g := g) j₁ hj₁)).obj
            ((sheafPullback (fibreProduct.toPathReplacement f g)).obj M),
        (sheafPullback (fibreProduct.mapLeft (g := g) j₀ hj₀)).map τ ≫ χ.hom ≫
          (sheafPullback (fibreProduct.mapLeft (g := g) j₁ hj₁)).map τ = χ.hom := by
  obtain ⟨z, hz, hzi, ⟨η, hη⟩, ε, hε⟩ :=
    exists_dgPoint_fibreProduct_point f g hx hxi hy hyi
  obtain ⟨z', hz', hzi', ⟨η', hη'⟩, ε', hε'⟩ :=
    exists_dgPoint_fibreProduct_point f' g hx' hxi' hy hyi
  obtain ⟨e₀, he₀⟩ := exists_edge_mapLeft j₀ hj₀ g ψ₀ ξ₀ hξ₀ η hη η' hη' ε hε ε' hε'
  obtain ⟨e₁, he₁⟩ := exists_edge_mapLeft j₁ hj₁ g ψ₁ ξ₁ hξ₁ η hη η' hη' ε hε ε' hε'
  have hPM := hasUnitValue_pullback _ hy hz ε hε hM
  have hBM := hasUnitValue_pullback _ hz hz' e₀ he₀ hPM
  refine ⟨⟨_, z, hz, hzi, hPM⟩, ⟨_, z', hz', hzi', hBM⟩, ?_⟩
  obtain ⟨η₁, a, ha, hη₁, hpol⟩ := exists_polynomialDGAlgebra_coordinate (k := k)
  obtain rfl : a = t := Subtype.ext (ha.trans ht.symm)
  let c : CommDGAlgCat.zeroCycles (tensorSemifree (polynomialDGAlgebra k 1) R).1 :=
    CommDGAlgCat.zeroCyclesMap (CommDGAlgCat.tensorLeft (polynomialDGAlgebra k 1).1 R.1) a
  have := isEquivalence_valueFunctor hz hzi
  obtain ⟨τ, hτ⟩ := (valueFunctor hz).map_surjective
    (scalarEnd (CommDGAlgCat.toZeroHomology _ c)
      ((valueFunctor hz).obj ((sheafPullback (fibreProduct.toPathReplacement f g)).obj M)))
  refine ⟨τ,
    polynomialAt_of_valueFunctor_map hy hyi hz hzi hε hM (isFlatMap_tensorRight η₁ hη₁ R.2) c
      (bijective_eval₂_tensorRight η₁ hη₁ R.2 a hpol) hτ,
    localizesAt_of_valueFunctor_map hz hzi hz' hzi' he₀ hPM (isFlatMap_tensor ψ₀ R.2 hψ₀) c
      (isLocalizationAway_zeroHomologyMap_tensor ψ₀ R.2 hψ₀ a hl₀) hτ,
    localizesAt_of_valueFunctor_map hz hzi hz' hzi' he₁ hPM (isFlatMap_tensor ψ₁ R.2 hψ₁) c
      (isLocalizationAway_zeroHomologyMap_tensor ψ₁ R.2 hψ₁ a hl₁) hτ, fun χ => ?_⟩
  have := isEquivalence_valueFunctor hz' hzi'
  refine (valueFunctor hz').map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, valueFunctor_map_pullback hz hz' he₀ hPM c hτ,
    valueFunctor_map_pullback hz hz' he₁ hPM c hτ]
  refine scalarEnd_comp_scalarEnd ?_ _
  have image : ∀ ψ : (polynomialDGAlgebra k 1).1 ⟶ B.1,
      CommDGAlgCat.toZeroHomology (tensorSemifree B R).1
          (CommDGAlgCat.zeroCyclesMap (CommDGAlgCat.tensorMap ψ (𝟙 R.1)) c) =
        CommDGAlgCat.zeroHomologyMap (CommDGAlgCat.tensorLeft B.1 R.1)
          (CommDGAlgCat.zeroHomologyMap ψ (CommDGAlgCat.toZeroHomology _ a)) := fun ψ =>
    (zeroHomologyMap_tensorMap_tensorLeft ψ (CommDGAlgCat.toZeroHomology _ a)).symm
  rw [image, image, ← map_mul, mul_comm, hmul, map_one]

end DerivedGeometry.Prestack

end
