import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.ConstantActions
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.ConstantAlgebra
import Canon.Lemmas.InfinityCat.ModuleCategory.BaseAlgebra
import Canon.Lemmas.FurtherNotions.AssociatedMap.TwoActions

/-!
# The algebra of the constant tuples is that of the pullback

The constant tuples of a perfect stack `X` over `S` are the algebra of the pullback of sheaves from
`S` to `X`, a symmetric monoidal functor.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main results

* `FurtherNotions.BimoduleTuples.exists_isAlgebraOver_constantAlgebra`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory FurtherNotions.AssociatedMap FurtherTheory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.BimoduleTuples

/-- `isAssociatedMap_of_strictAction` for a map over the indices. -/
theorem isAssociatedMap_of_strictActions {I : Type u} [Category.{0} I] {G : I × Fin 2 ⥤ CatObj.{u}}
    {X Y : SSet.{u}} {p : X ⟶ (nerve I : SSet.{u})} {q : Y ⟶ (nerve I : SSet.{u})} {r : X ⟶ Y}
    (hr : r ≫ q = p) (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hrc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (r.app _ e))
    (τ₀ : StrictAction (level G 0) p) (τ₁ : StrictAction (level G 1) q)
    (hτ : ∀ i : I, (show (G.obj (i, 0)).carrier ⟶ (G.obj (i, 1)).carrier from
      G.map (raise i)) ▷ nerve (Under i) ≫ τ₁.act i = τ₀.act i ≫ r)
    {D : SSet.uliftFunctor.{u + 1, u}.obj ((nerve I : SSet.{u}) ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (hD : AreNaturallyEquivalent D
      (SSet.uliftFunctor.{u + 1, u}.map (KanExtension.timesJoin I 1) ≫ strictDiagram G)) :
    IsAssociatedMap (catElements.proj D) q r := by
  subst hr
  exact isAssociatedMap_of_strictAction hτ hq hp hrc hD

/-- The maps of constant tuples compose. -/
theorem everywhereHom_comp {C : Type*} [Category* C] {Y Y' Y'' : C} (f : Y' ⟶ Y) (g : Y'' ⟶ Y') :
    everywhereHom f ≫ everywhereHom g = everywhereHom (g ≫ f) := by
  refine NatTrans.ext (funext fun d => Hom.ext' (Category.comp_id (𝟙 d)) fun i k h h' => ?_)
  obtain rfl : i = k := Option.some.inj h'
  exact Hom.comp_map (⟨𝟙 d, fun _ _ _ => f⟩ : (everywhere Y).obj d ⟶ (everywhere Y').obj d)
    (⟨𝟙 d, fun _ _ _ => g⟩ : (everywhere Y').obj d ⟶ (everywhere Y'').obj d) rfl rfl h

/-- The square of levels in the two universes of pointed finite sets. -/
abbrev squareIndex : (FinPtd.{u} × Fin 2) × Fin 2 ⥤ (FinPtd.{u + 1} × Fin 2) × Fin 2 :=
  (FinPtd.changeUniverse.{u + 1, u}.prod (𝟭 (Fin 2))).prod (𝟭 (Fin 2))

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)

section Maps

variable {X X' : PerfectOver S} (g : X' ⟶ X)

/-- The maps from the tuples of the base compose. -/
theorem everywhereHom_from_comp :
    everywhereHom ((isTerminalBasePoint hS).from X) ≫ everywhereHom g =
      everywhereHom ((isTerminalBasePoint hS).from X') :=
  (everywhereHom_comp _ _).trans (congrArg everywhereHom ((isTerminalBasePoint hS).hom_ext _ _))

/-- The tuples of the base, of `X` and of `X'` on the square of levels. -/
abbrev baseSquare : (FinPtd.{u + 2} × Fin 2) × Fin 2 ⥤ PointedTuple (PerfectOver S) :=
  levels (toLast (everywhereHom ((isTerminalBasePoint hS).from X)) (everywhereHom g))

/-- On the diagonal there are the tuples of the base and of `X'`. -/
theorem diagonal_baseSquare :
    diagonal _ ⋙ baseSquare hS g = levels (everywhereHom ((isTerminalBasePoint hS).from X')) :=
  (diagonal_levels _ _).trans (congrArg levels (everywhereHom_from_comp hS g))

/-- The chains on the diagonal. -/
theorem chains_diagonal_baseSquare :
    liftedNerveMap (FinPtd.changeUniverse.{u + 2, u + 1}.prod (𝟭 (Fin 2))) ≫
        chains (levels (everywhereHom ((isTerminalBasePoint hS).from X'))) =
      SSet.uliftFunctor.{u + 2, u + 1}.map (nerveMap (diagonal FinPtd.{u + 1})) ≫
        liftedNerveMap squareIndex ≫ chains (baseSquare hS g) :=
  (congrArg (fun L : FinPtd.{u + 2} × Fin 2 ⥤ PointedTuple (PerfectOver S) =>
    liftedNerveMap (FinPtd.changeUniverse.{u + 2, u + 1}.prod (𝟭 (Fin 2))) ≫ chains L)
      (diagonal_baseSquare hS g)).symm

end Maps

variable (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))

/-- The constant tuples of the base are the algebra of the sheaves on it, as a module over
itself. -/
theorem chains_everywhere_basePoint :
    chains (everywhere (basePoint hS)) ≫ tupleModules hS Φ hΦ hpure =
      regularAlgebra PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :=
  spanDiagramsOver.units_toModules (isTerminalBasePoint hS) (isAdmissible_units hS)
    (isAdmissible_pushDiagram hS) Φ hΦ _ _

/-- The diagram of infinity-categories of a functor to tuples. -/
abbrev tupleDiagram {I : Type (u + 1)} [Category.{0} I] {J : Type (u + 2)} [Category.{0} J]
    (c : I ⥤ J) (G : J ⥤ PointedTuple (PerfectOver S)) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve I) ⟶ CatInfty.{u + 1} :=
  (liftedNerveMap c ≫ chains G) ≫ tupleModules hS Φ hΦ hpure ≫ toPresentable hS Φ hΦ hpure ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The diagram on a part of the indices. -/
theorem map_tupleDiagram {I I' : Type (u + 1)} [Category.{0} I] [Category.{0} I']
    {J : Type (u + 2)} [Category.{0} J] (φ : I × Fin 2 ⥤ I') (c : I' ⥤ J)
    (G : J ⥤ PointedTuple (PerfectOver S)) :
    SSet.uliftFunctor.{u + 2, u + 1}.map (KanExtension.timesJoin I 1 ≫ nerveMap φ) ≫
        tupleDiagram hS Φ hΦ hpure c G =
      SSet.uliftFunctor.{u + 2, u + 1}.map (KanExtension.timesJoin I 1) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}.map (nerveMap φ) ≫ liftedNerveMap c ≫ chains G) ≫
          tupleModules hS Φ hΦ hpure ≫ toPresentable hS Φ hΦ hpure ≫ PrLTensor.inclusion ≫
            CatInftyTimes.product := by
  rw [Functor.map_comp]
  rfl

variable {X X' : PerfectOver S} (g : X' ⟶ X)

/-- The map of the base to `X` is on the first edge. -/
theorem mapDiagram_firstEdge :
    mapDiagram (toPresentable hS Φ hΦ hpure)
        (homotopy hS Φ hΦ hpure (everywhereHom ((isTerminalBasePoint hS).from X))) =
      SSet.uliftFunctor.{u + 2, u + 1}.map
          (KanExtension.timesJoin FinPtd.{u + 1} 1 ≫ nerveMap (firstEdge FinPtd.{u + 1})) ≫
        tupleDiagram hS Φ hΦ hpure squareIndex (baseSquare hS g) :=
  rfl

/-- The map of the base to `X'` is on the diagonal. -/
theorem mapDiagram_diagonal :
    mapDiagram (toPresentable hS Φ hΦ hpure)
        (homotopy hS Φ hΦ hpure (everywhereHom ((isTerminalBasePoint hS).from X'))) =
      SSet.uliftFunctor.{u + 2, u + 1}.map
          (KanExtension.timesJoin FinPtd.{u + 1} 1 ≫ nerveMap (diagonal FinPtd.{u + 1})) ≫
        tupleDiagram hS Φ hΦ hpure squareIndex (baseSquare hS g) :=
  (congrArg (fun L => SSet.uliftFunctor.{u + 2, u + 1}.map (KanExtension.timesJoin _ 1) ≫ L ≫
    tupleModules hS Φ hΦ hpure ≫ toPresentable hS Φ hΦ hpure ≫ PrLTensor.inclusion ≫
      CatInftyTimes.product) (chains_diagonal_baseSquare hS g)).trans
    (map_tupleDiagram hS Φ hΦ hpure _ _ _).symm

/-- The map of the base to `X` starts at the base. -/
theorem ι₀_homotopy_basePoint :
    ι₀ ≫ homotopy hS Φ hΦ hpure (everywhereHom ((isTerminalBasePoint hS).from X)) =
      regularAlgebra PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :=
  (ι₀_homotopy hS Φ hΦ hpure _).trans (chains_everywhere_basePoint hS Φ hΦ hpure)

/-- The constant tuples of `X` are the algebra of a functor that the map of the base to `X` is. -/
theorem isAlgebraOver_constantAlgebra
    {f : catElements (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure)) ⟶ QCTensor (stackOf X)}
    (hf : IsMapOfEnds (catElements.proj (mapDiagram (toPresentable hS Φ hΦ hpure)
        (homotopy hS Φ hΦ hpure (everywhereHom ((isTerminalBasePoint hS).from X)))))
      (firstPart (algebraDiagram_eq (ι₀_homotopy_basePoint hS Φ hΦ hpure)))
        (qcProj (stackOf X)) f) :
    IsAlgebraOver (baseAlgebra hS Φ hΦ hpure) (constantAlgebra hS Φ hΦ hpure X)
      (qcProj (stackOf X)) f :=
  ⟨homotopy hS Φ hΦ hpure (everywhereHom ((isTerminalBasePoint hS).from X)),
    (homotopy_proj hS Φ hΦ hpure _).trans (nerveHomotopy_id (𝟭 FinPtd.{u + 2})),
    ι₀_homotopy_basePoint hS Φ hΦ hpure,
    (ι₁_homotopy hS Φ hΦ hpure _).trans (algebraSection_algebraOfOperadMap _).symm,
    algebraDiagram_eq (ι₀_homotopy_basePoint hS Φ hΦ hpure), hf⟩

variable {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

/-- The base acts on `Y` by pullback. -/
theorem constantStrictAction_from (Y : PerfectOver S) (i : FinPtd.{u + 1}) :
    (sheaves S).map ((everywhere (basePoint hS)).map (𝟙 (FinPtd.changeUniverse.obj i)) ≫
        (everywhereHom ((isTerminalBasePoint hS).from Y)).app (FinPtd.changeUniverse.obj i)) ▷
          nerve (Under i) ≫ (constantStrictAction Y).act i =
      (constantStrictAction (basePoint hS)).act i ≫
        qcPullback ((PerfectOver.forget S).map ((isTerminalBasePoint hS).from Y)) := by
  have h : (everywhere (basePoint hS)).map (𝟙 (FinPtd.changeUniverse.obj i)) ≫
      (everywhereHom ((isTerminalBasePoint hS).from Y)).app _ =
        (everywhereHom ((isTerminalBasePoint hS).from Y)).app _ :=
    (congrArg (· ≫ _) ((everywhere (basePoint hS)).map_id _)).trans (Category.id_comp _)
  exact (congrArg (fun r => (sheaves S).map r ▷ nerve (Under i) ≫
    (constantStrictAction Y).act i) h).trans (constantStrictAction_natural _ i)

/-- The base acts on `X'` by way of `X`. -/
theorem constantStrictAction_from_comp (i : FinPtd.{u + 1}) :
    (sheaves S).map (((everywhere (basePoint hS)).map (𝟙 (FinPtd.changeUniverse.obj i)) ≫
        (everywhereHom ((isTerminalBasePoint hS).from X)).app (FinPtd.changeUniverse.obj i)) ≫
          (everywhereHom g).app (FinPtd.changeUniverse.obj i)) ▷ nerve (Under i) ≫
            (constantStrictAction X').act i =
      (constantStrictAction (basePoint hS)).act i ≫
        qcPullback ((PerfectOver.forget S).map ((isTerminalBasePoint hS).from X')) :=
  (congrArg (fun r => (sheaves S).map r ▷ nerve (Under i) ≫ (constantStrictAction X').act i)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (congr_app (everywhereHom_from_comp hS g) _)))).trans (constantStrictAction_from hS X' i)

include hΦ₀ hΦF g in
/-- **The constant tuples are the algebra of the pullback**, with one identification of the base
for two perfect stacks over `S` that a map connects. -/
theorem exists_isAlgebraOver_constantAlgebra :
    ∃ c : catElements (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure)) ⟶
        QCTensor (stackOf (basePoint hS)),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure))
        (qcProj (stackOf (basePoint hS))) c ∧
      IsAlgebraOver (baseAlgebra hS Φ hΦ hpure) (constantAlgebra hS Φ hΦ hpure X)
        (qcProj (stackOf X))
        (c ≫ qcPullback ((PerfectOver.forget S).map ((isTerminalBasePoint hS).from X))) ∧
      IsAlgebraOver (baseAlgebra hS Φ hΦ hpure) (constantAlgebra hS Φ hΦ hpure X')
        (qcProj (stackOf X'))
        (c ≫ qcPullback ((PerfectOver.forget S).map ((isTerminalBasePoint hS).from X'))) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨c, hc, h, h'⟩ := exists_isMapOfEnds_of_strictActions
    (G := squareIndex ⋙ baseSquare hS g ⋙ catObjFunctor (sheaves S) quasicategory_sheaves)
    (constantStrictAction (basePoint hS)) (constantStrictAction X) (constantStrictAction X')
    (qcPullback_proj ((PerfectOver.forget S).map ((isTerminalBasePoint hS).from X)))
    (qcPullback_proj ((PerfectOver.forget S).map ((isTerminalBasePoint hS).from X')))
    (isSymmetricMonoidal_qcProj hq _).isCoCartesianFibration
    (isSymmetricMonoidal_qcProj hq _).isCoCartesianFibration
    (isSymmetricMonoidal_qcProj hq _).isCoCartesianFibration
    (isSymMonFunctor_qcPullback hq _).2 (isSymMonFunctor_qcPullback hq _).2
    (constantStrictAction_from hS X) (constantStrictAction_from_comp hS g)
    ((areNaturallyEquivalent_tupleModules hS Φ hΦ hpure hΦ₀ hΦF).comp_left
      (liftedNerveMap squareIndex ≫ chains (baseSquare hS g)))
    (mapDiagram_firstEdge hS Φ hΦ hpure g) (mapDiagram_diagonal hS Φ hΦ hpure g)
    (algebraDiagram_eq (ι₀_homotopy_basePoint hS Φ hΦ hpure))
    (algebraDiagram_eq (ι₀_homotopy_basePoint hS Φ hΦ hpure))
  exact ⟨c, hc, isAlgebraOver_constantAlgebra hS Φ hΦ hpure h,
    isAlgebraOver_constantAlgebra hS Φ hΦ hpure h'⟩

end FurtherNotions.BimoduleTuples

end
