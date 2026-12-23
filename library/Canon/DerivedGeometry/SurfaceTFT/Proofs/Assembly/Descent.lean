import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SymmetricMonoidal
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.StrictDescent
import Canon.Bridge.Proofs.IntegralTransform.Surface.DescendedPushes
import Canon.Bridge.Proofs.IntegralTransform.Surface.InvertedEdges
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Setting
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalOver
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SpanDiagram.ModulePureEdges
import Canon.Lemmas.InfinityCat.SpanDiagram.ModuleUnitEdges

/-!
# The field theory in modules over the sheaves on the base

Let a map from correspondences of tuples of perfect stacks over `S` to presentable
infinity-categories pull forward and push backward sheaves.  Its map to modules over the units,
composed with the correspondences of mapping stacks, descends to the diagonal bordisms; granting
that forward edges of products over `S` are coCartesian, the descended map is symmetric monoidal.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.baseAlgebra`, `FieldTheoryResults.SurfaceTFT.moduleMap`
* `FieldTheoryResults.SurfaceTFT.exists_descended`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple Bundle
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The correspondences of tuples of perfect stacks over `S`. -/
abbrev correspondences (S : Prestack k) : SSet.{u + 2} :=
  spanDiagramsOver (sheaves S) PointedTuple.toFinPtd

/-- The map of correspondences to pointed finite sets. -/
abbrev correspondencesProj (S : Prestack k) : correspondences S ⟶ NFin.{u + 2} :=
  spanDiagramsOver.proj (sheaves S) PointedTuple.toFinPtd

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

include hΦ hpure in
/-- The units are a map of infinity-operads. -/
theorem isOperadMap_unitsValue : IsOperadMap (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1}
    (spanDiagramsOver.units (isTerminalBasePoint hS) (isAdmissible_units hS) ≫ Φ) :=
  spanDiagramsOver.isOperadMap_units (isTerminalBasePoint hS) Φ hpure hΦ (isAdmissible_units hS)

/-- The algebra of the units: sheaves on the base. -/
abbrev baseAlgebra :
    (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) _⦋0⦌ :=
  algebraOfOperadMap (isOperadMap_unitsValue hS Φ hΦ hpure)

/-- The modules over the sheaves on the base, over pointed finite sets. -/
abbrev baseProj :
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}) ⟶ NFin.{u + 2} :=
  commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure)

/-- The map from correspondences to modules over the sheaves on the base. -/
abbrev moduleMap : correspondences S ⟶
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}) :=
  spanDiagramsOver.toModules (isTerminalBasePoint hS) (isAdmissible_units hS)
    (isAdmissible_pushDiagram hS) Φ hΦ
    (spanDiagramsOver.isCoCartesianEdge_push_degenerate (isTerminalBasePoint hS) Φ hpure
      (isAdmissible_pushDiagram hS))
    (isOperadMap_unitsValue hS Φ hΦ hpure)

/-- The forward edges of products over `S` over a fold of two points are coCartesian. -/
def SendsProductsToCoCartesian : Prop :=
  ∀ {Y Z : PointedTuple (PerfectOver S)} (g : Y ⟶ Z) (i₁ i₂ : Fin Y.index.card)
    (j : Fin Z.index.card) (h₁ : g.index i₁ = some j) (h₂ : g.index i₂ = some j),
      i₁ ≠ i₂ → (∀ i, i = i₁ ∨ i = i₂) → (∀ j', j' = j) →
      IsProductOver (g.map i₁ j h₁).hom (g.map i₂ j h₂).hom →
        IsCoCartesianEdge (baseProj hS Φ hΦ hpure) ((moduleMap hS Φ hΦ hpure).app _
          (spanDiagramsOver.forward isAdmissible_forward (n := ⦋1⦌) (ComposableArrows.mk₁ g)))

variable (htr : commutativeModules.HasTransports PrLTensor.proj.{u, u + 1})

include htr in
/-- Modules over the sheaves on the base are symmetric monoidal. -/
theorem isSymmetricMonoidal_baseProj : IsSymmetricMonoidal (baseProj hS Φ hΦ hpure) := by
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  exact commutativeModulesOver.isSymmetricMonoidal_proj _ _
    (commutativeModules.isCoCartesianFibration_proj_of_transports htr)

variable {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

include hΦ₀ hΦF in
/-- Correspondences over invertible maps of positions with equivalences for entries are inverted
by the map to modules. -/
theorem isInvertibleEdge_moduleMap (e : (correspondences S) _⦋1⦌)
    (he : ∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y),
      IsIso (PointedTuple.toFinPtd.map (e.1.1.1.map (homOfLE h))))
    (hent : spanDiagramsOver.HasEntriesIn
      ((equivalencesOver S).inverseImage (isPerfectOver S).ι) e) :
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}).IsInvertibleEdge ((moduleMap hS Φ hΦ hpure).app _ e) := by
  obtain ⟨hc⟩ := nonempty_tupleComparison_tupleSheaves
    (isCoCartesianFamily_simplicialModuleFamilyProj k)
  refine spanDiagramsOver.isInvertibleEdge_toModules quasicategory_sheaves
    (V := fun Y : PerfectOver S => sheavesObj (PerfectOver.isPerfectQC Y))
    (ev := fun Y => hc.eval ((PerfectOver.forget S).obj Y)) (fun Y => hc.eval_isEquivalence _)
    (hc.isEquivalence_piSSetLift_mapFunctor (PerfectOver.forget S)) hΦ₀ hΦ hΦF
    (isTerminalBasePoint hS) (isAdmissible_units hS) (isAdmissible_pushDiagram hS) _ _ e ?_
    fun h i j hij => isEquivalence_sheaves_map _ (hent h i j hij)
  let a : ComposableArrows FinPtd.{u + 2} 1 := (correspondencesProj S).app _ e
  have hiso : IsIso a.hom := by
    have e₁ := he (show SpanShape.point (0 : Fin 2) ≤ SpanShape.span from ⟨le_rfl, Fin.zero_le _⟩)
    have h2 := Functor.congr_hom e.2 (homOfLE
      (show SpanShape.point (0 : Fin 2) ≤ SpanShape.span from ⟨le_rfl, Fin.zero_le _⟩))
    change PointedTuple.toFinPtd.map _ = _ at h2
    rw [h2] at e₁
    have := (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 e₁)
    exact this
  have := hiso
  exact (congrArg NFin.{u + 2}.IsInvertibleEdge (ComposableArrows.mk₁_hom a)).mp
    ((isInvertibleEdge_iff_edge _).1 (InfinityCat.isInvertibleEdge_edgeMk_of_isIso a.hom))

variable {X : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
  {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The correspondences of mapping stacks of chains of bordisms. -/
abbrev chainMap : nerve (diagonalBordisms.{u} E).Elements ⟶ correspondences S :=
  chainCorrespondences f hX hS E (sheaves S) (isAdmissible_chains hS f hX E)

include hΦ₀ hΦF in
/-- The map of chains to modules inverts the operators that fix first vertices. -/
theorem isInvertibleEdge_chainMap (e : (nerve (diagonalBordisms.{u} E).Elements) _⦋1⦌)
    (he : FixesFirst _ e) :
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}).IsInvertibleEdge ((chainMap hS f hX E ≫ moduleMap hS Φ hΦ hpure).app _ e) := by
  obtain ⟨hc⟩ := nonempty_tupleComparison_tupleSheaves
    (isCoCartesianFamily_simplicialModuleFamilyProj k)
  exact isInvertibleEdge_chainCorrespondences_toModules f hX hS E (sheaves S)
    (fun g h => isEquivalence_sheaves_map g h) (isAdmissible_chains hS f hX E)
    quasicategory_sheaves
    (V := fun Y : PerfectOver S => sheavesObj (PerfectOver.isPerfectQC Y))
    (ev := fun Y => hc.eval ((PerfectOver.forget S).obj Y)) (fun Y => hc.eval_isEquivalence _)
    (hc.isEquivalence_piSSetLift_mapFunctor (PerfectOver.forget S)) hΦ₀ hΦ hΦF
    (isTerminalBasePoint hS) (isAdmissible_units hS) (isAdmissible_pushDiagram hS) _ _ e he

include hΦ₀ hΦF htr in
/-- **The descended map of the field theory.** -/
theorem exists_descended (hfold : SendsProductsToCoCartesian hS Φ hΦ hpure) :
    ∃ (H : diagonalBordisms.{u} E ⟶
        (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
          SSet.{u + 2}))
      (η : nerve (diagonalBordisms.{u} E).Elements ⊗ Δ[1] ⟶
        (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
          SSet.{u + 2})),
      ι₀ ≫ η = firstVertex _ ≫ H ∧ ι₁ ≫ η = chainMap hS f hX E ≫ moduleMap hS Φ hΦ hpure ∧
        H ≫ baseProj hS Φ hΦ hpure = diagonalBordisms.base.{u} E ∧
        η ≫ baseProj hS Φ hΦ hpure =
          fst _ _ ≫ firstVertex _ ≫ diagonalBordisms.base.{u} E ∧
        IsInvertibleTransformation η ∧
        gammaDiagonal.SendsPushesToCoCartesian (bordisms.{u} E) (baseProj hS Φ hΦ hpure) H ∧
        gammaDiagonal.SendsPathsToInvertible (bordisms.{u} E) H := by
  have : Quasicategory NFin.{u + 2} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 2}))
  have hq := isSymmetricMonoidal_baseProj hS Φ hΦ hpure htr
  have hin := hq.isCoCartesianFibration.1
  have hpin : InnerFibration PrLTensor.proj.{u, u + 1} :=
    (PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1}
      hasUniversalObject.{u}).isCoCartesianFibration.1
  have := quasicategory_of_innerFibration (baseProj hS Φ hΦ hpure)
  obtain ⟨H, η, η₀, η₁, hH, hηq, hη⟩ := exists_strict_descent
    (isIsofibration_of_isCoCartesianFibration hq.isCoCartesianFibration)
    (chainMap hS f hX E ≫ moduleMap hS Φ hΦ hpure)
    (isInvertibleEdge_chainMap hS Φ hΦ hpure hΦ₀ hΦF f hX E)
    ((Category.assoc _ _ _).trans ((congrArg (chainMap hS f hX E ≫ ·)
      (spanDiagramsOver.toModules_proj _ _ _ _ _ _ _)).trans
      (chainCorrespondences_proj f hX hS E (sheaves S) (isAdmissible_chains hS f hX E))))
  have hinv := fun e he hent => isInvertibleEdge_moduleMap hS Φ hΦ hpure hΦ₀ hΦF e he hent
  refine ⟨H, η, η₀, η₁, hH, hηq, hη, ?_, ?_⟩
  · exact sendsPushesToCoCartesian_descended f hX hS (isAdmissible_chains hS f hX E)
      (moduleMap hS Φ hΦ hpure) hinv η₀ η₁ hη isAdmissible_forward (isTerminalBasePoint hS) rfl
      (fun g hg hm => spanDiagramsOver.isCoCartesianEdge_toModules_forward_of_pure
        (isTerminalBasePoint hS) hpin Φ hpure hΦ _ _ _ _ isAdmissible_forward g hg hm)
      (fun g _ => spanDiagramsOver.isCoCartesianEdge_toModules_forward_units
        (isTerminalBasePoint hS) isAdmissible_forward _ Φ hΦ _ _ _ htr g)
      hfold hq hH
  · exact sendsPathsToInvertible_descended f hX hS (isAdmissible_chains hS f hX E)
      (moduleMap hS Φ hΦ hpure) hinv η₀ η₁ hη

end FieldTheoryResults.SurfaceTFT
