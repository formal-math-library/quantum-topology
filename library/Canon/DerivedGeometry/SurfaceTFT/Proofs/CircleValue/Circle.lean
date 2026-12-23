import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectInvariance
import Canon.Bridge.Proofs.IntegralTransform.Surface.ValueStacks
import Canon.DerivedGeometry.SurfaceTFT.Proofs.CircleValue.Classification
import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.BaseChangeColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.RestrictionValue
import Canon.Lemmas.InfinityCat.CommutativeModules.Restriction

/-!
# The value of the field theory at a circle

The descended map of the field theory takes the object of a circle to the restriction, to the
sheaves on the base, of the regular module of the algebra of the loop stack, and this algebra
classifies the sheaves on the loop stack compatibly with pullback from the base.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld
centers*, Proposition 6.3.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_circleValue`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple Bundle
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT HigherBord

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- A tuple at one position is the tuple of its entry. -/
theorem exists_eq_single {C : Type*} (Y : PointedTuple C) (h : Y.index = FinPtd.of 1) :
    ∃ r : Fin Y.index.card, Y = ⟨FinPtd.of 1, fun _ => Y.obj r⟩ := by
  obtain ⟨i, o⟩ := Y
  obtain rfl : i = FinPtd.of 1 := h
  exact ⟨(0 : Fin 1), congrArg (PointedTuple.mk _)
    (funext fun j => congrArg o (Subsingleton.elim (α := Fin 1) _ _))⟩

/-- A composite with a given value, at a vertex. -/
theorem app_app_of_comp_eq {A B C : SSet.{u}} {α : A ⟶ B} {β : B ⟶ C} {γ : A ⟶ C}
    (h : α ≫ β = γ) (v : A _⦋0⦌) : β.app _ (α.app _ v) = γ.app _ v := by
  subst h
  rfl

/-- The component of an invertible transformation over the base joins the values in the fibre. -/
theorem vertexIso_of_component {C Z B : SSet.{u}} {p : Z ⟶ B} [InnerFibration p]
    {η : C ⊗ Δ[1] ⟶ Z} {F G : C ⟶ Z} (h₀ : ι₀ ≫ η = F) (h₁ : ι₁ ≫ η = G) {b : C ⟶ B}
    (hq : η ≫ p = fst _ _ ≫ b) (hη : IsInvertibleTransformation η) {v : C _⦋0⦌} {s : B _⦋0⦌}
    (hs : b.app _ v = s) {x y : (InfinityCat.fibre p s : SSet.{u}) _⦋0⦌}
    (hx : x.1 = F.app _ v) (hy : y.1 = G.app _ v) :
    SSet.VertexIso (InfinityCat.fibre p s : SSet.{u}) x y := by
  let a := MapEdge.component η h₀ h₁ v
  let f : Edge x.1 y.1 := Edge.mk a.edge (a.src_eq.trans hx.symm) (a.tgt_eq.trans hy.symm)
  have hf : p.app _ f.edge = B.σ 0 s := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hq, ← hs]
    exact component_fst_comp b v
  obtain ⟨e, he, hi⟩ := exists_invertible_fibre_edge
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' a.edge) (f' := f) rfl (hη v)) hf
  exact nonempty_hoIso_of_edge
    (Edge.mk e (Subtype.ext ((congrArg (Z.δ 1) he).trans f.src_eq))
      (Subtype.ext ((congrArg (Z.δ 0) he).trans f.tgt_eq)))
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl hi)

/-- A diagram of intervals in one point is constant. -/
theorem spanShape_functor_eq_const {D : Type*} [Category D] (G : SpanShape.{u} 0 ⥤ D) (Y : D)
    (h : G.obj (SpanShape.point 0) = Y) :
    G = SpanShape.lastFunctor 0 ⋙ ComposableArrows.mk₀ Y := by
  have hz : ∀ z : SpanShape.{u} 0, z = SpanShape.point 0 := fun ⟨a, b, _⟩ => by
    obtain rfl : a = 0 := Fin.ext (by omega)
    obtain rfl : b = 0 := Fin.ext (by omega)
    rfl
  refine CategoryTheory.Functor.ext (fun z => (congrArg G.obj (hz z)).trans h) fun a b f => ?_
  obtain rfl : a = b := (hz a).trans (hz b).symm
  obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
  rw [G.map_id, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, eqToHom_trans, eqToHom_refl]

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The forward correspondence of an equivalence between single entries has equivalences for
entries. -/
theorem hasEntriesIn_entryEdge {X₀ Y : PerfectOver S} (e : Y ⟶ X₀)
    (he : equivalencesOver S e.hom) :
    spanDiagramsOver.HasEntriesIn ((equivalencesOver S).inverseImage (isPerfectOver S).ι)
      (spanDiagramsOver.entryEdge (isAdmissible_forward (S := S)) e) := by
  have key : ∀ {p q : Fin 2} (φ : p ⟶ q) (i) (j)
      (hij : ((ComposableArrows.mk₁ ((PointedTuple.constant 1).map e.op)).map φ).index i = some j),
      equivalencesOver S
        (((ComposableArrows.mk₁ ((PointedTuple.constant 1).map e.op)).map φ).map i j hij).hom := by
    have hid : ∀ (W : PointedTuple (PerfectOver S)) (g : W ⟶ W), g = 𝟙 W → ∀ i j
        (hij : g.index i = some j), equivalencesOver S (g.map i j hij).hom := by
      rintro W _ rfl i j hij
      obtain rfl : i = j := Option.some.inj hij
      exact (equivalencesOver S).id_mem _
    intro p q φ i j hij
    fin_cases p <;> fin_cases q
    · exact hid _ _ ((congrArg _ (Subsingleton.elim φ (𝟙 _))).trans
        (CategoryTheory.Functor.map_id _ _)) i j hij
    · exact he
    · exact absurd (leOfHom φ) (by decide)
    · exact hid _ _ ((congrArg _ (Subsingleton.elim φ (𝟙 _))).trans
        (CategoryTheory.Functor.map_id _ _)) i j hij
  exact fun {x y} h i j hij => key ((SpanShape.lastFunctor 1).map (homOfLE h)) i j hij

variable (hS : IsPerfectQC S)
  (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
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

include hΦ hΦ₀ hΦF in
/-- An equivalence over `S` gives an edge of forward correspondences that is inverted. -/
theorem isInvertibleEdge_entryEdge {X₀ Y : PerfectOver S} (e : Y ⟶ X₀)
    (he : equivalencesOver S e.hom) :
    IsInvertibleEdge (Edge.mk' (Φ.app _
      (spanDiagramsOver.entryEdge (isAdmissible_forward (S := S)) e))) := by
  obtain ⟨hc⟩ := nonempty_tupleComparison_tupleSheaves
    (isCoCartesianFamily_simplicialModuleFamilyProj k)
  refine (isInvertibleEdge_iff_edge _).2 (spanDiagramsOver.isInvertibleEdge_lift
    quasicategory_sheaves
    (V := fun Y : PerfectOver S => sheavesObj (PerfectOver.isPerfectQC Y))
    (ev := fun Y => hc.eval ((PerfectOver.forget S).obj Y)) (fun Y => hc.eval_isEquivalence _)
    (hc.isEquivalence_piSSetLift_mapFunctor (PerfectOver.forget S)) hΦ₀ hΦ hΦF _ ?_
    fun {x y} h i j hij => isEquivalence_sheaves_map _ (hasEntriesIn_entryEdge e he h i j hij))
  let g := toFinPtd.map ((PointedTuple.constant (C := PerfectOver S) 1).map e.op)
  have : IsIso g := inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u + 2} 1)))
  refine (congrArg NFin.{u + 2}.IsInvertibleEdge ?_).mp
    ((isInvertibleEdge_iff_edge _).1 (InfinityCat.isInvertibleEdge_edgeMk_of_isIso g))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {X : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
  {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

omit [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- The first vertex of the chain of an object is its value cell. -/
theorem firstVertex_vertexChain [FiberBundle (EuclideanSpace ℝ (Fin 2)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] (p : (bordisms.{u} E).obj (1 : ℕ) |>.Obj) :
    (firstVertex (diagonalBordisms.{u} E)).app _ (vertexChain E p) =
      valueCell E (K := op (HigherCat.zeroIndex 1)) p :=
  (congrArg (fun θ => (diagonalBordisms.{u} E).map θ
      (valueCell E (K := op (HigherCat.zeroIndex 1)) p))
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))).trans
    ((diagonalBordisms.{u} E).map_id_apply _ _)

variable (p : HigherCat.NUpleSimplicialSpace.Obj
  ((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1)).obj (1 : ℕ)))

/-- **The correspondence at a circle** is the single entry of a stack equivalent to the loop
stack. -/
theorem exists_chainMap_circle (hp : IsCircleObject p)
    (hbase : (diagonalBordisms.base.{u} E).app _
      ((firstVertex (diagonalBordisms.{u} E)).app _ (vertexChain E (ULift.up p))) =
        NFin.pt.{u + 2} 1) :
    ∃ (Y X₀ : PerfectOver S) (e : Y ⟶ X₀), Y.obj = Over.mk (loopStackOver.proj f) ∧
      equivalencesOver S e.hom ∧
      (chainMap hS f hX E).app _ (vertexChain E (ULift.up p)) =
        spanDiagramsOver.singleVertex isAdmissible_forward X₀ := by
  let v := vertexChain.{u} E (ULift.up p)
  let D := elementsDiagram f hX hS E v
  have hD : (D.obj (SpanShape.point 0)).index = FinPtd.of.{u + 2} 1 := by
    refine (congrArg (fun G : SpanShape.{u + 1} 0 ⥤ FinPtd.{u + 2} => G.obj (SpanShape.point 0))
      (elementsDiagram_firstVertexPositions f hX hS E v)).trans ?_
    exact congrArg (fun a : ComposableArrows FinPtd.{u + 2} 0 => a.obj 0) hbase
  obtain ⟨r, hr⟩ := exists_eq_single _ hD
  let X₀ := (D.obj (SpanShape.point 0)).obj r
  obtain ⟨φ, hφ⟩ := exists_isEquivalenceOver_vertexChain_circle f hX hS p hp (SpanShape.point 0) r
  let Y : PerfectOver S := ⟨Over.mk (loopStackOver.proj f),
    IsPerfectQC.of_isEquivalenceOver
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj φ.left hφ
      X₀.property⟩
  exact ⟨Y, X₀, ObjectProperty.homMk φ, rfl, hφ,
    Subtype.ext (Prod.ext (Subtype.ext (spanShape_functor_eq_const D _ hr))
      ((show (firstVertexPositions E).app _ v = NFin.pt.{u + 2} 1 from hbase).trans
        (ComposableArrows.ext₀ rfl)))⟩

omit p in
include hΦ₀ hΦF in
/-- The module of one entry equivalent to `Y` is the restricted regular module of `Y`. -/
theorem vertexIso_moduleMap_singleVertex {X₀ Y : PerfectOver S} (e : Y ⟶ X₀)
    (he : equivalencesOver S e.hom)
    {R : (InfinityCat.underlying (commutativeModulesOver.proj
          PrLTensor.proj.{u, u + 1} (forwardAlgebra Φ hΦ hpure Y)) : SSet.{u + 2}) ⟶
        InfinityCat.underlying (baseProj hS Φ hΦ hpure)}
    (hR : IsModuleRestriction PrLTensor.proj.{u, u + 1} (forwardEdge hS Φ hΦ hpure Y) R)
    (m : (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}) _⦋0⦌)
    (hm : m.1 = (moduleMap hS Φ hΦ hpure).app _
      (spanDiagramsOver.singleVertex isAdmissible_forward X₀)) :
    SSet.VertexIso (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2})
      (R.app _ (regularModule PrLTensor.proj.{u, u + 1} (forwardAlgebra Φ hΦ hpure Y))) m := by
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  obtain ⟨d, hda, hdp, hdi⟩ := spanDiagramsOver.exists_edge_toModules_everywhere
    (isTerminalBasePoint hS) isAdmissible_forward Φ hΦ hpure (isAdmissible_pushDiagram hS)
    (isAdmissible_units hS)
    (spanDiagramsOver.isCoCartesianEdge_push_degenerate (isTerminalBasePoint hS) Φ hpure
      (isAdmissible_pushDiagram hS))
    (isOperadMap_unitsValue hS Φ hΦ hpure) e (isInvertibleEdge_entryEdge Φ hΦ hΦ₀ hΦF e he)
  exact hR.vertexIso_app_of_edge
    (Edge.mk d.edge (d.src_eq.trans (congrArg Subtype.val hm).symm) d.tgt_eq) hda hdp
    (isInvertibleEdge_of_edge_eq
      (f := d.map (commutativeModules.forget PrLTensor.proj.{u, u + 1})) rfl hdi)

include hΦ₀ hΦF in
/-- **The value at a circle.** -/
theorem exists_circleValue
    {H : diagonalBordisms.{u} E ⟶
      (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
        SSet.{u + 2})}
    {η : nerve (diagonalBordisms.{u} E).Elements ⊗ Δ[1] ⟶
      (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
        SSet.{u + 2})}
    (η₀ : ι₀ ≫ η = firstVertex _ ≫ H)
    (η₁ : ι₁ ≫ η = chainMap hS f hX E ≫ moduleMap hS Φ hΦ hpure)
    (ηq : η ≫ baseProj hS Φ hΦ hpure = fst _ _ ≫ firstVertex _ ≫ diagonalBordisms.base.{u} E)
    (hη : IsInvertibleTransformation η)
    {c₀ : catElements (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure)) ⟶
      (QCTensor S : SSet.{u + 1})}
    (hc₀ : ∀ Y : PerfectOver S,
      ∃ c : catElements (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y)) ⟶
          (QCTensor (stackOf Y) : SSet.{u + 1}),
        IsClassifyingEquivalence (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y))
            (qcProj (stackOf Y)) c ∧
          AreNaturallyEquivalentOver (qcProj (stackOf Y))
            (PrLTensor.algebraFunctor (forwardEdge hS Φ hΦ hpure Y) ≫
              PrLTensor.regularComparison (forwardAlgebra Φ hΦ hpure Y) c)
            (PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀ ≫
              qcPullback (Y.obj.hom : stackOf Y ⟶ S)))
    (hp : IsCircleObject p)
    (m : (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}) _⦋0⦌)
    (hm : m.1 = H.app _ (valueCell E (K := op (HigherCat.zeroIndex 1)) (ULift.up p))) :
    ∃ (A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
          SSet.{u + 2}) _⦋0⦌)
      (c' : catElements (PrLTensor.algebraDiagram A') ⟶
          (QCTensor (loopStackOver f) : SSet.{u + 1}))
      (h : SSet.Edge (baseAlgebra hS Φ hΦ hpure) A')
      (R : (InfinityCat.underlying (commutativeModulesOver.proj
            PrLTensor.proj.{u, u + 1} A') : SSet.{u + 2}) ⟶
          InfinityCat.underlying (baseProj hS Φ hΦ hpure)),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram A') (qcProj (loopStackOver f)) c' ∧
        AreNaturallyEquivalentOver (qcProj (loopStackOver f))
          (PrLTensor.algebraFunctor h ≫ PrLTensor.regularComparison A' c')
          (PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀ ≫
            qcPullback (loopStackOver.proj f)) ∧
        IsModuleRestriction PrLTensor.proj.{u, u + 1} h R ∧
        SSet.VertexIso (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}) m
          (R.app _ (regularModule PrLTensor.proj.{u, u + 1} A')) := by
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  let v := vertexChain.{u} E (ULift.up p)
  have hηv : η ≫ baseProj hS Φ hΦ hpure =
      fst _ _ ≫ firstVertex (diagonalBordisms.{u} E) ≫ diagonalBordisms.base.{u} E := ηq
  have hH : (firstVertex (diagonalBordisms.{u} E) ≫ H) ≫ baseProj hS Φ hΦ hpure =
      firstVertex (diagonalBordisms.{u} E) ≫ diagonalBordisms.base.{u} E := by
    rw [← η₀, Category.assoc, hηv, ι₀_fst_assoc]
  have hC : (chainMap hS f hX E ≫ moduleMap hS Φ hΦ hpure) ≫ baseProj hS Φ hΦ hpure =
      firstVertex (diagonalBordisms.{u} E) ≫ diagonalBordisms.base.{u} E := by
    rw [← η₁, Category.assoc, hηv, ι₁_fst_assoc]
  have hm' : m.1 = (firstVertex (diagonalBordisms.{u} E) ≫ H).app _ v :=
    hm.trans ((congrArg (fun w => H.app _ w)
      (firstVertex_vertexChain E (ULift.up p)).symm).trans
        (app_app_of_comp_eq rfl v))
  have hbv : (firstVertex (diagonalBordisms.{u} E) ≫ diagonalBordisms.base.{u} E).app _ v =
      NFin.pt.{u + 2} 1 :=
    ((app_app_of_comp_eq hH v).symm.trans
      (congrArg (fun w => (baseProj hS Φ hΦ hpure).app _ w) hm'.symm)).trans
        ((vertex_mem_fibre_iff (baseProj hS Φ hΦ hpure) _ m.1).1 m.2)
  have hbase := (app_app_of_comp_eq (α := firstVertex (diagonalBordisms.{u} E))
    (β := diagonalBordisms.base.{u} E) rfl v).trans hbv
  obtain ⟨⟨L, hL⟩, X₀, e, rfl, he, hsingle⟩ := exists_chainMap_circle hS f hX E p hp hbase
  let Y : PerfectOver S := ⟨Over.mk (loopStackOver.proj f), hL⟩
  obtain ⟨c', hc', hcomp⟩ := hc₀ Y
  obtain ⟨R, hR⟩ := commutativeModules.exists_isModuleRestriction (forwardEdge hS Φ hΦ hpure Y)
  refine ⟨forwardAlgebra Φ hΦ hpure Y, c', forwardEdge hS Φ hΦ hpure Y, R, hc', hcomp, hR, ?_⟩
  let m₁ : (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}) _⦋0⦌ :=
    ⟨_, (vertex_mem_fibre_iff (baseProj hS Φ hΦ hpure) _ _).2
      ((app_app_of_comp_eq hC v).trans hbv)⟩
  have : InnerFibration (baseProj hS Φ hΦ hpure) :=
    Straightening.innerFibration_of_isPullback (commutativeModulesOver.isPullback_proj _ _)
      (commutativeModules.innerFibration_proj _)
  obtain ⟨i⟩ := vertexIso_of_component η₀ η₁ hηv hη (y := m₁) hbv hm' rfl
  obtain ⟨j⟩ := vertexIso_moduleMap_singleVertex hS Φ hΦ hpure hΦ₀ hΦF e he hR m₁
    (congrArg ((moduleMap hS Φ hΦ hpure).app _) hsingle)
  exact ⟨i ≪≫ j.symm⟩

end FieldTheoryResults.SurfaceTFT

end
