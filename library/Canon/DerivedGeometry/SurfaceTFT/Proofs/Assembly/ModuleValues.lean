import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.KernelEdges
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.PushPullValues
import Canon.DerivedGeometry.SurfaceTFT.Proofs.ChangeAlgebra
import Canon.DerivedGeometry.SurfaceTFT.Proofs.CircleValue.Classification
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations

/-!
# Push-pull in the category of the algebra of the units

Let a stack `Y` over `S` be equivalent over `S` to `M`.  In the category of the algebra of the
units a unit and the pushforward of the structure sheaf of `M` are a pair of an object and the
value at its image of a right adjoint of the forward correspondence to `Y`; read through
comparisons `ν` that turn correspondences into pull-push, they are such a pair for pullback along
the map from the units.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_unitsPair`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SpanShape
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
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
  {c₀ : catElements (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure)) ⟶
    (QCTensor S : SSet.{u + 1})}
  (hc₀ : IsClassifyingEquivalence (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure))
    (qcProj S) c₀)
  (hfwd : ∀ Y : PerfectOver S,
    ∃ c : catElements (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y)) ⟶
        (QCTensor (stackOf Y) : SSet.{u + 1}),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y))
          (qcProj (stackOf Y)) c ∧
        AreNaturallyEquivalentOver (qcProj (stackOf Y))
          (PrLTensor.algebraFunctor (forwardEdge hS Φ hΦ hpure Y) ≫
            PrLTensor.regularComparison (forwardAlgebra Φ hΦ hpure Y) c)
          (PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀ ≫
            qcPullback (Y.obj.hom : stackOf Y ⟶ S)))
  (ν : ∀ x, (CatInfty.obj ((Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product).app _ x)).obj ⟶
    (sheaves S).obj (x.1.1.1.obj firstPoint))
  (hν : ∀ x, InfinityCat.IsEquivalence (ν x))
  (hval : ∀ {x y : (correspondences S) _⦋0⦌} (e : Edge x y)
    {G : (sheaves S).obj (e.edge.1.1.1.obj span) ⟶ (sheaves S).obj (e.edge.1.1.1.obj (point 1))}
    {ε : (sheaves S).obj (e.edge.1.1.1.obj span) ⊗ Δ[1] ⟶
      (sheaves S).obj (e.edge.1.1.1.obj span)},
    ι₀ ≫ ε = G ≫ (sheaves S).map (e.edge.1.1.1.map (homOfLE point_one_le_span)) →
    ι₁ ≫ ε = 𝟙 _ →
    (∀ d, IsTerminalArrow ((sheaves S).map (e.edge.1.1.1.map (homOfLE point_one_le_span)))
      (G.app _ d) (homotopyTrace ε d)) →
    AreNaturallyEquivalent
      ((CatInfty.functor (e.map (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product))).hom ≫ ν y)
      (ν x ≫ (sheaves S).map (eqToHom (spanDiagramsOver.src_firstPoint e) ≫
        e.edge.1.1.1.map (homOfLE firstPoint_le_span)) ≫ G ≫
          (sheaves S).map (eqToHom (spanDiagramsOver.tgt_point e))))

/-- The vertex of a tuple, as a forward correspondence. -/
abbrev forwardVertex (P : PointedTuple (PerfectOver S)) : (correspondences S) _⦋0⦌ :=
  (spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S))).app _
    (ComposableArrows.mk₀ P)

include hval in
/-- Along a forward correspondence the comparisons are natural for the map of tuples. -/
theorem areNaturallyEquivalent_forwardEdge {P Q : PointedTuple (PerfectOver S)} (g : P ⟶ Q)
    (a : Edge (X := correspondences S) (forwardVertex P) (forwardVertex Q))
    (ha : a.edge = (spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S))).app
      (op ⦋1⦌) (ComposableArrows.mk₁ g)) :
    AreNaturallyEquivalent
      ((CatInfty.functor (a.map (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product))).hom ≫
        ν (forwardVertex Q))
      (ν (forwardVertex P) ≫ (sheaves S).map g) := by
  obtain ⟨s, hs, ht⟩ := a
  dsimp only at ha
  subst ha
  let e : Edge (X := correspondences S) (forwardVertex P) (forwardVertex Q) :=
    Edge.mk _ hs ht
  let b := e.edge.1.1.1.map (homOfLE point_one_le_span)
  have hb : IsIso b := by
    change IsIso ((ComposableArrows.mk₁ g).map (𝟙 (1 : Fin 2)))
    rw [(ComposableArrows.mk₁ g).map_id]
    infer_instance
  have := quasicategory_sheaves (S := S) (e.edge.1.1.1.obj span)
  have := quasicategory_sheaves (S := S) (e.edge.1.1.1.obj (point 1))
  have hex := e.edge.1.1.2.terminal point_one_le_span (x := point 1) rfl
  have hv := hval e (G := (sheaves S).map (inv b)) (ε := fst _ _)
    ((lift_fst _ _).trans (((sheaves S).map_id _).symm.trans
      ((congrArg (sheaves S).map (IsIso.inv_hom_id b).symm).trans ((sheaves S).map_comp _ _))))
    (lift_fst _ _) (fun d => by
      have h := InfinityCat.isTerminalArrow_of_isIso ((sheaves S).map b) hex d
      rw [← Functor.map_inv] at h
      refine (congrArg (IsTerminalArrow _ _) ?_).mp h
      exact ((congrArg (homotopyTrace · d) (Category.comp_id (fst _ Δ[1]))).symm.trans
        (homotopyTrace_fst (𝟙 _) d)).symm)
  have := quasicategory_sheaves (S := S) ((forwardVertex Q).1.1.1.obj firstPoint)
  have : Quasicategory (CatInfty.obj
      ((Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product).app _ (forwardVertex P))).obj :=
    (CatInfty.obj _).property
  refine hv.trans ((congrArg (AreNaturallyEquivalent · _) ?_).mpr (areNaturallyEquivalent_refl _))
  refine congrArg (ν (forwardVertex P) ≫ ·) ?_
  rw [← (sheaves S).map_comp, ← (sheaves S).map_comp]
  refine congrArg (sheaves S).map ?_
  have hi : inv b = eqToHom rfl := IsIso.inv_eq_of_hom_inv_id ((Category.comp_id _).trans
    ((ComposableArrows.mk₁ g).map_id 1))
  rw [hi]
  simp only [eqToHom_refl]
  change (𝟙 P ≫ g) ≫ 𝟙 Q = g
  rw [Category.id_comp, Category.comp_id]

include hc₀ hfwd hν hval in
/-- **A unit and the pushforward of the structure sheaf, in the category of the algebra of the
units.** -/
theorem exists_unitsPair {M : Prestack k} (π : M ⟶ S) {P : PointedTuple (PerfectOver S)}
    (hP : P.index = FinPtd.of.{u + 2} 1) (r : Fin P.index.card)
    (φ : Over.mk π ⟶ (P.obj r).obj)
    (hφ : IsEquivalenceOver M.obj.hom (P.obj r).obj.left.obj.hom φ.left.hom.left)
    (u : unitTuple hS ⟶ P) (hu : IsIso (toFinPtd.map u)) :
    ∃ (x y : (PrLTensor.moduleCategory (baseAlgebra hS Φ hΦ hpure)
        (regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure))) _⦋0⦌)
      (s : (QC S : SSet.{u + 1}) _⦋0⦌),
      IsUnitVertex (qcProj S)
          ((PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀).app _ x) ∧
        IsUnitAdjointValue (qcPullback π) (qcPullback_proj π) s ∧
        SSet.VertexIso (QCTensor S : SSet.{u + 1})
          ((PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀).app _ y) s.1 ∧
        RepresentsImage ((sheaves S).map u) ((ν (forwardVertex (unitTuple hS))).app _ x)
          ((ν (forwardVertex (unitTuple hS))).app _ y) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P.obj r := ⟨_, rfl⟩
  have hPY := exists_eq_constant hP r
  rw [← hY] at hPY
  subst hPY
  rw [units_hom_eq hS u hu]
  obtain ⟨O, s, hO, hs, hrep⟩ := exists_pushPullValue hS π (Y := Y) φ hφ
  obtain ⟨c, hc, hcY⟩ := hfwd Y
  obtain ⟨φ₀, hφ₀, hφ₀ι⟩ := PrLTensor.exists_isEquivalence_regularComparison hc₀
  obtain ⟨φ₁, hφ₁, hφ₁ι⟩ := PrLTensor.exists_isEquivalence_regularComparison hc
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hqS := isSymmetricMonoidal_qcProj hq S
  have := hqS.isCoCartesianFibration.1
  have := (isSymmetricMonoidal_qcProj hq (stackOf Y)).isCoCartesianFibration.1
  have : Quasicategory (QC S : SSet.{u + 1}) := (underlyingQCat (qcMonoidal hq S)).property
  have : Quasicategory (QC (stackOf Y) : SSet.{u + 1}) :=
    (underlyingQCat (qcMonoidal hq (stackOf Y))).property
  let Fg := underlyingMap (qcPullback (Y.obj.hom : stackOf Y ⟶ S)) (qcPullback_proj _)
  let a := PrLTensor.algebraFunctor (forwardEdge hS Φ hΦ hpure Y)
  -- the square of the comparisons
  have hsq : AreNaturallyEquivalent (a ≫ φ₁) (φ₀ ≫ Fg) := by
    obtain ⟨U, u₀, u₁, hU, hUi⟩ := hcY.exists_invertibleTransformation
    refine areNaturallyEquivalent_fibre U ?_ ?_
      (hU.trans ((congrArg (fst _ _ ≫ ·) ?_).trans (comp_const _ _))) hUi
    · exact u₀.trans ((congrArg (a ≫ ·) hφ₁ι).symm.trans (Category.assoc _ _ _).symm)
    · refine u₁.trans ((congrArg (· ≫ _) hφ₀ι).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (φ₀ ≫ ·) (underlyingMap_ι _ _)).symm.trans (Category.assoc _ _ _).symm)))
    · rw [Category.assoc, regularComparison_comp_proj hc, comp_const]
  obtain ⟨x, hx⟩ := exists_vertexIso_app hφ₀ O
  obtain ⟨y, hy⟩ := exists_vertexIso_app hφ₀ s
  have hcat : ∀ (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌) m, Quasicategory (PrLTensor.moduleCategory A m) :=
    fun A m => (CatInfty.obj _).property
  have h₁ : RepresentsImage a x y := representsImage_of_square' hφ₀ hφ₁ hsq
    (representsImage_congr (Nonempty.map Iso.symm hx) (Nonempty.map Iso.symm hy) hrep)
  -- the comparisons of correspondences
  let U₁ := forwardVertex (unitTuple hS)
  let U₂ := forwardVertex ((PointedTuple.constant 1).obj (op Y))
  let g := (PointedTuple.constant 1).map ((isTerminalBasePoint hS).from Y).op
  let e : Edge (X := correspondences S) U₁ U₂ :=
    (nerve.edgeMk g).map (spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)))
  have hnat := areNaturallyEquivalent_forwardEdge Φ ν hval g e rfl
  have hy₂ : PrLTensor.moduleCategory (forwardAlgebra Φ hΦ hpure Y)
      (regularModule PrLTensor.proj.{u, u + 1} (forwardAlgebra Φ hΦ hpure Y)) =
        (CatInfty.obj ((Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product).app _ U₂)).obj := by
    refine (PrLTensor.obj_forgetAlgebra _).symm.trans ?_
    exact congrArg (fun z => (CatInfty.obj
      ((PrLTensor.inclusion ≫ CatInftyTimes.product).app _ z)).obj)
        ((evalVertex_homVertexEquiv _ _).trans rfl)
  have hy₁ : PrLTensor.moduleCategory (baseAlgebra hS Φ hΦ hpure)
      (regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure)) =
        (CatInfty.obj ((Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product).app _ U₁)).obj := rfl
  have key := algebraFunctor_comp_eqToHom (forwardEdge hS Φ hΦ hpure Y)
    (e.map (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product))
    (forwardEdge_forgetAlgebra hS Φ hΦ hpure Y) hy₁ hy₂
  have := fun x => (CatInfty.obj ((Φ ≫ PrLTensor.inclusion ≫
    CatInftyTimes.product).app (op ⦋0⦌) x)).property
  have := quasicategory_sheaves (S := S) (U₁.1.1.1.obj firstPoint)
  have := quasicategory_sheaves (S := S) (U₂.1.1.1.obj firstPoint)
  have h₂ : RepresentsImage ((sheaves S).map g) ((ν U₁).app _ x) ((ν U₁).app _ y) := by
    refine representsImage_of_square (a := eqToHom hy₁ ≫ ν U₁) (b := eqToHom hy₂ ≫ ν U₂)
      ((isEquivalence_of_isIso _).comp (hν U₁)) ((isEquivalence_of_isIso _).comp (hν U₂)) ?_ h₁
    refine (congrArg (AreNaturallyEquivalent · _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ν U₂) key).trans (Category.assoc _ _ _)))).mpr ?_
    exact (congrArg (AreNaturallyEquivalent _) (Category.assoc _ _ _).symm).mp
      (hnat.comp_left (eqToHom hy₁))
  refine ⟨x, y, s, ?_, hs, ?_, h₂⟩
  · obtain ⟨i⟩ := hx
    obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq i.hom
    refine (congrArg (IsUnitVertex (qcProj S)) ?_).mp (IsUnitVertex.of_isInvertibleEdge
      hqS.isCoCartesianFibration.1 hO (f := ε) ((isInvertibleEdge_iff_edge ε).2
        ((isInvertibleEdge_iff_isIso_homMk ε).2
          (by rw [hε]; exact ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩))))
    exact ConcreteCategory.congr_hom (congr_app hφ₀ι (op ⦋0⦌)) x
  · rw [← ConcreteCategory.congr_hom (congr_app hφ₀ι (op ⦋0⦌)) y]
    exact Nonempty.map (hoFunctor.map (InfinityCat.underlying (qcProj S)).ι).toFunctor.mapIso hy

end FieldTheoryResults.SurfaceTFT
