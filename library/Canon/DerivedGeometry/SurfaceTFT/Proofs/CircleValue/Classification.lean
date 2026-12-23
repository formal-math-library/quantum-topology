import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.BaseAlgebra
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Descent
import Canon.DerivedGeometry.SurfaceTFT.Proofs.CircleValue.ConstantTuples
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.SpanDiagram.SingleModule

/-!
# The algebras of constant tuples classify sheaves

A map from correspondences to presentable infinity-categories that pulls forward sheaves sends
the constant tuples of a perfect stack `Y` over `S` to an algebra that classifies the sheaves on
`Y`.  These classifications can be chosen together so that the maps of algebras from the units
have pullback for underlying functor.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.forwardAlgebra`, `FieldTheoryResults.SurfaceTFT.forwardEdge`
* `FieldTheoryResults.SurfaceTFT.exists_forwardAlgebraComparison`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- The functors of two edges with the same simplex agree up to equalities of their ends. -/
theorem functor_hom_eq_of_edge_eq {x y x' y' : CatInfty.{u} _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (h : e.edge = e'.edge) (hx : (CatInfty.obj x).obj = (CatInfty.obj x').obj)
    (hy : (CatInfty.obj y').obj = (CatInfty.obj y).obj) :
    (CatInfty.functor e).hom = eqToHom hx ≫ (CatInfty.functor e').hom ≫ eqToHom hy := by
  obtain ⟨s, rfl, rfl⟩ := e
  obtain ⟨s', rfl, rfl⟩ := e'
  obtain rfl : s = s' := h
  simp

/-- A natural equivalence followed by a map into one fibre is one over the base. -/
theorem areNaturallyEquivalentOver_comp_of_const {C X D B : SSet.{u}} {q : D ⟶ B}
    [InnerFibration q] {s : B _⦋0⦌} {f g : C ⟶ X} (h : AreNaturallyEquivalent f g) (φ : X ⟶ D)
    (hφ : φ ≫ q = SSet.const s) : AreNaturallyEquivalentOver q (f ≫ φ) (g ≫ φ) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h.comp_right φ
  obtain ⟨K, k₀, k₁, hK⟩ := h
  refine areNaturallyEquivalentOver_of_transformation (K ≫ φ) (by rw [reassoc_of% k₀])
    (by rw [reassoc_of% k₁]) (by simp only [Category.assoc, hφ, comp_const]) fun x => ?_
  exact isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ K))).map φ) rfl ((hK x).map φ)

/-- Comparisons that agree with the maps of a square up to natural equivalence carry its top to
its bottom. -/
theorem areNaturallyEquivalentOver_of_square {B : SSet.{u}} {s : B _⦋0⦌}
    {M₀ M₁ P₀ P₁ Q₀ Q₁ Z₀ Z₁ : SSet.{u}} {q₀ : Z₀ ⟶ B} {q₁ : Z₁ ⟶ B}
    (hq₀ : IsCoCartesianFibration q₀) (hq₁ : IsCoCartesianFibration q₁)
    {h : M₀ ⟶ M₁} {e₀ : M₀ ⟶ P₀} {e₁ : M₁ ⟶ P₁} {F : P₀ ⟶ P₁} (he : h ≫ e₁ = e₀ ≫ F)
    {w₀ : P₀ ⟶ Q₀} {w₁ : P₁ ⟶ Q₁} {G : Q₀ ⟶ Q₁}
    (hw : AreNaturallyEquivalent (F ≫ w₁) (w₀ ≫ G))
    {a₀ : Q₀ ⟶ Z₀} {a₁ : Q₁ ⟶ Z₁} (ha₁ : a₁ ≫ q₁ = SSet.const s) {P : Z₀ ⟶ Z₁}
    (ha : G ≫ a₁ = a₀ ≫ P) (hP : P ≫ q₁ = q₀) {r₀ : M₀ ⟶ Z₀} {r₁ : M₁ ⟶ Z₁}
    (hr₀ : AreNaturallyEquivalentOver q₀ r₀ (e₀ ≫ w₀ ≫ a₀))
    (hr₁ : AreNaturallyEquivalentOver q₁ r₁ (e₁ ≫ w₁ ≫ a₁)) :
    AreNaturallyEquivalentOver q₁ (h ≫ r₁) (r₀ ≫ P) := by
  have := hq₁.1
  have h₁ : h ≫ e₁ ≫ w₁ ≫ a₁ = e₀ ≫ (F ≫ w₁) ≫ a₁ := by
    rw [reassoc_of% he, Category.assoc]
  have h₂ : e₀ ≫ (w₀ ≫ G) ≫ a₁ = (e₀ ≫ w₀ ≫ a₀) ≫ P := by
    simp only [Category.assoc, ha]
  refine CatTransfer.areNaturallyEquivalentOver_trans hq₁
    (h₁ ▸ CatTransfer.areNaturallyEquivalentOver_comp_left h hr₁)
    (CatTransfer.areNaturallyEquivalentOver_trans hq₁
      (h₂ ▸ CatTransfer.areNaturallyEquivalentOver_comp_left e₀
        (areNaturallyEquivalentOver_comp_of_const hw a₁ ha₁))
      (CatTransfer.areNaturallyEquivalentOver_comp_right P hP
        (CatTransfer.areNaturallyEquivalentOver_symm hq₀ hr₀)))

/-- The functor of a map of algebras, read on an edge with the same simplex. -/
theorem algebraFunctor_comp_eqToHom
    {A A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌}
    (h : Edge A A') {x y : CatInfty.{u + 1} _⦋0⦌} (a : Edge x y)
    (ha : (h.map PrLTensor.forgetAlgebra).edge = a.edge)
    (hx : PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A) =
      (CatInfty.obj x).obj)
    (hy : PrLTensor.moduleCategory A' (regularModule PrLTensor.proj.{u, u + 1} A') =
      (CatInfty.obj y).obj) :
    PrLTensor.algebraFunctor h ≫ eqToHom hy = eqToHom hx ≫ (CatInfty.functor a).hom := by
  rw [PrLTensor.algebraFunctor, functor_hom_eq_of_edge_eq _ a ha
    ((PrLTensor.obj_forgetAlgebra A).trans hx)
    (hy.symm.trans (PrLTensor.obj_forgetAlgebra A').symm)]
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A classifying equivalence along an equality of diagrams. -/
theorem exists_regularComparison_eq
    {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌}
    {D : SSet.uliftFunctor.{u + 2, u + 1}.obj NFin.{u + 1} ⟶ CatInfty.{u + 1}}
    (e : PrLTensor.algebraDiagram A = D) {Z : SSet.{u + 1}} {q : Z ⟶ NFin.{u + 1}}
    {c : catElements D ⟶ Z} (hc : IsClassifyingEquivalence D q c) :
    ∃ (c' : catElements (PrLTensor.algebraDiagram A) ⟶ Z)
      (h : PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A) =
        (CatInfty.obj (D.app _ ⟨NFin.pt 1⟩)).obj),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram A) q c' ∧
        PrLTensor.regularComparison A c' =
          eqToHom h ≫ catElements.inclusion D (NFin.pt 1) ≫ c := by
  subst e
  exact ⟨c, rfl, hc, (Category.id_comp _).symm⟩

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

omit hS in
/-- The action of one entry is the evaluation. -/
theorem constantAction_eq_evalStack (Y : PerfectOver S) :
    constantAction Y = evalStack Y ≫ (QC (stackOf Y)).ι :=
  evalOne_ι (entryBase Y) (simplicialModuleFamilyProj k)

/-- The algebra of the constant tuples of `Y`. -/
abbrev forwardAlgebra (Y : PerfectOver S) :
    (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) _⦋0⦌ :=
  algebraOfOperadMap (spanDiagramsOver.isOperadMap_everywhere isAdmissible_forward Φ hpure hΦ Y)

/-- The map of algebras from the units to the constant tuples of `Y`. -/
abbrev forwardEdge (Y : PerfectOver S) :
    SSet.Edge (baseAlgebra hS Φ hΦ hpure) (forwardAlgebra Φ hΦ hpure Y) :=
  spanDiagramsOver.everywhereEdge (isTerminalBasePoint hS) isAdmissible_forward Φ hpure hΦ
    (isAdmissible_units hS) (isOperadMap_unitsValue hS Φ hΦ hpure) Y

/-- The map of algebras from the units has for underlying edge the forward correspondence of the
map to the base. -/
theorem forwardEdge_forgetAlgebra (Y : PerfectOver S) :
    ((forwardEdge hS Φ hΦ hpure Y).map PrLTensor.forgetAlgebra).edge =
      (spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫ Φ ≫
        PrLTensor.inclusion ≫ CatInftyTimes.product).app _
        (show (nerve (PointedTuple (PerfectOver S))) _⦋1⦌ from ComposableArrows.mk₁
          ((PointedTuple.constant 1).map ((isTerminalBasePoint hS).from Y).op)) := by
  refine congrArg ((PrLTensor.inclusion ≫ CatInftyTimes.product).app (op ⦋1⦌)) ?_
  refine (spanDiagramsOver.algebraEval_everywhereMap (isTerminalBasePoint hS) isAdmissible_forward
    Φ hpure hΦ Y (SSet.yonedaEquiv (𝟙 Δ[1]))
    ((SSet.const (NFin.pt.{u + 2} 1) : (Δ[1] : SSet.{u + 2}) ⟶ _).app _
      (SSet.yonedaEquiv (𝟙 Δ[1])))).trans (congrArg (Φ.app (op ⦋1⦌)) ?_)
  let a : ComposableArrows (FinPtd.{u + 2} × Fin (1 + 1)) 1 :=
    (KanExtension.timesJoin FinPtd.{u + 2} 1).app (op ⦋1⦌)
      ((SSet.const (NFin.pt.{u + 2} 1) : (Δ[1] : SSet.{u + 2}) ⟶ _).app _
        (SSet.yonedaEquiv (𝟙 Δ[1])), SSet.yonedaEquiv (𝟙 Δ[1]))
  have key : a ⋙ algebraTuples (isTerminalBasePoint hS) Y = ComposableArrows.mk₁
      ((PointedTuple.constant 1).map ((isTerminalBasePoint hS).from Y).op) := by
    have h₀ : levelEntry (basePoint hS) (basePoint hS) Y
        (nullMarked.obj (FinPtd.of.{u + 2} 1), (0 : Fin (1 + 1))) = fun _ => basePoint hS :=
      funext (levelEntry_nullMarked (basePoint hS) _)
    have h₁ : levelEntry (basePoint hS) (basePoint hS) Y
        (nullMarked.obj (FinPtd.of.{u + 2} 1), (1 : Fin (1 + 1))) = fun _ => Y :=
      funext fun j => levelEntry_one
        (a := (nullMarked.obj (FinPtd.of.{u + 2} 1), (1 : Fin (1 + 1))))
        (show (1 : Fin (1 + 1)) ≠ 0 by decide) j
    refine ComposableArrows.ext₁ (congrArg (PointedTuple.mk _) h₀)
      (congrArg (PointedTuple.mk _) h₁) ?_
    exact eqToHom_comp_eqToHom h₀ h₁ ((PointedTuple.constant 1).map _) _ rfl fun i j _ _ =>
      hom_ext_of_eq_one (isTerminalBasePoint hS) (congrFun h₀ i) _ _
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (SpanShape.lastFunctor 1 ⋙ ·) key))
    (congrArg (· ⋙ toFinPtd) key))

variable {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

include hΦ₀ hΦF in
/-- **The algebras of constant tuples classify sheaves**, compatibly with pullback from the
base, by one comparison of all forward correspondences. -/
theorem exists_forwardAlgebraComparison :
    ∃ v : ∀ x : (nerve (PointedTuple (PerfectOver S))) _⦋0⦌,
        (CatInfty.obj ((forwardMap Φ).app _ x)).obj ⟶
          (CatInfty.obj ((spanDiagramsOver.forwardDiagram
            (quasicategory_sheaves (S := S))).app _ x)).obj,
      (∀ x, InfinityCat.IsEquivalence (v x)) ∧
      (∀ {x y : (nerve (PointedTuple (PerfectOver S))) _⦋0⦌} (a : SSet.Edge x y),
        AreNaturallyEquivalent ((CatInfty.functor (a.map (forwardMap Φ))).hom ≫ v y)
          (v x ≫ (CatInfty.functor (a.map (spanDiagramsOver.forwardDiagram
            (quasicategory_sheaves (S := S))))).hom)) ∧
    ∃ c₀ : catElements (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure)) ⟶
        (QCTensor S : SSet.{u + 1}),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure))
          (qcProj S) c₀ ∧
        AreNaturallyEquivalentOver (qcProj S)
          (PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀)
          (v (unitVertex hS) ≫ evalStack (basePoint hS) ≫ (QC S).ι) ∧
        ∀ Y : PerfectOver S,
          ∃ c : catElements (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y)) ⟶
              (QCTensor (stackOf Y) : SSet.{u + 1}),
            IsClassifyingEquivalence (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y))
                (qcProj (stackOf Y)) c ∧
              AreNaturallyEquivalentOver (qcProj (stackOf Y))
                (PrLTensor.algebraFunctor (forwardEdge hS Φ hΦ hpure Y) ≫
                  PrLTensor.regularComparison (forwardAlgebra Φ hΦ hpure Y) c)
                (PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀ ≫
                  qcPullback (Y.obj.hom : stackOf Y ⟶ S)) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨v, hv, hnat, hcl⟩ :=
    spanDiagramsOver.exists_forwardComparison (quasicategory_sheaves (S := S)) hΦ₀ hΦF
  refine ⟨v, hv, fun a => hnat a, ?_⟩
  let vert : PerfectOver S → (nerve (PointedTuple (PerfectOver S))) _⦋0⦌ := fun Y =>
    (spanDiagramsOver.chainsMap (everywhere Y)).app _ (NFin.ofULift.app _ ⟨NFin.pt.{u + 1} 1⟩)
  -- each algebra classifies, with the value of the comparison at one entry
  have hcls : ∀ (Y : PerfectOver S)
      (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
        SSet.{u + 2}) _⦋0⦌),
      algebraSection PrLTensor.proj.{u, u + 1} A =
        spanDiagramsOver.chainsMap (everywhere Y) ≫
          spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫ Φ →
      ∃ (c : catElements (PrLTensor.algebraDiagram A) ⟶ (QCTensor (stackOf Y) : SSet.{u + 1}))
        (h : PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A) =
          (CatInfty.obj ((spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫
            Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product).app _ (vert Y))).obj),
        IsClassifyingEquivalence (PrLTensor.algebraDiagram A) (qcProj (stackOf Y)) c ∧
          AreNaturallyEquivalentOver (qcProj (stackOf Y)) (PrLTensor.regularComparison A c)
            (eqToHom h ≫ v (vert Y) ≫ constantAction Y) := by
    intro Y A hA
    obtain ⟨f, hf, hfv⟩ := exists_isClassifyingEquivalence_everywhere Y
    obtain ⟨c, hc, hcv⟩ := hcl (everywhere Y) hf
    obtain ⟨c', h, hc', he⟩ := exists_regularComparison_eq
      (congrArg PrLTensor.diagram.{u, u + 1} hA) hc
    have hp := (isSymmetricMonoidal_qcProj hq (stackOf Y)).isCoCartesianFibration
    refine ⟨c', h, hc', ?_⟩
    rw [he]
    refine CatTransfer.areNaturallyEquivalentOver_comp_left _
      (CatTransfer.areNaturallyEquivalentOver_trans hp (hcv (NFin.pt 1)) ?_)
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _
      (CatTransfer.areNaturallyEquivalentOver_symm hp hfv)
  have h₀ : algebraSection PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) =
      spanDiagramsOver.chainsMap (everywhere (basePoint hS)) ≫
        spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫ Φ :=
    (algebraSection_algebraOfOperadMap _).trans
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  obtain ⟨c₀, hx, hc₀, hr₀⟩ := hcls (basePoint hS) _ h₀
  refine ⟨c₀, hc₀, ?_, fun Y => ?_⟩
  · have hvert : vert (basePoint hS) = unitVertex hS := rfl
    refine (congrArg (AreNaturallyEquivalentOver _ _) ?_).mp hr₀
    refine (congrArg (eqToHom hx ≫ v _ ≫ ·) (constantAction_eq_evalStack _)).trans ?_
    exact Category.id_comp _
  obtain ⟨c, hy, hc, hr⟩ := hcls Y (forwardAlgebra Φ hΦ hpure Y)
    ((algebraSection_algebraOfOperadMap _).trans
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
  refine ⟨c, hc, ?_⟩
  have hp := (isSymmetricMonoidal_qcProj hq (stackOf Y)).isCoCartesianFibration
  have := hp.1
  let g := (PointedTuple.constant 1).map ((isTerminalBasePoint hS).from Y).op
  let a : SSet.Edge (vert (basePoint hS)) (vert Y) :=
    SSet.Edge.mk (X := nerve (PointedTuple (PerfectOver S))) (ComposableArrows.mk₁ g)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have hD : (CatInfty.functor
      (a.map (spanDiagramsOver.forwardDiagram (quasicategory_sheaves (S := S))))).hom =
        (sheaves S).map g :=
    Arrow.mk_injective (T := CatObj.{u + 1}) _ _
      ((CatTransfer.arrowOfEdge_edge (a.map _)).symm.trans
        ((CatTransfer.arrowOfEdge_edge ((nerve.edgeMk g).map _)).trans (congrArg Arrow.mk
          (spanDiagramsOver.functor_forwardDiagram_edgeMk (quasicategory_sheaves (S := S)) g))))
  have hfun := algebraFunctor_comp_eqToHom (forwardEdge hS Φ hΦ hpure Y)
    (a.map (spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫ Φ ≫
      PrLTensor.inclusion ≫ CatInftyTimes.product))
    (forwardEdge_forgetAlgebra hS Φ hΦ hpure Y) hx hy
  exact areNaturallyEquivalentOver_of_square
    (isSymmetricMonoidal_qcProj hq S).isCoCartesianFibration hp hfun
    ((congrArg (AreNaturallyEquivalent _) (congrArg (v _ ≫ ·) hD)).mp (hnat a))
    (constantAction_proj Y) (constantAction_natural ((isTerminalBasePoint hS).from Y))
    (qcPullback_proj _) hr₀ hr

end FieldTheoryResults.SurfaceTFT

end
