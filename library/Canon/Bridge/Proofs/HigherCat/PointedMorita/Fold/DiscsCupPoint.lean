import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SquaresReversed
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCupHomotopy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsEdgePoint

/-!
# Reversed folded edges are joined to cups, their corners before the fold

The point of a reversed edge is joined to the cup of a point of the algebra by an edge of the space
of composite algebras. Over a map into the vertices sent to `1` this edge is the fold of an edge at
`⟨2⟩` from the reversed point of the two signs to the two directions side by side.

## Main definitions

* `Canon.FoldGrid.reversedPairPoint`

## Main results

* `Canon.FoldGrid.edgeSet_eq_upTo_fstRev`, `Canon.FoldGrid.edgeSet_eq_upTo_sndRev`
* `Canon.DiscAlgebra.exists_cupPaths`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

set_option maxHeartbeats 1600000

namespace Canon

open MultiSimplex

namespace FoldGrid

open Planar

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
  (F : NerveSection (nerveMap count) S.diagram)
  (hF : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (F.app (m := op ⦋1⦌) e)))

/-- Reversed sections over short indices come from composite folded sections. -/
theorem isCompositeAlgebra_foldedSection_rev {v : MultiSimplex 3}
    (hv : ∀ i : Fin 2, (v i.castSucc).len ≤ 1)
    (U : LowerSet (∀ i, Fin (((revAll 2).obj ((firstIndices 2).obj v) i).len + 1))) :
    IsCompositeAlgebra (foldedSection U F) :=
  isCompositeAlgebra_foldedSection_of_le_one F (fun i ↦ hv i) U

/-- The reversed point of the two signs of a set of all vertices: the corner before the fold. -/
def reversedPairPoint (v : MultiSimplex 3) (hv : ∀ i : Fin 2, (v i.castSucc).len ≤ 1)
    (U : LowerSet (∀ i, Fin (((revAll 2).obj ((firstIndices 2).obj v) i).len + 1)))
    (hU : ∀ x, x ∈ U) : ((S.moritaGamma 2).obj (SegalGamma.mk 2, op v)) _⦋0⦌ :=
  S.sectionVertex one_le_two hgood v (reversedPairSection F U hU)
    (preservesCocartesian_reversedPairSection F U hU hF) (isCompositeAlgebra_of_short hv _)

/-- The set of the reversed edge in the first index is that of the vertices sent to `0` in it. -/
theorem edgeSet_eq_upTo_fstRev :
    edgeSet (k := bindingPairRev 1 0) 0 (revEdge (k := bindingPair 1 0) 0 (𝟙 ⦋1⦌)) =
      upTo (bindingPairRev 1 0) 0 :=
  (congrArg (edgeSet (k := bindingPairRev 1 0) 0) (SimplexCategory.rev.map_id ⦋1⦌)).trans
    edgeSet_eq_upTo_fst

/-- The set of the reversed edge in the second index is that of the vertices sent to `0` in
it. -/
theorem edgeSet_eq_upTo_sndRev :
    edgeSet (k := bindingPairRev 0 1) 1 (revEdge (k := bindingPair 0 1) 1 (𝟙 ⦋1⦌)) =
      upTo (bindingPairRev 0 1) 0 :=
  (congrArg (edgeSet (k := bindingPairRev 0 1) 1) (SimplexCategory.rev.map_id ⦋1⦌)).trans
    edgeSet_eq_upTo_snd

end FoldGrid

namespace DiscAlgebra

open LittleDiscs FoldGrid MultiSimplex Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}

/-- **A reversed folded edge is joined to the cup of the algebra, and over its corner this is the
fold of an edge from the two signs to the two directions side by side.** -/
theorem exists_cupPaths (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
    (s : CategoryTheory.nerve FoldGrid ⟶ (FoldGrid.foldRule.part : SSet.{0}))
    (hs : s ≫ FoldGrid.foldRule.partBase = 𝟙 _)
    (F : NerveSection (nerveMap FoldGrid.count) S.diagram)
    (hF : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve FoldGrid).obj m),
      F.app x ≍ (D.moved (LinearIsometryEquiv.neg ℝ)).toSection.app
        ((s ≫ FoldGrid.foldRule.partDiscs).app m x))
    (hF' : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (FoldGrid.count.map e.hom) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (F.app (m := op ⦋1⦌) e)))
    (hA : D.RestrictsTo A) {v v' : MultiSimplex 3} (hv : ∀ i : Fin 2, (v i.castSucc).len ≤ 1)
    (hv' : ∀ i : Fin 2, (v' i.castSucc).len ≤ 1) (r : v ⟶ bindingShape 0 0) (d : Fin 2)
    (a : v d.castSucc ⟶ ⦋1⦌) (g : v' ⟶ v) (a' : v' d.castSucc ⟶ ⦋0⦌)
    (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = g d.castSucc ≫ a)
    (U' : LowerSet (∀ i, Fin (((revAll 2).obj ((firstIndices 2).obj v') i).len + 1)))
    (eU : pullLower (edgeSet d (revEdge d a)) ((revAll 2).map ((firstIndices 2).map g)) = U')
    (hU : ∀ x, x ∈ U')
    (x : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌)
    (hx : ∀ {m : SimplexCategoryᵒᵖ}
      (σ : ComposableArrows (Over (bindingPair 0 0))ᵒᵖ m.unop.len),
      (x.1.atVertex 0 0).app (m := m) σ =
        A.1.app (m := m) (σ ⋙ (Over.forget (bindingPair 0 0)).op)) :
    ∃ (γ : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op v)) _⦋1⦌)
      (ζ : ((S.moritaGamma 2).obj (SegalGamma.mk 2, op v')) _⦋1⦌),
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op v)).δ 1 γ =
        reversedPoint hgood F hF' v (edgeSet d (revEdge d a))
          (isCompositeAlgebra_foldedSection_rev F hv _) ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op v)).δ 0 γ =
        curveVertex cupCurve (Curve.isValid_cup _) r d a hgood hv x ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op v')).δ 1 ζ =
        reversedPairPoint hgood F hF' v' hv' U' hU ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op v')).δ 0 ζ =
        curveVertex cupSideCurve (Curve.isValid_pair false _ _) (g ≫ r) d a' hgood hv' x ∧
      ((S.moritaGamma 2).map (Prod.mkHom signFold (𝟙 (op v')))).app _ ζ =
        ((S.moritaGamma 2).map (Prod.mkHom (𝟙 (SegalGamma.mk 1)) g.op)).app _ γ := by
  obtain ⟨H, h₀, h₁, hH, hres⟩ := D.exists_cupHomotopy ((firstIndices 2).map r) d a s hs F hF hA
  obtain ⟨H₂, g₀, g₁, hH₂, hfold⟩ := hres ((firstIndices 2).map g) a' sq
    (fun x ↦ eU ▸ hU x)
    (Curve.isValid_pair false _ _)
  let e₁ := curveSection cupCurve (Curve.isValid_cup _) r d a x.1
  let e₂ := curveSection cupSideCurve (Curve.isValid_pair false _ _) (g ≫ r) d a' x.1
  have hx' : ∀ (i : Fin (((bindingShape 0 0) (Fin.last 2)).len + 1)) {m : SimplexCategoryᵒᵖ}
      (σ : ComposableArrows (Over (bindingPair 0 0))ᵒᵖ m.unop.len),
      (x.1.atVertex i 0).app (m := m) σ =
        A.1.app (m := m) (σ ⋙ (Over.forget (bindingPair 0 0)).op) := fun i {m} σ ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hx σ
  have hγ : ∀ (i : Fin 2) {m : SimplexCategoryᵒᵖ}
      (σ : (CategoryTheory.nerve (Over ((firstIndices 2).obj v))ᵒᵖ).obj m),
      H.app (m := m) (σ, SSet.stdSimplex.const 1 i m) =
        (![reversedSection F (edgeSet d (revEdge d a)), e₁.atVertex 0 0] i).app σ :=
    fun i {m} σ ↦ by
    match i with
    | 0 => exact h₀ σ
    | 1 =>
      refine (h₁ σ).trans (Eq.trans ?_
        (curveSection_atVertex_app cupCurve (Curve.isValid_cup _) r d a x.1 0 σ).symm)
      exact congrArg ((S.diagram.map _).app m) (hx' ((r (Fin.last 2)).toOrderHom 0)
        ((nerveMap (rideOver cupCurve ((firstIndices 2).map r) d a)).app m σ)).symm
  have hζ : ∀ (i : Fin 2) {m : SimplexCategoryᵒᵖ}
      (σ : (CategoryTheory.nerve (Over ((firstIndices 2).obj v'))ᵒᵖ).obj m),
      H₂.app (m := m) (σ, SSet.stdSimplex.const 1 i m) =
        (![reversedPairSection F U' hU, e₂.atVertex 0 0] i).app σ := fun i {m} σ ↦ by
    match i with
    | 0 =>
      refine (g₀ σ).trans ?_
      subst eU
      rfl
    | 1 =>
      refine (g₁ σ).trans (Eq.trans ?_ (curveSection_atVertex_app cupSideCurve
        (Curve.isValid_pair false _ _) (g ≫ r) d a' x.1 0 σ).symm)
      exact congrArg ((S.diagram.map _).app m) (hx' (((g ≫ r) (Fin.last 2)).toOrderHom 0)
        ((nerveMap (rideOver cupSideCurve ((firstIndices 2).map (g ≫ r)) d a')).app m σ)).symm
  have halg₁ : ∀ i : Fin 2, NerveSection.PreservesCocartesian
      (![reversedSection F (edgeSet d (revEdge d a)), e₁.atVertex 0 0] i)
      (MultiSimplex.inert 2) := fun i ↦ by
    match i with
    | 0 => exact preservesCocartesian_reversedSection F _ hF'
    | 1 => exact (curveFamily cupCurve (Curve.isValid_cup _) r d a x).isAlgebra 0
  have halg₂ : ∀ i : Fin 2, NerveSection.PreservesCocartesian
      (![reversedPairSection F U' hU, e₂.atVertex 0 0] i) (MultiSimplex.inert 2) := fun i ↦ by
    match i with
    | 0 => exact preservesCocartesian_reversedPairSection F _ hU hF'
    | 1 => exact
        (curveFamily cupSideCurve (Curve.isValid_pair false _ _) (g ≫ r) d a' x).isAlgebra 0
  refine ⟨S.sectionEdge one_le_two hgood H _ hγ halg₁
      (fun _ ↦ isCompositeAlgebra_of_short hv _) hH,
    S.sectionEdge one_le_two hgood H₂ _ hζ halg₂
      (fun _ ↦ isCompositeAlgebra_of_short hv' _) hH₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact S.δ_one_sectionEdge one_le_two hgood H _ _ _ _ _
  · exact (S.δ_zero_sectionEdge one_le_two hgood H _ _ _ _ _).trans (Subtype.ext
      (curveSection_eq_constFamily cupCurve (Curve.isValid_cup _) r d a rfl x.1).symm)
  · exact S.δ_one_sectionEdge one_le_two hgood H₂ _ _ _ _ _
  · exact (S.δ_zero_sectionEdge one_le_two hgood H₂ _ _ _ _ _).trans (Subtype.ext
      (curveSection_eq_constFamily cupSideCurve (Curve.isValid_pair false _ _) (g ≫ r) d a' rfl
        x.1).symm)
  · refine Subtype.ext ((NerveSection.transport_homotopyFamily H₂ _ (𝟙 v')).trans
      (Eq.trans (congrArg _ ?_) (NerveSection.transport_homotopyFamily H _ g).symm))
    refine NerveSection.ext (funext fun m ↦ funext fun ⟨σ, t⟩ ↦ ?_)
    have e := congrArg (fun u ↦ u.app (m := m) (σ, t)) hfold
    refine Eq.trans ?_ (e.trans ?_)
    · refine eq_of_heq (NerveSection.app_heq (H₂.push ((S.gridDiagram 2).map signFold))
        (Prod.ext ?_ rfl))
      show (show ComposableArrows (Over ((firstIndices 2).obj v'))ᵒᵖ m.unop.len from σ) ⋙ _ = σ
      rw [CategoryTheory.Functor.map_id, Over.mapId_eq]
      rfl
    · show _ = (((S.gridDiagram 2).map (𝟙 (SegalGamma.mk 1))).app _).app m _
      rw [CategoryTheory.Functor.map_id]
      rfl

end DiscAlgebra

end Canon
