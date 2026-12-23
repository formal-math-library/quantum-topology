import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCupCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsEdgeHomotopy

/-!
# Reversed folded edges and cups, up to a homotopy compatible with the fold

The reversed section of an edge is joined to the algebra carried along the cup by a homotopy which,
over a map into the vertices sent to `1`, is the fold of a homotopy at `⟨2⟩` from the reversed
section of the two signs to the algebra carried along the two sides of the cup.

## Main definitions

* `Canon.FoldGrid.reversedPairSection`

## Main results

* `Canon.DiscAlgebra.exists_cupHomotopy`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

set_option maxHeartbeats 1600000

namespace Canon

namespace FoldGrid

open MultiSimplex Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (F : NerveSection (nerveMap count) S.diagram)
  {k k' : MultiSimplex 2}

/-- A section over folded grids off the fold, read on two copies of the pairs of edges by the
signs of the points. -/
def signedSection (K : (Over k)ᵒᵖ ⥤ FoldGrid)
    (e : ∀ c, (K.obj c).Cell → Fin (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).obj c).card)
    (he : ∀ {c d} (g : c ⟶ d) q, ((K.map g).toFun q).map (e d) =
      (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).map g).toFun (e c q))
    (hK : ∀ c (q : (K.obj c).Cell), q.1 ∈ (K.obj c).inner) :
    NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram 2).obj (SegalGamma.mk 2)) :=
  NerveSection.toComp (q := nerveMap (Over.forget k).op) (G₀ := levelIndex (SegalGamma.mk 2) 2)
    (F := S.diagram)
    (NerveSection.pushAlong (K := 𝟭 SegalGamma) (G := K ⋙ count)
      (G' := (Over.forget k).op ⋙ levelIndex (SegalGamma.mk 2) 2)
      (F.restrictAlong K rfl) (signedPointsTo K _ e he hK))

theorem signedSection_congr {K K' : (Over k)ᵒᵖ ⥤ FoldGrid}
    {e : ∀ c, (K.obj c).Cell → Fin (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).obj c).card}
    {e' : ∀ c, (K'.obj c).Cell → Fin (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).obj c).card}
    (he : ∀ {c d} (g : c ⟶ d) q, ((K.map g).toFun q).map (e d) =
      (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).map g).toFun (e c q))
    (he' : ∀ {c d} (g : c ⟶ d) q, ((K'.map g).toFun q).map (e' d) =
      (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).map g).toFun (e' c q))
    (hK : ∀ c (q : (K.obj c).Cell), q.1 ∈ (K.obj c).inner)
    (hK' : ∀ c (q : (K'.obj c).Cell), q.1 ∈ (K'.obj c).inner)
    (h : K = K') (h' : ∀ c, e c ≍ e' c) :
    signedSection F K e he hK = signedSection F K' e' he' hK' := by
  subst h
  obtain rfl : e = e' := funext fun c ↦ eq_of_heq (h' c)
  rfl

variable (U : LowerSet (∀ i, Fin (((revAll 2).obj k i).len + 1)))

/-- The folding of the points of reversed grids onto one copy of the renumbered pairs of edges. -/
def reversedLabel :
    reversedGrids U ⋙ count ⟶ (Over.forget k).op ⋙ levelIndex (SegalGamma.mk 1) 2 :=
  copyLabel (reversedEdges U)

/-- The value of a reversed section. -/
theorem reversedSection_app {m : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows (Over k)ᵒᵖ m.unop.len) :
    (reversedSection F U).app (m := m) σ = (S.diagram.map ((reversedLabel U).app σ.right)).app m
      ((F.restrictAlong (reversedGrids U) rfl).app (m := m) σ) :=
  copy_app F (reversedEdges U) σ

/-- A section over folded grids read over reversed maps into a set of all vertices, before the
fold: on two copies of the renumbered pairs of edges. -/
def reversedPairSection (hU : ∀ x, x ∈ U) :
    NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram 2).obj (SegalGamma.mk 2)) :=
  signedSection F (reversedGrids U) (reversedEdge U)
    (fun f q ↦ map_reversedEdge U f ((Over.post (revAll 2)).op.map f) rfl q)
    (mem_inner_reversedGrids U hU)

/-- The reversed section before the fold sends inert maps to equivalences when the section over
folded grids does. -/
theorem preservesCocartesian_reversedPairSection (hU : ∀ x, x ∈ U)
    (hF : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (F.app (m := op ⦋1⦌) e))) :
    (reversedPairSection F U hU).PreservesCocartesian (MultiSimplex.inert 2) := fun e _ he ↦
  SSet.isEquivalenceEdge_mk'_app (hF (e ⋙ reversedGrids U) (isInert_count_map U
    ((Over.post (revAll 2)).op.map e.hom) (isInert_revAll_map he))) _

variable (g : k' ⟶ k) (hU : ∀ x, x ∈ pullLower U ((revAll 2).map g))

/-- The reversed section before the fold commutes with changes of the pair. -/
theorem signedSection_reversed_map :
    signedSection F ((Over.map g).op ⋙ reversedGrids U)
        (fun c ↦ reversedEdge U ((Over.map g).op.obj c))
        (fun f q ↦ map_reversedEdge U ((Over.map g).op.map f)
          ((Over.post (revAll 2)).op.map ((Over.map g).op.map f)) rfl q)
        (mem_inner_reversedGrids_map U g hU) =
      reversedPairSection F (pullLower U ((revAll 2).map g)) hU :=
  signedSection_congr F _ (fun f q ↦ map_reversedEdge (pullLower U ((revAll 2).map g)) f
    ((Over.post (revAll 2)).op.map f) rfl q) _ (mem_inner_reversedGrids _ hU)
    (reversedGrids_comp_map U g) fun c ↦
    cellEdge_pull_heq U ((revAll 2).map g) ((revAll 2).map_comp c.unop.hom g)
      (SegalGamma.revTuple c.unop.left)

/-- The two copies folded carry values as the folding onto renumbered edges, over a change of
`k`. -/
theorem reversedPairLabel_signFold_value {m : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows (Over k')ᵒᵖ m.unop.len)
    (z : (S.diagram.obj (count.obj ((reversedGrids U).obj
      ((Over.map g).op.obj σ.right)))).obj m) :
    (S.diagram.map (levelPush signFold σ.right.unop.left)).app m
        ((S.diagram.map ((reversedPairLabelAlong U g hU).app σ.right)).app m z) =
      (S.diagram.map ((reversedLabel U).app ((Over.map g).op.obj σ.right))).app m z := by
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (S.diagram.map_comp _ _) m) _).symm.trans ?_
  exact congrArg (fun f ↦ (S.diagram.map f).app m z)
    (reversedPairLabelAlong_comp_signFold U g hU σ.right)

section

variable {k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌) {g : k' ⟶ k}
  {a' : k' d ⟶ ⦋0⦌}

/-- An algebra on the lines of the cup, sent to the copies of the signs, is carried along the two
sides. -/
theorem rideFold_cupSideCurve_value (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = g d ≫ a)
    (hU : ∀ x, x ∈ pullLower (edgeSet d (revEdge d a)) ((revAll 2).map g))
    (hD : cupSideCurve.IsValid)
    (A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))) {m : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows (Over k')ᵒᵖ m.unop.len) :
    (S.diagram.map ((reversedPairLabelAlong (edgeSet d (revEdge d a)) g hU).app σ.right)).app m
        ((S.diagram.map ((cupForget r d a).app ((Over.map g).op.obj σ.right))).app m
            ((S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m)
              ((nerveMap (cupLines r d a)).app m ((nerveMap (Over.map g).op).app m σ))))) =
      (S.diagram.map ((rideFold cupSideCurve (g ≫ r) d a' hD).app σ.right)).app m
        (A.1.app (m := m) ((nerveMap (rideOver cupSideCurve (g ≫ r) d a' ⋙
          (Over.forget k₀).op)).app m σ)) := by
  have eL := rideOver_cupSideCurve (r := r) (a' := a') sq
  have key : ∀ (L L' : (Over k')ᵒᵖ ⥤ (Over k₀)ᵒᵖ) (e : L' = L) {X : SegalGamma}
      (ω : (levelIndex (SegalGamma.mk 1) 2).obj (op (L'.obj σ.right).unop.left) ⟶ X),
      (S.diagram.map ω).app m (A.1.app (m := m) ((nerveMap (L' ⋙ (Over.forget k₀).op)).app m σ)) =
        (S.diagram.map (eqToHom (congrArg (fun F : (Over k')ᵒᵖ ⥤ (Over k₀)ᵒᵖ ↦
          (levelIndex (SegalGamma.mk 1) 2).obj (op (F.obj σ.right).unop.left)) e.symm) ≫ ω)).app m
          (A.1.app (m := m) ((nerveMap (L ⋙ (Over.forget k₀).op)).app m σ)) := by
    rintro L _ rfl X ω
    rw [eqToHom_refl, Category.id_comp]
  refine Eq.trans ?_ (key _ _ eL ((rideFold cupSideCurve (g ≫ r) d a' hD).app σ.right)).symm
  exact SSet.map_map_map_of_comp_eq S.diagram (cupForget_comp_reversedPairLabelAlong r d a hU sq
    σ.right (congrArg (fun F ↦ (F.obj σ.right).unop.left) eL.symm)).symm _

end

end FoldGrid

namespace DiscAlgebra

open LittleDiscs FoldGrid MultiSimplex Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}
  {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌)

/-- **A reversed folded edge is joined to the cup, over its corner as the fold of a homotopy at
`⟨2⟩` from the two signs to the two sides.** -/
theorem exists_cupHomotopy
    (s : CategoryTheory.nerve FoldGrid ⟶ (FoldGrid.foldRule.part : SSet.{0}))
    (hs : s ≫ FoldGrid.foldRule.partBase = 𝟙 _)
    (F : NerveSection (nerveMap FoldGrid.count) S.diagram)
    (hF : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve FoldGrid).obj m),
      F.app x ≍ (D.moved (LinearIsometryEquiv.neg ℝ)).toSection.app
        ((s ≫ FoldGrid.foldRule.partDiscs).app m x))
    (hA : D.RestrictsTo A) :
    ∃ H : NerveSection (fst (CategoryTheory.nerve (Over k)ᵒᵖ) Δ[1] ≫ nerveMap (Over.forget k).op)
        ((S.gridDiagram 2).obj (SegalGamma.mk 1)),
      (∀ {m : SimplexCategoryᵒᵖ} (σ : (CategoryTheory.nerve (Over k)ᵒᵖ).obj m),
        H.app (m := m) (σ, SSet.stdSimplex.const 1 0 m) =
          (reversedSection F (edgeSet d (revEdge d a))).app σ) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (σ : (CategoryTheory.nerve (Over k)ᵒᵖ).obj m),
        H.app (m := m) (σ, SSet.stdSimplex.const 1 1 m) =
          (S.diagram.map ((rideFold cupCurve r d a (Curve.isValid_cup _)).app
            (show ComposableArrows (Over k)ᵒᵖ m.unop.len from σ).right)).app m
            (A.1.app (m := m) ((nerveMap (cupLines r d a)).app m σ))) ∧
      (∀ σ : (CategoryTheory.nerve (Over k)ᵒᵖ) _⦋0⦌,
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
        ((CategoryTheory.nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) ∧
      ∀ {k' : MultiSimplex 2} (g : k' ⟶ k) (a' : k' d ⟶ ⦋0⦌)
        (_ : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = g d ≫ a)
        (hU : ∀ x, x ∈ pullLower (edgeSet d (revEdge d a)) ((revAll 2).map g))
        (hD : cupSideCurve.IsValid),
        ∃ H₂ : NerveSection
          (fst (CategoryTheory.nerve (Over k')ᵒᵖ) Δ[1] ≫ nerveMap (Over.forget k').op)
            ((S.gridDiagram 2).obj (SegalGamma.mk 2)),
          (∀ {m : SimplexCategoryᵒᵖ} (σ : (CategoryTheory.nerve (Over k')ᵒᵖ).obj m),
            H₂.app (m := m) (σ, SSet.stdSimplex.const 1 0 m) =
              (reversedPairSection F (pullLower (edgeSet d (revEdge d a)) ((revAll 2).map g))
                hU).app σ) ∧
          (∀ {m : SimplexCategoryᵒᵖ} (σ : (CategoryTheory.nerve (Over k')ᵒᵖ).obj m),
            H₂.app (m := m) (σ, SSet.stdSimplex.const 1 1 m) =
              (S.diagram.map ((rideFold cupSideCurve (g ≫ r) d a' hD).app
                (show ComposableArrows (Over k')ᵒᵖ m.unop.len from σ).right)).app m
                (A.1.app (m := m) ((nerveMap (rideOver cupSideCurve (g ≫ r) d a' ⋙
                  (Over.forget k₀).op)).app m σ))) ∧
          (∀ σ : (CategoryTheory.nerve (Over k')ᵒᵖ) _⦋0⦌,
            SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H₂.app (m := op ⦋1⦌)
              ((CategoryTheory.nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ,
                SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) ∧
          (H₂.push ((S.gridDiagram 2).map signFold) =
            H.pullback (nerveMap (Over.map g).op ▷ (Δ[1] : SSet.{0}))) := by
  obtain ⟨H₀, h₀, h₁, hH⟩ :=
    D.isEquivalentTo_restrictAlong_reversedGrids_edgeSet r d a s hs F hF hA
  refine ⟨labelHomotopy (reversedGrids (edgeSet d (revEdge d a))) H₀
      (reversedLabel (edgeSet d (revEdge d a))), fun {m} σ ↦ ?_, fun {m} σ ↦ ?_,
    fun σ ↦ SSet.isEquivalenceEdge_mk'_app (hH σ) _, fun {k'} g a' sq hU hD ↦ ?_⟩
  · exact (labelHomotopy_app _ _ _ σ _).trans
      ((congrArg _ (h₀ σ)).trans (reversedSection_app F (edgeSet d (revEdge d a)) σ).symm)
  · exact (labelHomotopy_app _ _ _ σ _).trans ((congrArg _ (h₁ σ)).trans
      (SSet.map_map_map_of_comp_eq S.diagram (cupForget_comp_reversedEdges r d a _) _))
  refine ⟨labelHomotopy ((Over.map g).op ⋙ reversedGrids (edgeSet d (revEdge d a)))
    (restrictHomotopy (reversedGrids (edgeSet d (revEdge d a))) H₀ g)
    (reversedPairLabelAlong (edgeSet d (revEdge d a)) g hU), fun {m} σ ↦ ?_, fun {m} σ ↦ ?_,
    fun σ ↦ SSet.isEquivalenceEdge_mk'_app ?_ _, ?_⟩
  · refine ((labelHomotopy_app _ _ _ σ _).trans
      (congrArg _ (h₀ ((nerveMap (Over.map g).op).app m σ)))).trans ?_
    exact congrArg (fun z ↦ z.app σ)
      (signedSection_reversed_map F (edgeSet d (revEdge d a)) g hU)
  · refine (labelHomotopy_app _ _ _ σ _).trans ?_
    refine (congrArg _ (h₁ ((nerveMap (Over.map g).op).app m σ))).trans ?_
    exact rideFold_cupSideCurve_value r d a sq hU hD A σ
  · have key : ∀ {y y' : (CategoryTheory.nerve (Over k)ᵒᵖ) _⦋1⦌}, y = y' →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H₀.app (m := op ⦋1⦌)
          (y, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H₀.app (m := op ⦋1⦌)
          (y', SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
      rintro y _ rfl h
      exact h
    exact key (NatTrans.naturality_apply (nerveMap (Over.map g).op) _ σ).symm
      (hH ((nerveMap (Over.map g).op).app _ σ))
  · refine NerveSection.ext (funext fun m ↦ funext fun ⟨σ, t⟩ ↦ ?_)
    exact reversedPairLabel_signFold_value (edgeSet d (revEdge d a)) g hU
      (show ComposableArrows (Over k')ᵒᵖ _ from σ)
      (H₀.app (m := m) ((nerveMap (Over.map g).op).app m σ, t))

end DiscAlgebra

end Canon
