import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsEdgeCells

/-!
# Folded edges and caps, up to a homotopy compatible with the fold

The folded section of an edge is joined to the algebra carried along the fold by a homotopy which,
over a map into the vertices sent to `0`, is the fold of a homotopy at `⟨2⟩` from the section of
the two signs to the algebra carried along the two sides of the cap.

## Main definitions

* `Canon.FoldGrid.pairSection`

## Main results

* `Canon.DiscAlgebra.exists_edgeHomotopy`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

set_option maxHeartbeats 1600000


namespace Canon

/-- Values carried along three maps of indices are carried along their composite. -/
theorem SSet.map_map_map_of_comp_eq {I : Type*} [Category I] (F : I ⥤ SSet.{u}) {a b c d : I}
    {f : a ⟶ b} {g : b ⟶ c} {g' : c ⟶ d} {h : a ⟶ d} (e : f ≫ g ≫ g' = h)
    {m : SimplexCategoryᵒᵖ} (z : (F.obj a).obj m) :
    (F.map g').app m ((F.map g).app m ((F.map f).app m z)) = (F.map h).app m z := by
  subst e
  rw [F.map_comp, F.map_comp]
  rfl

namespace FoldGrid

open Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (F : NerveSection (nerveMap count) S.diagram)
  {k : MultiSimplex 2} (U : LowerSet (∀ i, Fin ((k i).len + 1)))

/-- The value of a section read on one copy of the pairs of edges. -/
theorem copy_app {K : (Over k)ᵒᵖ ⥤ FoldGrid}
    (η : K ⋙ count ⟶ (Over.forget k).op ⋙ SegalGamma.ofSimplices 2) {m : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows (Over k)ᵒᵖ m.unop.len) :
    ((NerveSection.toComp (q := nerveMap (Over.forget k).op) (G₀ := SegalGamma.ofSimplices 2)
      (NerveSection.pushAlong (K := 𝟭 SegalGamma) (G := K ⋙ count)
        (F.restrictAlong K rfl) η)).push (inv (S.oneLabel 2))).app (m := m) σ =
      (S.diagram.map ((copyLabel η).app σ.right)).app m
        ((F.restrictAlong K rfl).app (m := m) σ) := by
  have hinv : (inv (S.oneLabel 2)).app (op σ.right.unop.left) =
      S.diagram.map (SegalGamma.oneSmashInv _) := by
    rw [NatIso.isIso_inv_app]
    refine IsIso.inv_eq_of_hom_inv_id ?_
    show S.diagram.map _ ≫ S.diagram.map _ = _
    rw [← S.diagram.map_comp, SegalGamma.oneSmash_inv]
    exact S.diagram.map_id _
  have e : S.diagram.map (η.app σ.right) ≫
      (inv (S.oneLabel 2)).app (op σ.right.unop.left) =
        S.diagram.map ((copyLabel η).app σ.right) := by
    rw [hinv]
    exact (S.diagram.map_comp _ _).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) _

/-- The value of a folded section. -/
theorem foldedSection_app {m : SimplexCategoryᵒᵖ} (σ : ComposableArrows (Over k)ᵒᵖ m.unop.len) :
    (foldedSection U F).app (m := m) σ = (S.diagram.map ((edgeLabel U).app σ.right)).app m
      ((F.restrictAlong (ofLower U) rfl).app (m := m) σ) :=
  copy_app F (foldEdges U) σ

variable (hU : ∀ x, x ∈ U)

/-- A section over folded grids read over maps into a set of all vertices, before the fold: on
two copies of the pairs of edges. -/
def pairSection :
    NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram 2).obj (SegalGamma.mk 2)) :=
  NerveSection.toComp (q := nerveMap (Over.forget k).op) (G₀ := levelIndex (SegalGamma.mk 2) 2)
    (F := S.diagram)
    (NerveSection.pushAlong (K := 𝟭 SegalGamma) (G := ofLower U ⋙ count)
      (F.restrictAlong (ofLower U) rfl) (pairLabel U hU))

/-- The section before the fold sends inert maps to equivalences when the section over folded
grids does. -/
theorem preservesCocartesian_pairSection
    (hF : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (F.app (m := op ⦋1⦌) e))) :
    (pairSection F U hU).PreservesCocartesian (MultiSimplex.inert 2) := fun e _ he ↦
  SSet.isEquivalenceEdge_mk'_app (hF (e ⋙ ofLower U) (isInert_count_map U e.hom he)) _

variable (K : (Over k)ᵒᵖ ⥤ FoldGrid)

/-- A homotopy over the points read on copies of the pairs of edges. -/
def labelHomotopy {q : SegalGamma}
    (H : NerveSection (fst (nerve (Over k)ᵒᵖ) Δ[1] ≫ nerveMap (K ⋙ count)) S.diagram)
    (θ : K ⋙ count ⟶ (Over.forget k).op ⋙ levelIndex q 2) :
    NerveSection (fst (nerve (Over k)ᵒᵖ) Δ[1] ≫ nerveMap (Over.forget k).op)
      ((S.gridDiagram 2).obj q) :=
  NerveSection.toComp (q := fst (nerve (Over k)ᵒᵖ) Δ[1] ≫ nerveMap (Over.forget k).op)
    (G₀ := levelIndex q 2) (F := S.diagram)
    (pushFamily (K := 𝟭 SegalGamma) (K' := 𝟭 SegalGamma) (F := S.diagram)
      (G₀ := K ⋙ count) (G := (Over.forget k).op ⋙ levelIndex q 2) H (𝟭 _) (𝟙 _) θ)

theorem labelHomotopy_app {q : SegalGamma}
    (H : NerveSection (fst (nerve (Over k)ᵒᵖ) Δ[1] ≫ nerveMap (K ⋙ count)) S.diagram)
    (θ : K ⋙ count ⟶ (Over.forget k).op ⋙ levelIndex q 2) {m : SimplexCategoryᵒᵖ}
    (σ : (nerve (Over k)ᵒᵖ).obj m) (t : (Δ[1] : SSet.{0}).obj m) :
    (labelHomotopy K H θ).app (m := m) (σ, t) =
      (S.diagram.map (θ.app (show ComposableArrows (Over k)ᵒᵖ m.unop.len from σ).right)).app m
        (H.app (m := m) (σ, t)) :=
  rfl

variable {k' : MultiSimplex 2}

/-- A homotopy over the points restricted along a change of `k`. -/
def restrictHomotopy
    (H : NerveSection (fst (nerve (Over k)ᵒᵖ) Δ[1] ≫ nerveMap (K ⋙ count)) S.diagram)
    (g : k' ⟶ k) :
    NerveSection (fst (nerve (Over k')ᵒᵖ) Δ[1] ≫ nerveMap (((Over.map g).op ⋙ K) ⋙ count))
      S.diagram :=
  H.pullback (nerveMap (Over.map g).op ▷ _)

/-- The two copies folded carry values as the folding onto edges, over a change of `k`. -/
theorem pairLabel_signFold_value (g : k' ⟶ k) (hg : ∀ x, x ∈ pullLower U g) {m : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows (Over k')ᵒᵖ m.unop.len)
    (z : (S.diagram.obj (count.obj ((ofLower U).obj ((Over.map g).op.obj σ.right)))).obj m) :
    (S.diagram.map (levelPush signFold σ.right.unop.left)).app m
        ((S.diagram.map ((pairLabel (pullLower U g) hg).app σ.right)).app m z) =
      (S.diagram.map ((edgeLabel U).app ((Over.map g).op.obj σ.right))).app m z := by
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (S.diagram.map_comp _ _) m) _).symm.trans ?_
  exact congrArg (fun f ↦ (S.diagram.map f).app m z)
    (pairLabel_comp_signFold (pullLower U g) hg σ.right)

variable {k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌) {g : k' ⟶ k}
  {a' : k' d ⟶ ⦋0⦌}

/-- An algebra on the lines of the fold, sent to the copies of the signs, is carried along the two
sides. -/
theorem rideFold_sideCurve_value (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = g d ≫ a)
    (hU : ∀ x, x ∈ pullLower (edgeSet d a) g) (hD : sideCurve.IsValid)
    (A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))) {m : SimplexCategoryᵒᵖ}
    (σ : ComposableArrows (Over k')ᵒᵖ m.unop.len) :
    (S.diagram.map ((pairLabel (pullLower (edgeSet d a) g) hU).app σ.right)).app m
        ((S.diagram.map (LittleDiscs.ThirdsGrid.cells.map
          ((pointPart r d a).forget.app ((Over.map g).op.obj σ.right)))).app m
            ((S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m)
              ((nerveMap (lines r d a)).app m ((nerveMap (Over.map g).op).app m σ))))) =
      (S.diagram.map ((rideFold sideCurve (g ≫ r) d a' hD).app σ.right)).app m
        (A.1.app (m := m) ((nerveMap (rideOver sideCurve (g ≫ r) d a' ⋙
          (Over.forget k₀).op)).app m σ)) := by
  have eL := rideOver_sideCurve (r := r) (a' := a') sq
  have key : ∀ (L L' : (Over k')ᵒᵖ ⥤ (Over k₀)ᵒᵖ) (e : L' = L) {X : SegalGamma}
      (ω : (levelIndex (SegalGamma.mk 1) 2).obj (op (L'.obj σ.right).unop.left) ⟶ X),
      (S.diagram.map ω).app m (A.1.app (m := m) ((nerveMap (L' ⋙ (Over.forget k₀).op)).app m σ)) =
        (S.diagram.map (eqToHom (congrArg (fun F : (Over k')ᵒᵖ ⥤ (Over k₀)ᵒᵖ ↦
          (levelIndex (SegalGamma.mk 1) 2).obj (op (F.obj σ.right).unop.left)) e.symm) ≫ ω)).app m
          (A.1.app (m := m) ((nerveMap (L ⋙ (Over.forget k₀).op)).app m σ)) := by
    rintro L _ rfl X ω
    rw [eqToHom_refl, Category.id_comp]
  refine Eq.trans ?_ (key _ _ eL ((rideFold sideCurve (g ≫ r) d a' hD).app σ.right)).symm
  exact SSet.map_map_map_of_comp_eq S.diagram (forget_comp_pairLabel r d a hU sq σ.right
    (congrArg (fun F ↦ (F.obj σ.right).unop.left) eL.symm)).symm _

end FoldGrid

namespace DiscAlgebra

open LittleDiscs FoldGrid Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}
  {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌)

/-- **A folded edge is joined to the cap, over its corner as the fold of a homotopy at `⟨2⟩` from
the two signs to the two sides.** -/
theorem exists_edgeHomotopy
    (s : CategoryTheory.nerve FoldGrid ⟶ (FoldGrid.foldRule.part : SSet.{0}))
    (hs : s ≫ FoldGrid.foldRule.partBase = 𝟙 _)
    (F : NerveSection (nerveMap FoldGrid.count) S.diagram)
    (hF : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve FoldGrid).obj m),
      F.app x ≍ D.toSection.app ((s ≫ FoldGrid.foldRule.partDiscs).app m x))
    (hA : D.RestrictsTo A) :
    ∃ H : NerveSection (fst (CategoryTheory.nerve (Over k)ᵒᵖ) Δ[1] ≫ nerveMap (Over.forget k).op)
        ((S.gridDiagram 2).obj (SegalGamma.mk 1)),
      (∀ {m : SimplexCategoryᵒᵖ} (σ : (CategoryTheory.nerve (Over k)ᵒᵖ).obj m),
        H.app (m := m) (σ, SSet.stdSimplex.const 1 0 m) =
          (foldedSection (edgeSet d a) F).app σ) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (σ : (CategoryTheory.nerve (Over k)ᵒᵖ).obj m),
        H.app (m := m) (σ, SSet.stdSimplex.const 1 1 m) =
          (S.diagram.map ((rideFold foldCurve r d a isValid_foldCurve).app
            (show ComposableArrows (Over k)ᵒᵖ m.unop.len from σ).right)).app m
            (A.1.app (m := m) ((nerveMap (lines r d a)).app m σ))) ∧
      (∀ σ : (CategoryTheory.nerve (Over k)ᵒᵖ) _⦋0⦌,
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
        ((CategoryTheory.nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) ∧
      ∀ {k' : MultiSimplex 2} (g : k' ⟶ k) (a' : k' d ⟶ ⦋0⦌)
        (_ : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = g d ≫ a)
        (hU : ∀ x, x ∈ pullLower (edgeSet d a) g) (hD : sideCurve.IsValid),
        ∃ H₂ : NerveSection
          (fst (CategoryTheory.nerve (Over k')ᵒᵖ) Δ[1] ≫ nerveMap (Over.forget k').op)
            ((S.gridDiagram 2).obj (SegalGamma.mk 2)),
          (∀ {m : SimplexCategoryᵒᵖ} (σ : (CategoryTheory.nerve (Over k')ᵒᵖ).obj m),
            H₂.app (m := m) (σ, SSet.stdSimplex.const 1 0 m) =
              (FoldGrid.pairSection F (pullLower (edgeSet d a) g) hU).app σ) ∧
          (∀ {m : SimplexCategoryᵒᵖ} (σ : (CategoryTheory.nerve (Over k')ᵒᵖ).obj m),
            H₂.app (m := m) (σ, SSet.stdSimplex.const 1 1 m) =
              (S.diagram.map ((rideFold sideCurve (g ≫ r) d a' hD).app
                (show ComposableArrows (Over k')ᵒᵖ m.unop.len from σ).right)).app m
                (A.1.app (m := m) ((nerveMap (rideOver sideCurve (g ≫ r) d a' ⋙
                  (Over.forget k₀).op)).app m σ))) ∧
          (∀ σ : (CategoryTheory.nerve (Over k')ᵒᵖ) _⦋0⦌,
            SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H₂.app (m := op ⦋1⦌)
              ((CategoryTheory.nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ,
                SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) ∧
          (H₂.push ((S.gridDiagram 2).map signFold) =
            H.pullback (nerveMap (Over.map g).op ▷ (Δ[1] : SSet.{0}))) := by
  obtain ⟨H₀, h₀, h₁, hH⟩ := D.isEquivalentTo_restrictAlong_ofLower_edgeSet r d a s hs F hF hA
  refine ⟨labelHomotopy (ofLower (edgeSet d a)) H₀ (edgeLabel (edgeSet d a)),
    fun {m} σ ↦ ?_, fun {m} σ ↦ ?_,
    fun σ ↦ SSet.isEquivalenceEdge_mk'_app (hH σ) _, fun {k'} g a' sq hU hD ↦ ?_⟩
  · exact (labelHomotopy_app _ _ _ σ _).trans
      ((congrArg _ (h₀ σ)).trans (foldedSection_app F (edgeSet d a) σ).symm)
  · exact (labelHomotopy_app _ _ _ σ _).trans ((congrArg _ (h₁ σ)).trans
      (SSet.map_map_map_of_comp_eq S.diagram (forget_comp_foldEdges r d a _) _))
  refine ⟨labelHomotopy (ofLower (pullLower (edgeSet d a) g))
    (restrictHomotopy (ofLower (edgeSet d a)) H₀ g)
    (pairLabel (pullLower (edgeSet d a) g) hU), fun {m} σ ↦ ?_, fun {m} σ ↦ ?_,
    fun σ ↦ SSet.isEquivalenceEdge_mk'_app ?_ _, ?_⟩
  · exact (labelHomotopy_app _ _ _ σ _).trans
      (congrArg _ (h₀ ((nerveMap (Over.map g).op).app m σ)))
  · refine (labelHomotopy_app _ _ _ σ _).trans ?_
    refine (congrArg _ (h₁ ((nerveMap (Over.map g).op).app m σ))).trans ?_
    exact rideFold_sideCurve_value r d a sq hU hD A σ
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
    exact pairLabel_signFold_value (edgeSet d a) g hU (show ComposableArrows (Over k')ᵒᵖ _ from σ)
      (H₀.app (m := m) ((nerveMap (Over.map g).op).app m σ, t))

end DiscAlgebra

end Canon
