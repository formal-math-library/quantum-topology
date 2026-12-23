import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.CellPattern
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.DesignatedExtension
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.LevelComma
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.UnitInsertion

/-!
# Units at empty cells are unique

A section over cell patterns which inverts inert maps has paths from its values at the occupied
cells, units inserted, to its values at all cells; they are equivalences at the occupied cells. So
on partial grids it is determined by its values at the patterns with all cells occupied.

## Main results

* `Canon.CellPattern.exists_unitPaths`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial

universe u

namespace Canon.CellPattern

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (hn : 1 ≤ n)
  (a : NerveSection (nerveMap (occupied n)) S.diagram) (e : (S.diagram.obj (bot n).size) _⦋0⦌)
  (he : a.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (bot n)) = e)

variable (n) in
/-- A partial grid at two levels: its occupied cells, inserted into all. -/
noncomputable def levelPattern : PartialGrid n × Fin 2 ⥤ CellPattern n :=
  (PartialGrid.toPattern n).prod (𝟭 (Fin 2)) ⋙ levels n

/-- A section over patterns in the objects under its value at the pattern without cells. -/
noncomputable def underBot :
    NerveSection (nerveMap (𝟭 (CellPattern n))) (occupied n ⋙ S.pointed (bot n).size e) :=
  NerveSection.pointedLift (isInitialBot hn)
    ({ app := fun P ↦ (S.pointing _ e).app P.size
       naturality := fun _ _ f ↦ (S.pointing _ e).naturality ((occupied n).map f) } :
      (Functor.const _).obj Δ[0] ⟶ occupied n ⋙ S.diagram)
    (NerveSection.toComp (q := nerveMap (𝟭 (CellPattern n))) a) fun P ↦ congrArg
      SSet.yonedaEquiv.symm ((congrArg (fun f ↦ (S.diagram.map f).app _ e)
        (SegalGamma.Hom.ext (funext fun i ↦ (card_bot hn ▸ i : Fin 0).elim0) :
          SegalGamma.zeroHom (bot n).size P.size = ((isInitialBot hn).to P).map)).trans
        (congrArg ((S.diagram.map ((isInitialBot hn).to P).map).app _) he.symm))

/-- The prism under a chain of patterns with all cells occupied has all cells occupied. -/
theorem initialPrism_full {m : SimplexCategoryᵒᵖ}
    (d : ComposableArrows (MultiSimplex n)ᵒᵖ m.unop.len) :
    NerveSection.initialPrism (isInitialBot hn) (d ⋙ full n) =
      NerveSection.initialPrism (EnAlgebra.isInitialZero n) d ⋙ full n := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => exact heq_of_eq ((isInitialBot hn).hom_ext _ _)
    | 0, 1 => exact heq_of_eq ((isInitialBot hn).hom_ext _ _)
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq (Hom.ext_base rfl)

variable {a' : NerveSection (nerveMap (occupied n)) S.diagram}
  (he' : a'.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (bot n)) = e)

/-- Sections agreeing where all cells are occupied agree there in the objects under the units. -/
theorem underBot_congr
    (h : ∀ {k : SimplexCategoryᵒᵖ} (d : ComposableArrows (MultiSimplex n)ᵒᵖ k.unop.len),
      a.app (m := k) (d ⋙ full n) = a'.app (m := k) (d ⋙ full n))
    {m : SimplexCategoryᵒᵖ} (d : ComposableArrows (MultiSimplex n)ᵒᵖ m.unop.len) :
    (underBot hn a e he).app (m := m) (d ⋙ full n) =
      (underBot hn a' e he').app (m := m) (d ⋙ full n) := by
  refine SSet.CoconeSimplex.ext (h d) (SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let σ : ComposableArrows (Fin 2 × Fin (m.unop.len + 1)) k.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.2)).toFunctor
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.1.2)).toFunctor
  let c' : ComposableArrows (CellPattern n) k.unop.len :=
    (σ ⋙ NerveSection.initialPrism (EnAlgebra.isInitialZero n) d) ⋙ full n
  have hc : σ ⋙ NerveSection.initialPrism (isInitialBot hn) (d ⋙ full n) = c' :=
    (congrArg (σ ⋙ ·) (initialPrism_full hn d)).trans rfl
  have key : ∀ b : c'.right ⟶ ComposableArrows.right (C := CellPattern n) (n := m.unop.len) (d ⋙ full n),
      ((occupied n ⋙ S.diagram).map b).app k
          ((NerveSection.toComp (q := nerveMap (𝟭 (CellPattern n))) a).app c') =
        ((occupied n ⋙ S.diagram).map b).app k
          ((NerveSection.toComp (q := nerveMap (𝟭 (CellPattern n))) a').app c') := fun b ↦
    congrArg (((occupied n ⋙ S.diagram).map b).app k) (h (k := k) _)
  let b : c'.right ⟶ ComposableArrows.right (C := CellPattern n) (n := m.unop.len) (d ⋙ full n) :=
    eqToHom (congrArg ComposableArrows.right hc).symm ≫
      (NerveSection.initialPrism (isInitialBot hn) (d ⋙ full n)).map
        ((NerveSection.toPrismTop m.unop.len).app
          (SSet.stdSimplex.asOrderHom z.2 (Fin.last _),
            SSet.stdSimplex.asOrderHom z.1.2 (Fin.last _)))
  have hb := (eqToHom_trans_assoc (congrArg ComposableArrows.right hc)
    (congrArg ComposableArrows.right hc).symm ((NerveSection.initialPrism (isInitialBot hn)
      (d ⋙ full n)).map ((NerveSection.toPrismTop m.unop.len).app
        (SSet.stdSimplex.asOrderHom z.2 (Fin.last _),
          SSet.stdSimplex.asOrderHom z.1.2 (Fin.last _))))).trans (Category.id_comp _)
  exact (NerveSection.initialCylinder_app (isInitialBot hn) _ _ z c' hc b hb.symm).trans
    ((key b).trans (NerveSection.initialCylinder_app (isInitialBot hn) _ _ z c' hc b hb.symm).symm)

/-- The objects at the two levels over partial grids. -/
noncomputable def levelSection : NerveSection (nerveMap (𝟭 (PartialGrid n × Fin 2)))
    (levelPattern n ⋙ occupied n ⋙ S.pointed (bot n).size e) :=
  (underBot hn a e he).alongFunctor (levelPattern n)

theorem levelsMap_eq (S : SymmetricMonoidalQuasicategory.{u}) (O : SegalGamma)
    (e : (S.diagram.obj O) _⦋0⦌) :
    (NerveSection.levelsMap (levelPattern n ⋙ occupied n ⋙ S.pointed O e) :
      PartialGrid.occupiedObjects (n := n) S O e ⟶ PartialGrid.cellObjects S O e) =
        PartialGrid.insertUnits S O e :=
  NatTrans.ext (funext fun X ↦ congrArg (S.pointed O e).map
    ((congrArg (X.cellHom ≫ ·) ((SegalGamma.ofSimplices n).map_id (op X.index))).trans
      (Category.comp_id _)))

/-- The values at a partial grid and at all its cells agree at the occupied cells. -/
theorem isEquivalenceEdge_lookup
    (ha : ∀ f : ComposableArrows (CellPattern n) 1, SegalGamma.IsInert f.hom.map →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app (m := op ⦋1⦌) f))) (X : PartialGrid n) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.diagram.map X.lookupHom).app _
      (a.arrowValue (levelMap ((PartialGrid.toPattern n).map (𝟙 X)) 0 1 (Fin.zero_le _))))) := by
  refine S.isEquivalenceEdge_of_proj X.size _ fun s ↦ ?_
  let cm := MultiSimplex.cellMap (finPiFinEquiv.symm (X.cell s))
  let v := levelMap ((PartialGrid.toPattern n).map (𝟙 X)) 0 1 (Fin.zero_le _)
  let q : (full n).obj (op X.index) ⟶ (full n).obj (op (MultiSimplex.one n)) := (full n).map cm.op
  have hiff : ∀ (β : Fin (∏ i, (X.index i).len)) (j : Fin (∏ i, (MultiSimplex.one n i).len)),
      (SegalGamma.ofSimplicesHom cm).toFun β = some j ↔ β = X.cell s := fun β j ↦
    (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).trans
      ⟨fun h ↦ finPiFinEquiv.symm.injective (funext fun i ↦
        (MultiSimplex.covers_cellMap_iff _ i _ _).1 (h i)),
      fun h i ↦ (MultiSimplex.covers_cellMap_iff _ i _ _).2 (by rw [h])⟩
  have hq : SegalGamma.IsInert q.map :=
    fun j ↦ ⟨X.cell s, (hiff _ j).2 rfl, fun β h ↦ (hiff β j).1 h⟩
  have hvq : SegalGamma.IsInert (v ≫ q).map := by
    have e : (v ≫ q).map = X.cellHom ≫ SegalGamma.ofSimplicesHom cm :=
      congrArg (· ≫ SegalGamma.ofSimplicesHom cm)
        ((congrArg (X.cellHom ≫ ·) ((SegalGamma.ofSimplices n).map_id (op X.index))).trans
          (Category.comp_id _))
    rw [e]
    exact fun j ↦ ⟨s, (hiff _ j).2 rfl, fun s' h ↦ X.cell_injective ((hiff _ j).1 h)⟩
  have h := (NerveSection.isEquivalenceEdge_comp_iff_of_right (fun Y ↦ S.isQuasicategory Y) a v q
    (ha _ hq)).2 (ha _ hvq)
  let j₀ : Fin (∏ i, (MultiSimplex.one n i).len) := finPiFinEquiv fun _ ↦ (0 : Fin 1)
  have h' := SSet.isEquivalenceEdge_mk'_app h
    (S.diagram.map (SegalGamma.proj (∏ i, (MultiSimplex.one n i).len) j₀))
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ h'
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) _) _).symm.trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) _) _))
  refine congrArg (fun f ↦ (S.diagram.map f).app _ _) ?_
  refine Eq.trans ?_ (X.lookupHom_comp_proj s).symm
  refine PartialGrid.ofSimplicesHom_comp_proj cm fun β ↦ ?_
  exact (SegalGamma.ofSimplicesHom_eq_some_iff cm _ _).symm.trans (hiff β j₀)

include he in
/-- A section over patterns inverting inert maps has designated paths from inserted units to its
values at all cells. -/
theorem exists_unitPaths
    (ha : ∀ f : ComposableArrows (CellPattern n) 1, SegalGamma.IsInert f.hom.map →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app (m := op ⦋1⦌) f))) :
    ∃ u : NerveSection (nerveMap (𝟭 (PartialGrid n)))
        (SSet.commaDiagram (PartialGrid.insertUnits S (bot n).size e)),
      (∀ X, PartialGrid.IsDesignated X (u.app (m := op ⦋0⦌) (ComposableArrows.mk₀ X))) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (c : ComposableArrows (PartialGrid n) m.unop.len),
        (PartialGrid.occupiedSection u).app (m := m) c =
          a.app (m := m) (c ⋙ PartialGrid.toPattern n)) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (c : ComposableArrows (PartialGrid n) m.unop.len),
        (u.push (SSet.commaDiagramEnd _)).app (m := m) c =
          (levelSection hn a e he).app (m := m) (c ⋙ CategoryTheory.Prod.sectL _ 1) := by
  let σ := levelSection hn a e he
  have key : ∀ φ : PartialGrid.occupiedObjects (n := n) S (bot n).size e ⟶
      PartialGrid.cellObjects S (bot n).size e,
      NerveSection.levelsMap (levelPattern n ⋙ occupied n ⋙ S.pointed (bot n).size e) = φ →
      ∃ u : NerveSection (nerveMap (𝟭 (PartialGrid n))) (SSet.commaDiagram φ),
        (∀ {m : SimplexCategoryᵒᵖ} (c : ComposableArrows (PartialGrid n) m.unop.len),
          (u.push (SSet.commaDiagramStart φ)).app (m := m) c =
            σ.app (m := m) (c ⋙ CategoryTheory.Prod.sectL _ 0)) ∧
        (∀ {m : SimplexCategoryᵒᵖ} (c : ComposableArrows (PartialGrid n) m.unop.len),
          (u.push (SSet.commaDiagramEnd φ)).app (m := m) c =
            σ.app (m := m) (c ⋙ CategoryTheory.Prod.sectL _ 1)) ∧
        ∀ X : PartialGrid n, (SSet.commaSpace.cylinder (SSet.yonedaEquiv.symm
          (u.app (m := op ⦋0⦌) (ComposableArrows.mk₀ X) :
            (SSet.commaSpace (φ.app X) : SSet.{u}) _⦋0⦌))).app _ (SSet.stdSimplex.objMk₁ 1,
              (Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 _))) =
          σ.app (m := op ⦋1⦌) (ComposableArrows.mk₁
            ((𝟙 X, homOfLE (Fin.zero_le 1)) : ((X, 0) : PartialGrid n × Fin 2) ⟶ (X, 1))) := by
    rintro φ rfl
    exact ⟨NerveSection.levelComma σ,
      fun c ↦ congrArg (fun w ↦ NerveSection.app w c) (NerveSection.levelComma_start σ),
      fun c ↦ congrArg (fun w ↦ NerveSection.app w c) (NerveSection.levelComma_end σ),
      fun X ↦ NerveSection.levelComma_track σ X⟩
  obtain ⟨u, h₀, h₁, ht⟩ := key _ (levelsMap_eq S _ e)
  refine ⟨u, fun X ↦ ?_, fun {m} c ↦ ?_, h₁⟩
  · let Fg := SSet.pointedDiagram.forget S.diagram (S.pointing (bot n).size e)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (isEquivalenceEdge_lookup a ha X)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Fg.naturality X.lookupHom) _) _).symm
    refine congrArg ((S.diagram.map X.lookupHom).app _) ?_
    refine Eq.trans ?_ (congrArg ((Fg.app _).app _) (ht X)).symm
    exact eq_of_heq (NerveSection.app_congr_heq a (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  · refine (congrArg (((SSet.pointedDiagram.forget S.diagram
      (S.pointing (bot n).size e)).app _).app m) (h₀ c)).trans ?_
    exact eq_of_heq (NerveSection.app_congr_heq a
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))

end Canon.CellPattern
