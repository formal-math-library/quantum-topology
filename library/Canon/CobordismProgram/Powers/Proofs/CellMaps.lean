import Canon.CobordismLow.Powers.Proofs.Cell
import Canon.HigherCat.LoopGamma
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds

/-!
# Maps out of a walking cell

Maps out of the walking cell of multi-index `k` into an injectively fibrant `n`-fold Segal space
are weakly equivalent to its cells of multi-index `k`, by evaluation at the generic cell.  This is
the coherent Yoneda lemma for globular diagrams, read on the diagrams that are constant on
Segal's category.

## Main results

* `CobordismProgram.Powers.isWeakEquivalence_mapEval_cellShape`
* `CobordismProgram.Powers.precomp_cellShape_toZero_comp_mapEval`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismProgram.Powers

open Canon CobordismLow.Powers HigherCat.Bridge

variable {n : ℕ}

/-- The projection of the indices of diagrams to the multi-indices. -/
abbrev forgetPointed (n : ℕ) : Index n ⥤ (MultiSimplex n)ᵒᵖ :=
  CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ

/-- Diagrams constant on Segal's category have the maps of their values. -/
theorem isIso_reindexMap_forgetPointed (X G : MultiSimplicialSpace.{0} n) :
    IsIso (reindexMap (forgetPointed n) X G) := by
  have : ∀ l, IsIso ((reindexMap (forgetPointed n) X G).app l) := fun l => by
    rw [isIso_iff_bijective]
    refine ⟨fun φ φ' h => NatTrans.ext (funext fun k => congrArg
      (fun ψ => ψ.app (((0 : ℕ), k) : Index n)) h), fun φ => ?_⟩
    let ψ : X ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ G :=
      { app := fun k => φ.app (((0 : ℕ), k) : Index n)
        naturality := fun k k' f => by
          exact φ.naturality (X := (((0 : ℕ), k) : Index n)) (Y := (((0 : ℕ), k') : Index n))
            (𝟙 _, f) }
    refine ⟨ψ, NatTrans.ext (funext fun d => ?_)⟩
    obtain ⟨m, k⟩ := d
    have h := φ.naturality (X := (((0 : ℕ), k) : Index n)) (Y := ((m, k) : Index n))
      (HigherCat.SegalGamma.unitHom m, 𝟙 k)
    exact ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (G.map_id k).symm).trans h.symm)).trans
      ((congrArg (· ≫ _) ((X ⋙ tensorRight (SSet.stdSimplex.obj l.unop)).map_id k)).trans
        (Category.id_comp _))
  exact NatIso.isIso_of_isIso_app _

/-- The collapsed pairs out of the initial object of Segal's category form the walking cell. -/
noncomputable def pairsToCellDiagram (k : MultiSimplex n) :
    HigherCat.GlobularYoneda.pairs (C := HigherCat.SegalGamma) (0 : ℕ) k Set.univ ⋙
      HigherCat.discrete ⟶ cellDiagram k where
  app d :=
    { app := fun c => ↾fun x =>
        (ULift.up (Quot.lift (Quot.mk _) (fun _ _ h => h.elim (congrArg _) fun ⟨q, _, hq, hc⟩ =>
            Quot.sound ⟨q.1, hq, q.2, hc⟩) x.2) :
          ULift.{0} (Quot (HigherCat.NUpleSimplicialSpace.CellRel (l := d.2.unop) (k := k))))
      naturality := fun _ _ _ => rfl }
  naturality := by
    rintro d d' u
    refine SSet.hom_ext fun c => ?_
    ext ⟨γ, f⟩
    induction f using Quot.inductionOn with
    | _ f => rfl

/-- The collapsed pairs out of the initial object are the walking cell. -/
theorem isIso_pairsToCellDiagram (k : MultiSimplex n) : IsIso (pairsToCellDiagram k) := by
  have : ∀ d c, IsIso (((pairsToCellDiagram k).app d).app c) := fun d c => by
    rw [isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, f⟩ ⟨γ', f'⟩ h
      refine Prod.ext (HigherCat.SegalGamma.hom_zero_ext γ γ') ?_
      induction f using Quot.inductionOn with
      | _ f =>
        induction f' using Quot.inductionOn with
        | _ f' =>
          exact congrArg (Quot.map (fun t => t) fun _ _ ⟨i, hi, v, hv⟩ =>
            Or.inr ⟨⟨i, v⟩, trivial, hi, hv⟩) (congrArg ULift.down h)
    · rintro ⟨w⟩
      induction w using Quot.inductionOn with
      | _ f => exact ⟨(HigherCat.SegalGamma.unitHom _, Quot.mk _ f), rfl⟩
  have : ∀ d, IsIso ((pairsToCellDiagram k).app d) := fun d => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Evaluation at the generic cell identifies the maps out of a walking cell into an injectively
fibrant `n`-fold Segal space with its cells. -/
theorem isWeakEquivalence_mapEval_cellShape {G : MultiSimplicialSpace.{0} n}
    (hG : IsInjectivelyFibrant G) (hN : G.IsNFoldSegalSpace) (k : MultiSimplex n) :
    IsWeakEquivalence (mapEval (cellShape k) G (op k) (cellPoint (𝟙 k))) := by
  let H : Diagram n := forgetPointed n ⋙ G
  let P := HigherCat.GlobularYoneda.pairs (C := HigherCat.SegalGamma) (0 : ℕ) k Set.univ ⋙
    HigherCat.discrete
  let x₀ : (P.obj (((0 : ℕ), op k) : Index n)) _⦋0⦌ :=
    HigherCat.GlobularYoneda.point (C := HigherCat.SegalGamma) (0 : ℕ) k Set.univ
  have hH : IsInjectivelyFibrant H :=
    (MultiSimplicialSpace.isInjectivelyFibrant_constantLevels hG).comp_equivalence
      (indexEquivalence n)
  have := isIso_reindexMap_forgetPointed (cellShape k) G
  have := isIso_pairsToCellDiagram k
  have : IsIso (mapSpace.precomp (pairsToCellDiagram k) H) :=
    Iso.isIso_hom (mapSpace.isoOfIso (asIso (pairsToCellDiagram k)).symm H)
  have hW : IsWeakEquivalence (toCoherentNat P H ≫
      HigherCat.coherentNat.evalAt (G := H) (F := P) (((0 : ℕ), op k) : Index n) x₀) := by
    refine (isWeakEquivalence_toCoherentNat _ hH).comp ((isWeakEquivalence_iff _).2 ?_)
    refine HigherCat.GlobularYoneda.isWeakEquivalence_evalAt_point k
      (fun _ => hH.kanComplex_obj _) fun i l m => ?_
    exact (isNFoldSegal_of_canon hN).2 i l m
  have key : mapEval (cellShape k) G (op k) (cellPoint (𝟙 k)) =
      reindexMap (forgetPointed n) (cellShape k) G ≫ mapSpace.precomp (pairsToCellDiagram k) H ≫
        toCoherentNat P H ≫
          HigherCat.coherentNat.evalAt (F := P) (((0 : ℕ), op k) : Index n) x₀ := by
    rw [toCoherentNat_comp_evalAt]
    ext q φ
    rfl
  rw [key]
  exact (IsWeakEquivalence.of_isIso _).comp ((IsWeakEquivalence.of_isIso _).comp hW)

/-- Restriction along the collapse of a walking cell gives the degenerate cells. -/
theorem precomp_cellShape_toZero_comp_mapEval (G : MultiSimplicialSpace.{0} n)
    (k : MultiSimplex n) :
    mapSpace.precomp ((HigherCat.NUpleSimplicialSpace.cell.{0} n).map (HigherCat.toZero k)) G ≫
        mapEval (cellShape k) G (op k) (cellPoint (𝟙 k)) =
      mapEval (cellShape (HigherCat.zeroIndex n)) G (op (HigherCat.zeroIndex n))
          (cellPoint (𝟙 _)) ≫ G.map (HigherCat.toZero k).op := by
  ext q φ
  let φ' : cellShape (HigherCat.zeroIndex n) ⋙ tensorRight (SSet.stdSimplex.obj q.unop) ⟶ G := φ
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ'.naturality (HigherCat.toZero k).op) q)
    (((((cellShape (HigherCat.zeroIndex n)).obj (op (HigherCat.zeroIndex n))).map
      (SimplexCategory.const q.unop ⦋0⦌ 0).op (cellPoint (𝟙 _))), mapSpace.idSimplex q) :
      ((cellShape (HigherCat.zeroIndex n)).obj (op (HigherCat.zeroIndex n))).obj q ×
        (SSet.stdSimplex.obj q.unop).obj q)
  refine Eq.trans ?_ h
  refine congrArg ((φ'.app (op k)).app q) (Prod.ext ?_ rfl)
  exact congrArg ULift.up (congrArg (Quot.mk _) (funext fun _ => Subsingleton.elim _ _))

end CobordismProgram.Powers
