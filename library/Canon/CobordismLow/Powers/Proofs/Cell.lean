import Canon.CobordismLow.Powers.Proofs.CorePower
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.Lemmas.HigherCat.GlobularYoneda

/-!
# The objects of a power by a walking cell

The objects of the globular power of a complete `n`-fold Segal space by the walking cell of
multi-index `k` are its cells of multi-index `k`: the comparison evaluates at the generic cell.
The constant objects go to the degenerate cells.

## Main definitions and results

* `CobordismLow.Powers.cellShape`: the walking cell as a multi-simplicial space.
* `CobordismLow.Powers.mapEval`: the evaluation of maps of diagrams at a vertex.
* `CobordismLow.Powers.cellEval`: the objects of a cell power as cells.
* `CobordismLow.Powers.isWeakEquivalence_cellEval`, `constPow_comp_cellEval`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismLow.Powers

open Canon Canon.GammaSpace HigherCat.Bridge

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- The walking cell of a multi-index, as a multi-simplicial space. -/
abbrev cellShape (k : MultiSimplex n) : MultiSimplicialSpace.{0} n :=
  (HigherCat.NUpleSimplicialSpace.cell.{0} n).obj k

/-- The cell of a map of multi-indices. -/
abbrev cellPoint {k l : MultiSimplex n} (f : l ⟶ k) : ((cellShape k).obj (op l)) _⦋0⦌ :=
  ULift.up (Quot.mk _ f)

/-- The generic cell in every simplicial degree. -/
abbrev cellPointAt (k : MultiSimplex n) (q : SimplexCategoryᵒᵖ) :
    ((cellShape k).obj (op k)).obj q :=
  ((cellShape k).obj (op k)).map (SimplexCategory.const q.unop ⦋0⦌ 0).op (cellPoint (𝟙 k))

/-- The walking cell at a multi-index as a diagram. -/
abbrev cellDiagram (k : MultiSimplex n) : Diagram n :=
  CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
    (HigherCat.NUpleSimplicialSpace.cell.{0} n).obj k

/-- The evaluation of maps of diagrams at a vertex. -/
def mapEval {J : Type} [SmallCategory J] (F G : J ⥤ SSet.{0}) (d : J) (x : (F.obj d) _⦋0⦌) :
    mapSpace F G ⟶ G.obj d where
  app l := ↾fun φ =>
    (φ.app d).app l ((F.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x, mapSpace.idSimplex l)
  naturality l l' a := by
    ext φ
    refine Eq.trans ?_ (NatTrans.naturality_apply (φ.app d) a _)
    refine congrArg ((φ.app d).app l') (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ ((F.obj d).map_comp_apply _ a x)
      exact congrArg (fun t => (F.obj d).map (Quiver.Hom.op t) x) (Subsingleton.elim _ _)
    · exact SSet.stdSimplex.objEquiv.injective
        ((Category.id_comp a.unop).trans (Category.comp_id a.unop).symm)

/-- The coherent transformation of a map evaluates as the map does. -/
theorem toCoherentNat_comp_evalAt (F G : Diagram n) (d : Index n) (x : (F.obj d) _⦋0⦌) :
    toCoherentNat F G ≫ HigherCat.coherentNat.evalAt (F := F) (G := G) d x = mapEval F G d x := by
  ext l φ
  have key : ∀ (y : (G.obj d).obj l) (a : d ⟶ d), a = 𝟙 d →
      (G.map a).app l ((SSet.yonedaEquiv.symm y).app l (mapSpace.idSimplex l)) = y := by
    rintro y _ rfl
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id d) l) _).trans ?_
    exact SSet.yonedaEquiv.apply_symm_apply y
  refine Eq.trans ?_ (key _ (𝟙 d ≫ (ComposableArrows.mk₀ d).map (homOfLE (Fin.zero_le _)))
    ((Category.id_comp _).trans ((ComposableArrows.mk₀ d).map_id _)))
  rfl

/-- The objects of a power by a walking cell as cells: the degenerate cell evaluated at the
generic one. -/
noncomputable def cellEval (Z : GammaSpace.{0} n) (k : MultiSimplex n) :
    (cotensor Z (cellShape k)).obj (SegalGamma.mk 1, op (HigherCat.zeroIndex n)) ⟶
      Z.obj (SegalGamma.mk 1, op k) :=
  (cotensor Z (cellShape k)).map (X := (SegalGamma.mk 1, op (HigherCat.zeroIndex n)))
      (Y := (SegalGamma.mk 1, op k)) (𝟙 _, (HigherCat.toZero k).op) ≫
    evalPow Z (cellShape k) (SegalGamma.mk 1, op k) (cellPoint (𝟙 k))

/-- The constant objects go to the degenerate cells. -/
theorem constPow_comp_cellEval (Z : GammaSpace.{0} n) (k : MultiSimplex n) :
    (constPow Z (cellShape k)).app (SegalGamma.mk 1, op (HigherCat.zeroIndex n)) ≫ cellEval Z k =
      Z.map (X := (SegalGamma.mk 1, op (HigherCat.zeroIndex n)))
        (Y := (SegalGamma.mk 1, op k)) (𝟙 _, (HigherCat.toZero k).op) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((constPow Z (cellShape k)).naturality _).symm).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (constPow_app_comp_evalPow Z (cellShape k) _ _)).trans
    (Category.comp_id _)

/-- The maps to the collapsed pairs from the product of the walking cell with the diagram
corepresented by the one-element set at the zero index. -/
noncomputable def pairsToCell (k : MultiSimplex n) :
    HigherCat.GlobularYoneda.pairs (C := HigherCat.SegalGamma) (1 : ℕ) k Set.univ ⋙
        HigherCat.discrete ⟶
      (indexEquivalence n).functor ⋙ (constantLevels (cellShape k) ⊗
        mapSpace.corep ((SegalGamma.mk 1, op (HigherCat.zeroIndex n)) :
          SegalGamma × (MultiSimplex n)ᵒᵖ)) where
  app d :=
    { app := fun c => ↾fun x =>
        ((ULift.up (Quot.lift (Quot.mk _) (fun _ _ h => h.elim (congrArg _) fun ⟨q, _, hq, hc⟩ =>
            Quot.sound ⟨q.1, hq, q.2, hc⟩) x.2) :
          ULift.{0} (Quot (HigherCat.NUpleSimplicialSpace.CellRel (l := d.2.unop) (k := k)))),
          ((toCanonGamma.map x.1, (HigherCat.toZero d.2.unop).op) :
            ((SegalGamma.mk 1, op (HigherCat.zeroIndex n)) : SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶
              (toCanonGamma.obj d.1, d.2)))
      naturality := fun _ _ _ => rfl }
  naturality := by
    rintro d d' u
    refine SSet.hom_ext fun c => ?_
    ext ⟨γ, f⟩
    induction f using Quot.inductionOn with
    | _ f =>
      refine Prod.ext rfl (Prod.ext (toCanonGamma.map_comp _ _) ?_)
      exact Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)

/-- The product is the diagram of the collapsed pairs. -/
theorem isIso_pairsToCell (k : MultiSimplex n) : IsIso (pairsToCell k) := by
  have : ∀ d c, IsIso (((pairsToCell k).app d).app c) := fun d c => by
    rw [isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, f⟩ ⟨γ', f'⟩ h
      obtain rfl : γ = γ' :=
        gammaEquivalence.functor.map_injective (congrArg (fun t => t.2.1) h)
      induction f using Quot.inductionOn with
      | _ f =>
        induction f' using Quot.inductionOn with
        | _ f' =>
          have h₁ := congrArg (fun t => t.1.down) h
          refine Prod.ext rfl ?_
          exact congrArg (Quot.map (fun t => t) fun _ _ ⟨i, hi, v, hv⟩ =>
            Or.inr ⟨⟨i, v⟩, trivial, hi, hv⟩) h₁
    · rintro ⟨⟨w⟩, a⟩
      induction w using Quot.inductionOn with
      | _ f =>
        refine ⟨(gammaEquivalence.functor.preimage a.1, Quot.mk _ f), Prod.ext rfl
          (Prod.ext (gammaEquivalence.functor.map_preimage a.1) ?_)⟩
        exact Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  have : ∀ d, IsIso ((pairsToCell k).app d) := fun d => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

variable {Z : GammaSpace.{0} n}

/-- The objects of the power by a walking cell are the cells of that multi-index. -/
theorem isWeakEquivalence_cellEval (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) (k : MultiSimplex n) :
    Canon.IsWeakEquivalence (cellEval Z k) := by
  let j : SegalGamma × (MultiSimplex n)ᵒᵖ := (SegalGamma.mk 1, op (HigherCat.zeroIndex n))
  let P := HigherCat.GlobularYoneda.pairs (C := HigherCat.SegalGamma) (1 : ℕ) k Set.univ ⋙
    HigherCat.discrete
  let x₀ : (P.obj (((1 : ℕ), op k) : HigherCat.SegalGamma × _)) _⦋0⦌ :=
    HigherCat.GlobularYoneda.point (C := HigherCat.SegalGamma) (1 : ℕ) k Set.univ
  have : IsIso (pairsToCell k) := isIso_pairsToCell k
  have hG : Canon.IsInjectivelyFibrant (ofIndex Z) := hZ'.comp_equivalence (indexEquivalence n)
  let c : (cotensor Z (cellShape k)).obj j ⟶ mapSpace _ (ofIndex Z) :=
    (mapSpace.evalCorep j (cotensor Z (cellShape k))).inv ≫
      (mapSpace.diagramExpIso _ _ Z).hom ≫ reindexMap (indexEquivalence n).functor _ _ ≫
        mapSpace.precomp (pairsToCell k) (ofIndex Z)
  have hc : Canon.IsWeakEquivalence c := by
    have : IsIso (mapSpace.precomp (pairsToCell k) (ofIndex Z)) :=
      Iso.isIso_hom (mapSpace.isoOfIso (asIso (pairsToCell k)).symm (ofIndex Z))
    exact IsWeakEquivalence.of_isIso _
  have hW : Canon.IsWeakEquivalence (toCoherentNat _ (ofIndex Z) ≫
      HigherCat.coherentNat.evalAt (G := ofIndex Z) (F := P)
        (((1 : ℕ), op k) : HigherCat.SegalGamma × _) x₀) := by
    refine (isWeakEquivalence_toCoherentNat _ hG).comp ((isWeakEquivalence_iff _).2 ?_)
    refine HigherCat.GlobularYoneda.isWeakEquivalence_evalAt_point k (fun _ => hG.kanComplex_obj _)
      fun i l m => ?_
    have hg := (isSymmetricMonoidal_ofGammaSpace hZ.toIsSymmetricMonoidalNFoldSegalSpace).1
      (1 : ℕ)
    have e := hg.2 i l m
    let f := (HigherCat.freezeFunctor i l).map (HigherCat.toZero m)
    have e' : (ofIndex Z).map
        (X := (((1 : ℕ) : HigherCat.SegalGamma),
          op ((HigherCat.freezeFunctor i l).obj (HigherCat.zeroIndex n))))
        (Y := (((1 : ℕ) : HigherCat.SegalGamma), op ((HigherCat.freezeFunctor i l).obj m)))
        (𝟙 _, f.op) = ((ofGammaSpace Z).obj (1 : ℕ)).map f.op :=
      congrArg Z.map (show ((toCanonGamma.map (@CategoryStruct.id HigherCat.SegalGamma _ (1 : ℕ)),
          f.op) :
        (SegalGamma.mk 1, op ((HigherCat.freezeFunctor i l).obj (HigherCat.zeroIndex n))) ⟶
          (SegalGamma.mk 1, op ((HigherCat.freezeFunctor i l).obj m))) = (𝟙 _, f.op) from
        Prod.ext (toCanonGamma.map_id _) rfl)
    rw [e']
    exact e
  have key : cellEval Z k = c ≫ toCoherentNat P _ ≫ HigherCat.coherentNat.evalAt (F := P)
      (((1 : ℕ), op k) : HigherCat.SegalGamma × _) x₀ := by
    rw [toCoherentNat_comp_evalAt]
    ext q y
    refine Eq.trans ?_ (congrArg
      (fun z => (((ihom.ev (constantLevels (cellShape k))).app Z).app
        (SegalGamma.mk 1, op k)).app q
          (cellPointAt k q, ((cotensor Z (cellShape k)).map (X := j) (Y := (SegalGamma.mk 1, op k))
            (𝟙 _, (HigherCat.toZero k).op)).app q z))
      (show ((cotensor Z (cellShape k)).obj j).map
          (SSet.stdSimplex.objEquiv.{0} (mapSpace.idSimplex q)).op y = y by
        rw [show SSet.stdSimplex.objEquiv.{0} (mapSpace.idSimplex q) = 𝟙 _ from
          Equiv.apply_symm_apply _ _, op_id, CategoryTheory.Functor.map_id_apply])).symm
    rfl
  rw [key]
  exact hc.comp hW

end CobordismLow.Powers
