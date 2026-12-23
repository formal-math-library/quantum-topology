import Canon.CobordismSingularities.LoopMorphisms
import Canon.CobordismSingularities.Proofs.Assembly.Core
import Canon.CobordismSingularities.Proofs.Assembly.Sums
import Canon.Lemmas.CobordismSingularities.LoopEvaluation

/-!
# Functors and their values at cells out of the unit, from coherent transformations

Let `ι : B ⟶ A` be a map of `Γ`-objects, and let a family of cells of `A` out of the unit be given,
whose targets come from a family of closed cells of `B`.  The pointed cells, `ι` and the two
families give a square of diagrams.  If its coherent transformations into the diagram of `C` are
weakly equivalent to their homotopy fibre product, then the functors out of `A` are weakly
equivalent to the pairs of a functor out of `B` and a family of arrows out of the unit with the
targets given by that functor.

## Main results

* `CobordismSingularities.eval_eq_precomp`: evaluation at a cell through the comparison.
* `CobordismSingularities.cellNat_comp`: the map of a cell is natural in the `Γ`-object.
* `CobordismSingularities.pairsDiagramSquare`: the square of diagrams.
* `CobordismSingularities.isWeakEquivalence_lift_evalCells`: the comparison with the pairs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.Local (Diagram sigmaDiagram sigmaι sigmaMap sigmaDesc)

noncomputable section

namespace CobordismSingularities

variable {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Evaluation at a cell is the comparison followed by restriction along the map of the cell. -/
theorem eval_eq_precomp {c : Fin n → SimplexCategory} (P : UnitPart c)
    (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hp : P.IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    UnitPart.eval P p hp C =
      coreToCoherentNat A C ≫
        coherentNat.precomp (P.cellNat p hp) (Functor.uncurry.obj C) := by
  refine Eq.trans ?_ (coherentNat.precomp_comp _ _ _)
  refine congrArg (coherentNat.precomp · (Functor.uncurry.obj C)) ?_
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Prod.ext ?_ ?_
  · rfl
  · exact congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _)

/-- Maps into the factors with one first map, as one map into the product. -/
theorem piLift_eq_comp {J : Type} {W X : SSet.{0}} {K : J → SSet.{0}} (e : W ⟶ X)
    {g : ∀ j, X ⟶ K j} {f : ∀ j, W ⟶ K j} (h : ∀ j, f j = e ≫ g j) :
    Pi.lift f = e ≫ Pi.lift g :=
  Limits.Pi.hom_ext _ _ fun j => by rw [Pi.lift_π, Category.assoc, Pi.lift_π, h]

/-- The image of a cell under a map of `Γ`-objects. -/
abbrev cellImage (ι : B ⟶ A) {c : Fin n → SimplexCategory}
    (q : ((B.obj (1 : ℕ)).obj (op c)) _⦋0⦌) : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌ :=
  ((ι.app (1 : ℕ)).app (op c)).app _ q

/-- The map of a cell is natural in the `Γ`-object. -/
theorem cellNat_comp (ι : B ⟶ A) {c : Fin n → SimplexCategory} (P : UnitPart c)
    (q : ((B.obj (1 : ℕ)).obj (op c)) _⦋0⦌) (hq : P.IsTrivialOn q)
    (hq' : P.IsTrivialOn (cellImage ι q)) :
    P.cellNat q hq ≫ Functor.uncurry.map ι = P.cellNat (cellImage ι q) hq' := by
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  change ((ι.app X.1).app X.2).app Δ (((B.obj X.1).obj X.2).map _ _) =
    ((A.obj X.1).obj X.2).map _ _
  rw [NatTrans.naturality_apply]
  refine congrArg _ ?_
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (ι.naturality (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2)) X.2) (op ⦋0⦌))
    (((B.obj (1 : ℕ)).map s.down.1.1.op).app _ q)
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((ι.app (1 : ℕ)).naturality s.down.1.1.op) (op ⦋0⦌)) q
  exact h₁.trans (congrArg _ h₂)

/-- The map of pointed cells given by the inclusion of targets. -/
abbrev targetCells (i : Fin n) :
    pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex n i.val)) ⟶
      pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))) :=
  Functor.whiskerRight (pointedCellMap (targetHom i) (outOfUnit_comp_targetHom i))
    (uliftFunctor.{0, 0} ⋙ SimplicialObject.const (Type 0))

/-- The target of the map of an arrow out of the unit is the map of its target. -/
theorem targetCells_comp_cellNat (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p) :
    targetCells i ≫ (UnitPart.outOfUnit i _).cellNat p hp =
      (UnitPart.looped i.val _).cellNat
        (((A.obj (1 : ℕ)).map (targetHom i).op).app _ p) hp.target := by
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine congrArg (fun t => ((A.obj X.1).obj X.2).map _
    (((A.map (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2)).app X.2).app _ t)) ?_
  show ((A.obj (1 : ℕ)).map (s.down.1.1 ≫ targetHom i).op).app _ p = _
  rw [op_comp, Functor.map_comp]
  rfl

section Family

variable (ι : B ⟶ A) (i : Fin n) {J : Type}
  {p : J → ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌}
  (hp : ∀ j, (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn (p j))
  {q : J → ((B.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
  (hq : ∀ j, (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (q j))

/-- The closed cells of a family, as a map out of the disjoint union of their pointed cells. -/
abbrev closedCellsMap :
    sigmaDiagram (fun _ : J =>
      pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex n i.val))) ⟶
        Functor.uncurry.obj B :=
  sigmaDesc fun j => (UnitPart.looped i.val _).cellNat (q j) (hq j)

/-- The arrows out of the unit of a family, as a map out of the disjoint union of their pointed
cells. -/
abbrev arrowCellsMap :
    sigmaDiagram (fun _ : J =>
      pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1)))) ⟶
        Functor.uncurry.obj A :=
  sigmaDesc fun j => (UnitPart.outOfUnit i _).cellNat (p j) (hp j)

variable {ι i hp hq}

/-- **The square of diagrams** of a family of arrows out of the unit with targets in `B`. -/
theorem pairsDiagramSquare
    (h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j)) :
    closedCellsMap i hq ≫ Functor.uncurry.map ι =
      sigmaMap (fun _ : J => targetCells i) ≫ arrowCellsMap i hp := by
  refine CobordismLow.Local.sigma_hom_ext fun j => ?_
  rw [← Category.assoc, ← Category.assoc, sigmaι_desc, sigmaι_map, Category.assoc, sigmaι_desc,
    targetCells_comp_cellNat]
  have hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (cellImage ι (q j)) :=
    (h j).symm ▸ (hp j).target
  rw [cellNat_comp ι _ (q j) (hq j) hq']
  congr 1
  exact h j

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Evaluation at the closed cells of a family, through the comparison. -/
theorem piLift_loopObjectsEval :
    Pi.lift (fun j => loopObjectsEval i (q j) (hq j) C) =
      (coreToCoherentNat B C ≫
        coherentNat.precomp (closedCellsMap i hq) (Functor.uncurry.obj C)) ≫
          coherentNatSigma _ (Functor.uncurry.obj C) := by
  rw [Category.assoc, precomp_sigmaDesc_coherentNatSigma]
  exact piLift_eq_comp _ fun j => eval_eq_precomp _ _ _ _

/-- Evaluation at the arrows out of the unit of a family, through the comparison. -/
theorem piLift_loopUnitArrowsEval :
    Pi.lift (fun j => loopUnitArrowsEval i (p j) (hp j) C) =
      (coreToCoherentNat A C ≫
        coherentNat.precomp (arrowCellsMap i hp) (Functor.uncurry.obj C)) ≫
          coherentNatSigma _ (Functor.uncurry.obj C) := by
  rw [Category.assoc, precomp_sigmaDesc_coherentNatSigma]
  exact piLift_eq_comp _ fun j => eval_eq_precomp _ _ _ _

/-- The square of restriction and evaluation commutes strictly. -/
theorem coreRestrict_evalCells
    (h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j)) :
    coreRestrict ι C ≫ Pi.lift (fun j => loopObjectsEval i (q j) (hq j) C) =
      Pi.lift (fun j => loopUnitArrowsEval i (p j) (hp j) C) ≫
        Limits.Pi.map fun _ : J => loopTarget i C := by
  refine Limits.Pi.hom_ext _ _ fun j => ?_
  rw [Category.assoc, Pi.lift_π, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc,
    loopUnitArrowsEval_comp_loopTarget]
  have hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (cellImage ι (q j)) :=
    (h j).symm ▸ (hp j).target
  have e : loopObjectsEval i (cellImage ι (q j)) hq' C =
      coreRestrict ι C ≫ loopObjectsEval i (q j) (hq j) C := by
    show UnitPart.eval _ _ hq' C = coreRestrict ι C ≫ UnitPart.eval _ _ (hq j) C
    rw [eval_eq_precomp, eval_eq_precomp, ← Category.assoc (coreRestrict ι C),
      precomp_coreToCoherentNat, Category.assoc, ← coherentNat.precomp_comp, cellNat_comp]
  refine e.symm.trans ?_
  congr 1
  exact h j

/-- **Functors are pairs.** If the coherent transformations out of the square of diagrams of a
family of arrows out of the unit are weakly equivalent to their homotopy fibre product, the
functors out of `A` are weakly equivalent to the pairs of a functor out of `B` and arrows out of
the unit with the targets that it gives. -/
theorem isWeakEquivalence_lift_evalCells
    (hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d))
    (h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j))
    {w : coherentNat.precomp (Functor.uncurry.map ι) (Functor.uncurry.obj C) ≫
        coherentNat.precomp (closedCellsMap i hq) (Functor.uncurry.obj C) =
      coherentNat.precomp (arrowCellsMap i hp) (Functor.uncurry.obj C) ≫
        coherentNat.precomp (sigmaMap fun _ : J => targetCells i) (Functor.uncurry.obj C)}
    (hw : IsWeakEquivalence (hoPullback.lift w)) :
    IsWeakEquivalence
      (hoPullback.lift (coreRestrict_evalCells (C := C) (hp := hp) (hq := hq) h)) := by
  let G := Functor.uncurry.obj C
  let S₀ := fun _ : J => pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex n i.val))
  let S₁ := fun _ : J =>
    pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1)))
  have w₁ : coreRestrict ι C ≫ coreToCoherentNat B C ≫
        coherentNat.precomp (closedCellsMap i hq) G =
      (coreToCoherentNat A C ≫ coherentNat.precomp (arrowCellsMap i hp) G) ≫
        coherentNat.precomp (sigmaMap fun _ : J => targetCells i) G := by
    rw [← Category.assoc, precomp_coreToCoherentNat, Category.assoc, w, ← Category.assoc]
  have h₁ := isWeakEquivalence_coreSquare hK ι hw w₁
  have : SSet.KanComplex (symmMonoidalFun B C).core := Bridge.kanComplex_coherentNat _ hK
  have := Bridge.kanComplex_coherentNat (sigmaDiagram S₀) hK
  have := Bridge.kanComplex_coherentNat (sigmaDiagram S₁) hK
  have : SSet.KanComplex (loopObjects i C) := Bridge.kanComplex_coherentNat _ hK
  have : SSet.KanComplex (loopUnitArrows i C) := Bridge.kanComplex_coherentNat _ hK
  have : SSet.KanComplex (∏ᶜ fun j => coherentNat (S₀ j) G) :=
    kanComplex_pi fun _ : J => loopObjects i C
  have : SSet.KanComplex (∏ᶜ fun j => coherentNat (S₁ j) G) :=
    kanComplex_pi fun _ : J => loopUnitArrows i C
  have := isIso_coherentNat_sigma S₀ G
  have := isIso_coherentNat_sigma S₁ G
  have hf : (coreToCoherentNat B C ≫ coherentNat.precomp (closedCellsMap i hq) G) ≫
        coherentNatSigma S₀ G =
      𝟙 _ ≫ Pi.lift (fun j => loopObjectsEval i (q j) (hq j) C) := by
    rw [Category.id_comp, piLift_loopObjectsEval]
  have hg : coherentNat.precomp (sigmaMap fun _ : J => targetCells i) G ≫ coherentNatSigma S₀ G =
      coherentNatSigma S₁ G ≫ Limits.Pi.map fun _ : J => loopTarget i C :=
    precomp_sigmaMap_coherentNatSigma _ G
  have w₂ : (coreRestrict ι C ≫ 𝟙 _) ≫ Pi.lift (fun j => loopObjectsEval i (q j) (hq j) C) =
      ((coreToCoherentNat A C ≫ coherentNat.precomp (arrowCellsMap i hp) G) ≫
        coherentNatSigma S₁ G) ≫ Limits.Pi.map fun _ : J => loopTarget i C := by
    rw [Category.comp_id, ← piLift_loopUnitArrowsEval]
    exact coreRestrict_evalCells h
  rw [hoPullback.lift_congr (coreRestrict_evalCells (C := C) (hp := hp) (hq := hq) h)
    (Category.comp_id (coreRestrict ι C)).symm piLift_loopUnitArrowsEval]
  exact (isWeakEquivalence_hoPullback_lift_comp_iff (isWeakEquivalence_id _)
    (isWeakEquivalence_of_isIso (coherentNatSigma S₁ G))
    (isWeakEquivalence_of_isIso (coherentNatSigma S₀ G)) hf hg w₁ w₂).2 h₁

end Family

end CobordismSingularities

end
