import Canon.HigherFusion.Ribbon.Proofs.RaisedCells
import Canon.HigherFusion.Ribbon.Proofs.TurnApp
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSplitting

/-!
# Agreement with the candidates descends along split steps

On a cell with two heights whose value at an element has split monomorphisms as steps, a morphism
to the shifted element that agrees with the candidates of the turn after restriction to the upper
height does so after restriction to the lower one.

## Main results

* `HigherFusion.isTurn_lower_of_upper`: the descent.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- Around a commutative square of arrows the morphisms pulled back agree. -/
theorem PseudoSection.pullShift_square {D : Type} [SmallCategory D] {P : D ⥤ Type} {K : D ⥤ Cat}
    (φ : PseudoSection P K) (α : P ⟶ P) {d d₁ d₂ d' : D} {f : d ⟶ d₁} {g : d₁ ⟶ d'}
    {f' : d ⟶ d₂} {g' : d₂ ⟶ d'} (h : f ≫ g = f' ≫ g') (x : P.obj d)
    (T : φ.obj x ⟶ φ.obj (α.app d x)) :
    Conjugate (φ.pullShift α g (P.map f x) (φ.pullShift α f x T))
      (φ.pullShift α g' (P.map f' x) (φ.pullShift α f' x T)) :=
  (φ.pullShift_comp α f g x T).symm.trans
    ((φ.pullShift_congr α h rfl (Conjugate.refl T)).trans (φ.pullShift_comp α f' g' x T))

/-- Around a commutative square of arrows the images of an element agree. -/
theorem map_square_apply {D : Type} [SmallCategory D] (P : D ⥤ Type) {d d₁ d₂ d' : D}
    {f : d ⟶ d₁} {g : d₁ ⟶ d'} {f' : d ⟶ d₂} {g' : d₂ ⟶ d'} (h : f ≫ g = f' ≫ g')
    (x : P.obj d) : P.map g (P.map f x) = P.map g' (P.map f' x) :=
  (P.map_comp_apply f g x).symm.trans
    ((congrArg (fun k => P.map k x) h).trans (P.map_comp_apply f' g' x))

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : FramedPictureCell} {σ : PseudoSection (framedSet X) (cellGroupoids E)} {e : BoxCell}

/-- The candidates at equal elements. -/
theorem turnCandidate_congr {c : BoxCell} (hc : HasOneGap c)
    {y y' : (framedSet X).obj (op c)} (h : y = y') :
    Conjugate (turnCandidate θ σ hc y) (turnCandidate θ σ hc y') := by
  subst h
  exact Conjugate.refl _

/-- The lower inclusion keeps the indices of the first two directions. -/
theorem BoxCell.index_lowerOperator {B : ℝ} (h : ∀ s, (e.cell.I 2).b 0 s < B)
    (hl : e.cell.len 2 = 0) (i : Fin 3) (hi : i ≠ 2) (j : Fin (e.cell.len i + 1)) :
    ((e.lowerOperator B h hl).1.2 i j : ℕ) = j := by
  fin_cases i
  exacts [rfl, rfl, absurd rfl hi]

/-- The upper inclusion keeps the indices of the first two directions. -/
theorem BoxCell.index_upperOperator {B : ℝ} (h : ∀ s, (e.cell.I 2).b 0 s < B) (i : Fin 3)
    (hi : i ≠ 2) (j : Fin ((e.upper B).cell.len i + 1)) :
    ((e.upperOperator B h).1.2 i j : ℕ) = j := by
  fin_cases i
  exacts [rfl, rfl, absurd rfl hi]

/-- Into a value with split monomorphisms as steps, morphisms on two heights that agree at the
upper one agree. -/
theorem hom_ext_upper {B : ℝ} (h : ∀ s, (e.cell.I 2).b 0 s < B)
    {a b : (cellGroupoids E).obj (op (e.withUpper B h))} {f g : a ⟶ b}
    (hb : ∀ ⦃t t'⦄ (l : t ⟶ t'), IsSplitMono (b.of.map l))
    (hfg : ((cellGroupoids E).map (e.upperOperator B h).op).toFunctor.map f =
      ((cellGroupoids E).map (e.upperOperator B h).op).toFunctor.map g) : f = g :=
  gridDiagram.hom_ext_last hb fun r s =>
    congrArg (gridDiagram.gap (k := op (BoxCell.toIndex.obj (e.upper B))) r s 0).map hfg

/-- **Agreement at the upper height descends to the lower one along split steps.** -/
theorem isTurn_lower_of_upper {B : ℝ} (h : ∀ s, (e.cell.I 2).b 0 s < B) (hl : e.cell.len 2 = 0)
    (x : (framedSet X).obj (op (e.withUpper B h)))
    (T : σ.obj x ⟶ σ.obj ((turnShift X).app (op (e.withUpper B h)) x))
    (hmono : ∀ ⦃t t'⦄ (l : t ⟶ t'), IsSplitMono ((σ.obj x).of.map l))
    (hup : IsTurn θ σ ((framedSet X).map (e.upperOperator B h).op x)
      (σ.pullShift (turnShift X) (e.upperOperator B h).op x T)) :
    IsTurn θ σ ((framedSet X).map (e.lowerOperator B h hl).op x)
      (σ.pullShift (turnShift X) (e.lowerOperator B h hl).op x T) := by
  refine isTurn_of_turnsAlong fun c hc u => ?_
  have hcl : c.cell.len 2 = 0 := congrFun hc 2
  have hcB := BoxCell.forall_lt_of_hom hl h u
  let u₂ : c.withUpper B hcB ⟶ e.withUpper B h := BoxCell.withUpperMap u hcB hl
  let v₀ := c.lowerOperator B hcB hcl
  let v₁ := c.upperOperator B hcB
  have hc2 : HasOneGap (c.withUpper B hcB) := fun i hi => by
    fin_cases i
    exacts [congrFun hc 0, congrFun hc 1, absurd rfl hi]
  have hc1 : (c.upper B).cell.len = ![1, 1, 0] := funext fun i => by
    fin_cases i
    exacts [congrFun hc 0, congrFun hc 1, rfl]
  let y := (framedSet X).map u₂.op x
  let C := turnCandidate θ σ hc2 y
  let S := σ.pullShift (turnShift X) u₂.op x T
  have h1 : σ.pullShift (turnShift X) v₁.op y S =
      turnCandidate θ σ (hasOneGap_of_len hc1) ((framedSet X).map v₁.op y) := by
    have hop : u₂.op ≫ v₁.op = (e.upperOperator B h).op ≫ (BoxCell.upperMap (B := B) u).op :=
      congrArg Quiver.Hom.op (BoxCell.upperMap_comp_upperOperator u hcB hl).symm
    exact Conjugate.eq ((σ.pullShift_square (turnShift X) hop x T).trans
      ((Conjugate.of_eq (hup.turnsAlong hc1 (BoxCell.upperMap u))).trans
        (turnCandidate_congr _ (map_square_apply (framedSet X) hop x).symm)))
  have hv₁ := pullShift_turnCandidate (θ := θ) (σ := σ) hc2 (hasOneGap_of_len hc1) v₁
    (BoxCell.index_upperOperator hcB) y
  have hv₀ := pullShift_turnCandidate (θ := θ) (σ := σ) hc2 (hasOneGap_of_len hc) v₀
    (BoxCell.index_lowerOperator hcB hcl) y
  have hSC : S = C := hom_ext_upper hcB
    (gridDiagram.isSplitMono_of_hom C (gridDiagram.isSplitMono_of_hom (σ.iso u₂.op x).hom
      (gridDiagram.isSplitMono_map (BoxCell.toIndex.map u₂).op hmono)))
    ((σ.pullShift_eq_iff (turnShift X) v₁.op y).1 (h1.trans hv₁.symm))
  have hop₀ : u₂.op ≫ v₀.op = (e.lowerOperator B h hl).op ≫ u.op :=
    congrArg Quiver.Hom.op (BoxCell.lowerOperator_comp_withUpperMap u hcB hl hcl)
  exact (Conjugate.eq ((turnCandidate_congr _ (map_square_apply (framedSet X) hop₀ x).symm).trans
    ((Conjugate.of_eq (hv₀.symm.trans
      (congrArg (σ.pullShift (turnShift X) v₀.op y) hSC.symm))).trans
        (σ.pullShift_square (turnShift X) hop₀ x T)))).symm

end HigherFusion

end
