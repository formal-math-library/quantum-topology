import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldRule
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsLifts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsThirdsPart
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsTurn

/-!
# Folded discs compared with planar ones through thirds

When the points of a functor to folded grids are some of the cells in thirds of a functor to pairs
of simplices and their diagonal configurations obey the rule of thirds, an algebra over little
discs read through folded discs is equivalent to the iterated algebra to which it restricts, read
on the pairs of simplices and pushed to the points.

## Main results

* `Canon.LittleDiscs.CellsPart.exists_mem_foldRule`
* `Canon.DiscAlgebra.isEquivalentTo_restrictAlong_of_cellsPart`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

open LittleDiscs

variable {J : Type} [SmallCategory J] {Φ : J ⥤ FoldGrid} {P : J ⥤ (MultiSimplex 2)ᵒᵖ} {d : Fin 2}
  {M : RowCut P d} (Q : CellsPart M.functor (Φ ⋙ FoldGrid.count))

/-- The diagonal coordinates of the points of folded grids obey the rule of thirds. -/
def LittleDiscs.CellsPart.IsDiagonal : Prop :=
  ∀ {c c' : J} (f : c ⟶ c') {δ : ℝ}, 0 ≤ δ → ∀ {N : ℕ},
    (∀ q : (Φ.obj c).Cell, q.1.1 + q.1.2 ≤ 2 * N) →
      ThirdsGrid.Rules (Q.functor.map f)
        (fun i ↦ mirrorFor d ((Φ.obj c).spot δ N ((Φ.obj c).index.symm i))) (δ / 4)

variable {Q}

open FoldGrid in
/-- A folded configuration obeys the rule of thirds over every map. -/
theorem LittleDiscs.CellsPart.exists_mem_foldRule (hQ : Q.IsDiagonal) {c c' : J} (f : c ⟶ c') :
    ∃ φ, (foldRule.comap Φ (Iso.refl _)).Allowed f φ ∧
      (Q.rule (mirrorFor d)).Allowed f φ := by
  let X := Φ.obj c
  let N := ∑ q ∈ X.cells, (q.1 + q.2)
  let δ : ℝ := 1 / (8 * N + 4)
  have hδ : 0 < δ := by positivity
  have hN : ∀ q : X.Cell, q.1.1 + q.1.2 ≤ N := fun q ↦
    Finset.single_le_sum (f := fun q : ℕ × ℕ ↦ q.1 + q.2) (fun _ _ ↦ Nat.zero_le _) q.2
  have hN₂ : ∀ q : X.Cell, q.1.1 + q.1.2 ≤ 2 * N := fun q ↦ by have := hN q; omega
  obtain ⟨φ', hφ', e⟩ := ThirdsGrid.exists_isThirds_of_rules _ _ (δ / 4) (by positivity)
    (fun i _ ↦ by
      rw [LinearIsometryEquiv.norm_map]
      generalize (Φ.obj c).index.symm i = p
      have h : (p.1.1.1.1 : ℝ) + p.1.1.1.2 ≤ N := by exact_mod_cast hN p.1.1
      have h₁ : (0 : ℝ) ≤ (p.1.1.1.1 : ℝ) := Nat.cast_nonneg _
      have h₂ : (0 : ℝ) ≤ (p.1.1.1.2 : ℝ) := Nat.cast_nonneg _
      have hsum : δ * (8 * N + 4) = 1 := one_div_mul_cancel (by positivity)
      refine (add_le_add_left SmallGrid.norm_le_sum _).trans ?_
      rw [Fin.sum_univ_two]
      have a₀ : |spot X δ N p 0| ≤ δ * N := by
        simp only [spot, Matrix.cons_val_zero]
        rw [abs_le]
        constructor <;> nlinarith
      have a₁ : |spot X δ N p 1| ≤ δ * (2 * N + 1) := by
        simp only [spot, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [abs_le]
        split_ifs
        · cases p.1.2 <;> simp only [cond_true, cond_false] <;> constructor <;> nlinarith
        · constructor <;> nlinarith
      nlinarith) (hQ f hδ.le hN₂)
  let φ : RectilinearFamily 2 (count.obj X) (count.obj (Φ.obj c')) 0 :=
    φ'.moveCentre (mirrorFor d).symm
  refine ⟨φ, ?_, Q.rule_allowed_iff.2 ?_⟩
  · show IsFolded _ (φ.relabel (Iso.refl _) (Iso.refl _))
    rw [RectilinearFamily.relabel_refl]
    refine ⟨hφ'.1, fun s ↦ ⟨δ / 4, fun i hi ↦ ?_, (spaced_spot (Φ.map f) hδ hN₂).congr
      (fun p hp ↦ ?_) fun _ _ ↦ rfl⟩⟩
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
      have hj' : (Q.functor.map f).toFun i = some j :=
        (congrArg (fun θ : ThirdsGrid.cells.obj (Q.functor.obj c) ⟶
          ThirdsGrid.cells.obj (Q.functor.obj c') ↦ θ.toFun i) hφ'.1).symm.trans hj
      show φ'.radius i s = _
      rw [(e i s).2, hj']
      rfl
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((count_map_ne_none (Φ.map f) p).2 hp)
      have hj' : (Q.functor.map f).toFun (X.index p) = some j := hj
      show (mirrorFor d).symm (φ'.centre (X.index p) s) = _
      rw [(e (X.index p) s).1, hj']
      show (mirrorFor d).symm (mirrorFor d (spot X δ N (X.index.symm (X.index p)))) = _
      rw [LinearIsometryEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  · show ThirdsGrid.IsThirds _ ((φ'.moveCentre (mirrorFor d).symm).moveCentre (mirrorFor d))
    rw [RectilinearFamily.moveCentre_symm]
    exact hφ'

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}

/-- **An algebra over little discs read through folded discs is the restricted iterated algebra**
on the pairs of simplices, pushed to the points. -/
theorem DiscAlgebra.isEquivalentTo_restrictAlong_of_cellsPart (hQ : Q.IsDiagonal)
    (s : CategoryTheory.nerve FoldGrid ⟶ (FoldGrid.foldRule.part : SSet.{0}))
    (hs : s ≫ FoldGrid.foldRule.partBase = 𝟙 _)
    (F : NerveSection (nerveMap FoldGrid.count) S.diagram)
    (hF : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve FoldGrid).obj m),
      F.app x ≍ D.toSection.app ((s ≫ FoldGrid.foldRule.partDiscs).app m x))
    (hA : D.RestrictsTo A) :
    (F.restrictAlong Φ rfl).IsEquivalentTo fun {m} x ↦
      (S.diagram.map (ThirdsGrid.cells.map (Q.forget.app
        (show ComposableArrows J m.unop.len from x).right))).app m
        ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A.1.app (m := m) ((nerveMap P).app m x))) := by
  let R₁ := FoldGrid.foldRule.comap Φ (Iso.refl _)
  let R := R₁.inter (Q.rule (mirrorFor d)) fun f ↦ CellsPart.exists_mem_foldRule hQ f
  let T := ThirdsGrid.thirds.move (mirrorFor d)
  obtain ⟨sx, hsx⟩ := R.exists_lift (𝟙 _)
  let Rg : DiscRule 2 (P ⋙ SegalGamma.ofSimplices 2) :=
    ((DiscRule.grid 2).move (gridTurn d)).comap P (Iso.refl _)
  obtain ⟨sg, hsg⟩ := Rg.exists_lift (𝟙 _)
  let i₁ := FoldGrid.foldRule.partMap R Φ (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    have h₁ : FoldGrid.foldRule.Allowed _ (φ.relabel (Iso.refl _) (Iso.refl _)) := h.1
    rwa [RectilinearFamily.relabel_refl] at h₁
  let i₂ := T.partMap R Q.functor (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    exact Q.rule_allowed_iff.1 h.2
  let j₀ := ((DiscRule.grid 2).move (gridTurn d)).partMap Rg P (fun _ ↦ rfl)
    fun f φ ψ e h ↦ by
      obtain rfl := eq_of_heq e
      have h₀ : RectilinearFamily.IsGrid (P.map f)
          ((φ.relabel (Iso.refl _) (Iso.refl _)).moveCentre (gridTurn d)) := h
      rwa [RectilinearFamily.relabel_refl] at h₀
  let j := T.partMap Rg M.functor (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    have h₀ : RectilinearFamily.IsGrid (P.map f)
        ((φ.relabel (Iso.refl _) (Iso.refl _)).moveCentre (gridTurn d)) := h
    rw [RectilinearFamily.relabel_refl] at h₀
    have h' := M.isThirds_moveCentre_of_isGrid f h₀
    have e' : (φ.moveCentre (gridTurn d)).moveCentre (coordSwap d) =
        φ.moveCentre (mirrorFor d) := by
      rw [RectilinearFamily.moveCentre_moveCentre, gridTurn_trans_coordSwap]
    exact (congrArg (ThirdsGrid.IsThirds (M.functor.map f)) e').mp h'
  obtain ⟨ax, hax⟩ := D.exists_ruleSection (R := R) (𝟙 _) sx hsx
  obtain ⟨ag, hag⟩ := D.exists_ruleSection (R := Rg) (𝟙 _) sg hsg
  let ax' : NerveSection (nerveMap (Q.functor ⋙ ThirdsGrid.cells)) S.diagram := ax
  let ag' : NerveSection (nerveMap (M.functor ⋙ ThirdsGrid.cells)) S.diagram := ag
  have hsxM : (sx ≫ i₂) ≫ T.partBase = nerveMap Q.functor :=
    ((Category.assoc _ _ _).trans (congrArg (sx ≫ ·) (T.partMap_base R Q.functor _ _))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap Q.functor) hsx).trans
        (Category.id_comp _)))
  have hsgM : (sg ≫ j) ≫ T.partBase = nerveMap M.functor :=
    ((Category.assoc _ _ _).trans (congrArg (sg ≫ ·) (T.partMap_base Rg M.functor _ _))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap M.functor) hsg).trans
        (Category.id_comp _)))
  have h₁ : (NerveSection.pushAlong (K := 𝟭 SegalGamma) (G := M.functor ⋙ ThirdsGrid.cells)
      ag' (Functor.whiskerRight Q.forget ThirdsGrid.cells)).IsEquivalentTo ax'.app :=
    D.isEquivalentTo_pushAlong_of_isInert (R := T) Q.forget
      Q.isInert_forget (sg ≫ j) hsgM (sx ≫ i₂) hsxM ag' hag ax' hax
  have hsxF : (sx ≫ i₁) ≫ FoldGrid.foldRule.partBase = nerveMap Φ :=
    ((Category.assoc _ _ _).trans
      (congrArg (sx ≫ ·) (FoldGrid.foldRule.partMap_base R Φ _ _))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap Φ) hsx).trans
        (Category.id_comp _)))
  have hsF : (nerveMap Φ ≫ s) ≫ FoldGrid.foldRule.partBase =
      nerveMap Φ := by
    rw [Category.assoc, hs, Category.comp_id]
  let aF : NerveSection (nerveMap (Φ ⋙ FoldGrid.count)) S.diagram :=
    F.restrictAlong Φ rfl
  have h₂ : aF.IsEquivalentTo ax'.app :=
    D.isEquivalentTo_of_lifts (R := FoldGrid.foldRule) (b := nerveMap Φ)
      (nerveMap Φ ≫ s) (sx ≫ i₁) hsF hsxF aF ax'
      (fun x ↦ (NerveSection.restrictAlong_app F _ rfl x).trans (hF _)) hax
  have hsgP : (sg ≫ j₀) ≫ ((DiscRule.grid 2).move (gridTurn d)).partBase =
      nerveMap P :=
    ((Category.assoc _ _ _).trans (congrArg (sg ≫ ·)
      (((DiscRule.grid 2).move (gridTurn d)).partMap_base Rg P _ _))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap P) hsg).trans
        (Category.id_comp _)))
  have h₀ := D.isEquivalentTo_of_restrictsTo_turn d (sg ≫ j₀) hsgP ag hag hA
  have h₀' : ag'.IsEquivalentTo fun {m} x ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
      (A.1.app (m := m) ((nerveMap P).app m x)) := h₀
  have h₃ := NerveSection.IsEquivalentTo.pushAlong (K := 𝟭 SegalGamma)
    (G₀ := M.functor ⋙ ThirdsGrid.cells) h₀'
    (Functor.whiskerRight Q.forget ThirdsGrid.cells)
  exact (h₂.trans S.isQuasicategory (h₁.symm S.isQuasicategory)).trans S.isQuasicategory h₃

end Canon
