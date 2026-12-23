import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SegalColimits

/-!
# Families pushed along a change of cells

A family over chains with parameters is pulled back along a functor of the chains and a map of the
parameters, and pushed along a natural map of the finite pointed sets of cells. An arrow of the
target which sends every cell that is kept onto a single cell is then carried to an equivalence by
an algebra.

## Main definitions and results

* `Canon.Planar.levelIndex`, `Canon.Planar.pushFamily`
* `Canon.Planar.isEquivalenceEdge_map_arrowValue`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

/-- The cells of multi-simplices at a finite pointed set `p`: the smash products with `p`. -/
def levelIndex (p : SegalGamma) (m : ℕ) : (MultiSimplex m)ᵒᵖ ⥤ SegalGamma :=
  ((Functor.const _).obj p).prod' (SegalGamma.ofSimplices m) ⋙ SegalGamma.smash

section

variable {I J : Type} [SmallCategory I] [SmallCategory J] {D D₀ : Type} [SmallCategory D]
  [SmallCategory D₀] {P P' : SSet.{0}} {K K' : J ⥤ I} {F : I ⥤ SSet.{u}} {G₀ : D₀ ⥤ J}
  {G : D ⥤ J}

/-- A family pulled back along a functor of the chains and a map of the parameters, and pushed
along a natural transformation of the indices. -/
def pushFamily (s : NerveSection (fst (nerve D₀) P ≫ nerveMap G₀) (K ⋙ F)) (Φ : D ⥤ D₀)
    (r : P' ⟶ P) (θ : Φ ⋙ G₀ ⋙ K ⟶ G ⋙ K') :
    NerveSection (fst (nerve D) P' ≫ nerveMap G) (K' ⋙ F) :=
  NerveSection.ofComp (q := fst (nerve D) P') (G₀ := G) (F := K' ⋙ F)
    ((NerveSection.toComp (q := fst (nerve D) P') (G₀ := Φ ⋙ G₀) (F := K ⋙ F)
      (s.pullback (nerveMap Φ ⊗ₘ r))).push (Functor.whiskerRight θ F))

end

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {p q : SegalGamma}
  {k : MultiSimplex m}

/-- The projection onto a cell is the map of cells to the unit cell followed by a projection. -/
theorem levelIndex_map_cellMap_proj {b : MultiSimplex m} (c : Fin p.card)
    (j : MultiSimplex.Cell b) :
    (levelIndex p m).map (MultiSimplex.cellMap j).op ≫
        SegalGamma.proj _ (finProdFinEquiv (c, finPiFinEquiv fun _ ↦ (0 : Fin 1))) =
      SegalGamma.proj _ (finProdFinEquiv (c, finPiFinEquiv j)) := by
  refine SegalGamma.Hom.ext (funext fun x ↦ ?_)
  obtain ⟨⟨c', w⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨j', rfl⟩ := finPiFinEquiv.surjective w
  change ((((Option.some : Fin p.card → _) (finProdFinEquiv.symm
      (finProdFinEquiv (c', finPiFinEquiv j'))).1).bind fun a ↦
    ((SegalGamma.ofSimplicesHom (MultiSimplex.cellMap j)).toFun
      (finProdFinEquiv.symm (finProdFinEquiv (c', finPiFinEquiv j'))).2).map
        fun e ↦ finProdFinEquiv (a, e))).bind _ = _
  rw [Equiv.symm_apply_apply, Option.bind_some]
  have key : ∀ γ, (SegalGamma.ofSimplicesHom (MultiSimplex.cellMap j)).toFun (finPiFinEquiv j') =
      some γ ↔ j' = j := fun γ ↦ by
    rw [SegalGamma.ofSimplicesHom_eq_some_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Equiv.symm_apply_apply]
    have hz : (finPiFinEquiv.symm γ i) = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hz]
    show (j i : ℕ) ≤ (j' i : ℕ) ∧ (j' i : ℕ) < (j i : ℕ) + 1 ↔ _
    rw [Fin.ext_iff]
    omega
  rcases hv : (SegalGamma.ofSimplicesHom (MultiSimplex.cellMap j)).toFun (finPiFinEquiv j') with
    _ | γ
  · refine Eq.symm (if_neg fun h ↦ ?_)
    have hj := finPiFinEquiv.injective (Prod.ext_iff.1 (finProdFinEquiv.injective h)).2
    rw [(key (finPiFinEquiv fun _ ↦ (0 : Fin 1))).2 hj] at hv
    cases hv
  · obtain rfl := (key γ).1 hv
    have hγ : γ = finPiFinEquiv fun _ ↦ (0 : Fin 1) :=
      finPiFinEquiv.symm.injective (funext fun i ↦ Subsingleton.elim (α := Fin 1) _ _)
    rw [Option.map_some, hγ]
    by_cases hc : c' = c
    · subst hc
      exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg fun h ↦ hc (Prod.ext_iff.1 (finProdFinEquiv.injective h)).1).trans
        (if_neg fun h ↦ hc (Prod.ext_iff.1 (finProdFinEquiv.injective h)).1).symm

/-- Every edge at `⟨0⟩` is an equivalence. -/
theorem isEquivalenceEdge_at_zero (e : (S.diagram.obj (SegalGamma.mk 0)) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) :=
  (S.isEquivalenceEdge_iff_proj _).2 fun i ↦ i.elim0

/-- An algebra carries an arrow to an edge which becomes an equivalence along every map of the
cells under which each kept cell goes onto a single cell. -/
theorem isEquivalenceEdge_map_arrowValue
    (t : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram m).obj p))
    (ht : t.PreservesCocartesian (MultiSimplex.inert m)) {a b : (Over k)ᵒᵖ} (φ : a ⟶ b)
    (h : (levelIndex p m).obj (op b.unop.left) ⟶ q)
    (hh : ∀ c (j : MultiSimplex.Cell b.unop.left),
      h.toFun (finProdFinEquiv (c, finPiFinEquiv j)) ≠ none → ∀ i,
        ((φ.unop.left i).toOrderHom (j i).succ : ℕ) =
          (φ.unop.left i).toOrderHom (j i).castSucc + 1) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.diagram.map h).app _ (t.arrowValue φ))) := by
  let mask : (levelIndex p m).obj (op b.unop.left) ⟶ (levelIndex p m).obj (op b.unop.left) :=
    ⟨fun x ↦ if h.toFun x = none then none else some x⟩
  have hmask : mask ≫ h = h := SegalGamma.Hom.ext (funext fun x ↦ by
    show (if h.toFun x = none then none else some x).bind h.toFun = h.toFun x
    split_ifs with hx
    · rw [hx]; rfl
    · rfl)
  rw [← hmask, S.diagram.map_comp]
  refine SSet.isEquivalenceEdge_mk'_app ?_ (S.diagram.map h)
  refine (S.isEquivalenceEdge_iff_proj _).2 fun x ↦ ?_
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk'
    ((S.diagram.map (mask ≫ SegalGamma.proj _ x)).app _ (t.arrowValue φ)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) _) _) ?_
  by_cases hx : h.toFun x = none
  · have hzero : mask ≫ SegalGamma.proj _ x =
        (⟨fun _ ↦ none⟩ : (levelIndex p m).obj (op b.unop.left) ⟶ SegalGamma.mk 0) ≫
          (⟨fun i ↦ i.elim0⟩ : SegalGamma.mk 0 ⟶ SegalGamma.mk 1) := by
      refine SegalGamma.Hom.ext (funext fun y ↦ ?_)
      show (if h.toFun y = none then none else some y).bind (SegalGamma.proj _ x).toFun = none
      split_ifs with hy
      · rfl
      · exact if_neg fun e ↦ hy (by rw [e]; exact hx)
    rw [hzero, S.diagram.map_comp]
    exact SSet.isEquivalenceEdge_mk'_app (isEquivalenceEdge_at_zero _) _
  · have hsame : mask ≫ SegalGamma.proj _ x = SegalGamma.proj _ x := by
      refine SegalGamma.Hom.ext (funext fun y ↦ ?_)
      show (if h.toFun y = none then none else some y).bind (SegalGamma.proj _ x).toFun = _
      split_ifs with hy
      · exact (if_neg fun e ↦ hx (by rw [← e]; exact hy)).symm
      · rfl
    rw [hsame]
    obtain ⟨⟨c, w⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨j, rfl⟩ := finPiFinEquiv.surjective w
    let z : (Over k)ᵒᵖ := op (Over.mk (MultiSimplex.cellMap j ≫ b.unop.hom))
    let u : b ⟶ z := (Over.homMk (MultiSimplex.cellMap j) rfl).op
    have hu : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue u)) :=
      ht (ComposableArrows.mk₁ u) (isStronglyCocartesian_forget_op _ _) fun i l ↦ by
        obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
    have hφu : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (φ ≫ u))) :=
      ht (ComposableArrows.mk₁ (φ ≫ u)) (isStronglyCocartesian_forget_op _ _) fun i l ↦ by
        obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact hh c j hx i
    have hpush := (NerveSection.isEquivalenceEdge_comp_iff_of_right
      (F := (S.gridDiagram m).obj p) (fun _ ↦ S.isQuasicategory _) t φ u hu).2 hφu
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ (SSet.isEquivalenceEdge_mk'_app hpush
      (S.diagram.map (SegalGamma.proj _ (finProdFinEquiv (c, finPiFinEquiv fun _ ↦ (0 : Fin 1))))))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) _) _).symm.trans
      (congrArg (fun f ↦ (S.diagram.map f).app (op ⦋1⦌) (t.arrowValue φ))
        (levelIndex_map_cellMap_proj c j))

end Canon.Planar
