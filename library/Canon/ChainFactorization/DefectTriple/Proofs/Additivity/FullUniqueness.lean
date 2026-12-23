import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.SectionExtension
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.UnitUniqueness
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Transfer

/-!
# Sections over patterns are determined where all cells are occupied

Two sections over patterns which invert inert maps and are equivalent where all cells are
occupied are equivalent on partial grids: their paths inserting units have the same ends and
designated vertices, so are joined by a family of such paths, whose starts join the sections.

## Main results

* `Canon.CellPattern.isEquivalentTo_of_full`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

/-- A square with equivalences as its sides across and at the end has one at the start. -/
theorem isEquivalenceEdge_square_start {Q : SSet.{u}} [SSet.Quasicategory Q]
    (ν : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Q)
    (hend : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (ν.app _
      (SSet.stdSimplex.const 1 1 (op ⦋1⦌), SSet.stdSimplex.objMk₁ 1))))
    (hside : ∀ k : Fin 2, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (ν.app _
      (SSet.stdSimplex.objMk₁ 1, SSet.stdSimplex.const 1 k (op ⦋1⦌))))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (ν.app _
      (SSet.stdSimplex.const 1 0 (op ⦋1⦌), SSet.stdSimplex.objMk₁ 1))) := by
  let lo : (Δ[1] : SSet.{u}) _⦋2⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩)
  let hi : (Δ[1] : SSet.{u}) _⦋2⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩)
  have face : ∀ (a b : (Δ[1] : SSet.{u}) _⦋2⦌) (i : Fin 3) {a' b' : (Δ[1] : SSet.{u}) _⦋1⦌},
      (Δ[1] : SSet.{u}).δ i a = a' → (Δ[1] : SSet.{u}).δ i b = b' →
        Q.δ i (ν.app _ (a, b)) = ν.app _ (a', b') := by
    rintro a b i _ _ rfl rfl
    exact (NatTrans.naturality_apply ν (SimplexCategory.δ i).op _).symm
  have diag : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (ν.app _
      (SSet.stdSimplex.objMk₁ 1, SSet.stdSimplex.objMk₁.{u} 1))) := by
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (face hi lo 1 ?_ ?_)
      ((isEquivalenceEdge_triangle (ν.app _ (hi, lo)) (SSet.isEquivalenceEdge_of_edge_eq
        (e := SSet.Edge.mk' _) (face hi lo 0 ?_ ?_).symm hend)).1
          (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
            (face hi lo 2 ?_ ?_).symm (hside 0)))
    all_goals exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (face lo hi 2 ?_ ?_)
    ((isEquivalenceEdge_triangle (ν.app _ (lo, hi)) (SSet.isEquivalenceEdge_of_edge_eq
      (e := SSet.Edge.mk' _) (face lo hi 0 ?_ ?_).symm (hside 1))).2
        (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (face lo hi 1 ?_ ?_).symm diag))
  all_goals exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

namespace PartialGrid

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {O : SegalGamma}
  {e : (S.diagram.obj O) _⦋0⦌}

/-- Designated paths with the same ends have equivalent objects at the occupied cells. -/
theorem isEquivalentTo_occupiedSection (hO : O.card = 0)
    (u u' : NerveSection (nerveMap (𝟭 (PartialGrid n))) (SSet.commaDiagram (insertUnits S O e)))
    (hu : ∀ X, IsDesignated X (u.app (m := op ⦋0⦌) (ComposableArrows.mk₀ X)))
    (hu' : ∀ X, IsDesignated X (u'.app (m := op ⦋0⦌) (ComposableArrows.mk₀ X)))
    (h : ∀ {m : SimplexCategoryᵒᵖ} (c : (nerve (PartialGrid n)).obj m),
      (u.push (SSet.commaDiagramEnd _)).app c = (u'.push (SSet.commaDiagramEnd _)).app c) :
    (occupiedSection u).IsEquivalentTo (occupiedSection u').app := by
  let N := nerve (PartialGrid n)
  let B : (N ⊗ (Δ[1] : SSet.{0})).Subcomplex :=
    { obj := fun k ↦ {z | z.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k}
      map := fun g z hz ↦ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map g hz }
  let w : ∀ {m : SimplexCategoryᵒᵖ} (z : (B : SSet.{0}).obj m),
      ((SSet.commaDiagram (insertUnits S O e)).obj
        (NerveSection.chain (B.ι ≫ fst N (Δ[1] : SSet.{0}) ≫ nerveMap (𝟭 _)) z).right).obj m :=
    fun z ↦ if SSet.stdSimplex.asOrderHom z.1.2 0 = 0 then u.app z.1.1 else u'.app z.1.1
  have hw₀ : ∀ {m : SimplexCategoryᵒᵖ} (z : (B : SSet.{0}).obj m),
      SSet.stdSimplex.asOrderHom z.1.2 0 = 0 → w z = u.app z.1.1 := fun _ hz ↦ if_pos hz
  have hw₁ : ∀ {m : SimplexCategoryᵒᵖ} (z : (B : SSet.{0}).obj m),
      SSet.stdSimplex.asOrderHom z.1.2 0 ≠ 0 → w z = u'.app z.1.1 := fun _ hz ↦ if_neg hz
  let s : NerveSection (B.ι ≫ fst N (Δ[1] : SSet.{0}) ≫ nerveMap (𝟭 _))
      (SSet.commaDiagram (insertUnits S O e)) :=
    { app := fun z ↦ w z
      compat := fun {m m'} g z ↦ by
        rcases SSet.eq_or_eq_of_mem_boundary_one z.2 with hz | hz
        · rw [hw₀ z (hz 0), hw₀ ((B : SSet.{0}).map g z) (hz _)]
          exact (u.pullback (B.ι ≫ fst N _)).compat g z
        · rw [hw₁ z (by rw [hz 0]; exact one_ne_zero),
            hw₁ ((B : SSet.{0}).map g z) (fun h0 ↦ one_ne_zero ((hz _).symm.trans h0))]
          exact (u'.pullback (B.ι ≫ fst N _)).compat g z }
  have hs : ∀ x : (B : SSet.{0}) _⦋0⦌, IsDesignated _ (s.app x) := fun x ↦ by
    obtain ⟨⟨c, b⟩, hb⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective (c : ComposableArrows (PartialGrid n) 0)
    show IsDesignated _ (w _)
    by_cases hx : SSet.stdSimplex.asOrderHom b 0 = 0
    · exact (congrArg (IsDesignated X) (hw₀ (m := op ⦋0⦌) ⟨_, hb⟩ hx)).mpr (hu X)
    · exact (congrArg (IsDesignated X) (hw₁ (m := op ⦋0⦌) ⟨_, hb⟩ hx)).mpr (hu' X)
  obtain ⟨T, hT, hTend⟩ := NerveSection.exists_extension_of_designated
    (SSet.commaDiagramEnd (insertUnits S O e)) (fun X ↦ {r | IsDesignated X r})
    (fun X b ↦ exists_designated hO X b)
    (fun X _ a b hab ha ↦ exists_filler_comma hO X a b hab ha) s hs
    ((u.push (SSet.commaDiagramEnd _)).pullback (fst N (Δ[1] : SSet.{0})))
    (fun {m} z ↦ by
      show ((SSet.commaDiagramEnd (insertUnits S O e)).app _).app m (w z) = _
      by_cases hz : SSet.stdSimplex.asOrderHom z.1.2 0 = 0
      · rw [hw₀ z hz]; rfl
      · rw [hw₁ z hz]; exact (h z.1.1).symm)
  have hend : ∀ (k : Fin 2) (m : SimplexCategoryᵒᵖ), SSet.stdSimplex.const 1 k m ∈
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m := fun k m hsurj ↦ by
    obtain ⟨i, hi⟩ := hsurj (k + 1)
    exact (by decide : ∀ j : Fin 2, j ≠ j + 1) k hi
  have hT₀ : ∀ {m : SimplexCategoryᵒᵖ} (x : N.obj m),
      T.app (x, SSet.stdSimplex.const 1 0 m) = u.app x := fun {m} x ↦
    (hT ⟨(x, _), hend 0 m⟩).trans (hw₀ ⟨(x, _), hend 0 m⟩ rfl)
  have hT₁ : ∀ {m : SimplexCategoryᵒᵖ} (x : N.obj m),
      T.app (x, SSet.stdSimplex.const 1 1 m) = u'.app x := fun {m} x ↦
    (hT ⟨(x, _), hend 1 m⟩).trans (hw₁ ⟨(x, _), hend 1 m⟩ (by decide : ¬ (1 : Fin 2) = 0))
  let Fg := SSet.pointedDiagram.forget S.diagram (S.pointing O e)
  refine ⟨((T.push (SSet.commaDiagramStart _)).push (Functor.whiskerLeft (occupied n) Fg)).ofComp,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg (fun r ↦ (Fg.app _).app _ ((SSet.commaSpace.start _).app _ r)) (hT₀ x)
  · exact congrArg (fun r ↦ (Fg.app _).app _ ((SSet.commaSpace.start _).app _ r)) (hT₁ x)
  · obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective (x : ComposableArrows (PartialGrid n) 0)
    let z : (N ⊗ (Δ[1] : SSet.{0})) _⦋1⦌ :=
      (N.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ X),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    let r : (Δ[1] : SSet.{u}) ⟶ (SSet.commaSpace ((insertUnits S O e).app X) : SSet.{u}) :=
      SSet.yonedaEquiv.symm (T.app z)
    let q := toOccupied S O e X ≫ underlyingObjects S O e X.size
    have hz : r.app _ (SSet.stdSimplex.objMk₁.{u} 1) = T.app z :=
      (congrArg (r.app _) (show SSet.stdSimplex.objMk₁.{u} 1 = SSet.stdSimplex.objEquiv.symm (𝟙 _)
        from SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)).trans
        ((SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans
          (((SSet.commaSpace ((insertUnits S O e).app X) : SSet.{u})).map_id_apply _ _))
    have : SSet.Quasicategory (S.diagram.obj X.size) := S.isQuasicategory X.size
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (isEquivalenceEdge_square_start (SSet.commaSpace.cylinder r ≫ q) ?_ fun k ↦ ?_)
    · show q.app _ ((SSet.atTime 0 _ ≫ SSet.commaSpace.cylinder r).app _
        (SSet.stdSimplex.objMk₁.{u} 1)) = _
      rw [SSet.commaSpace.atTime_zero_cylinder]
      refine (congrArg ((underlyingObjects S O e X.size).app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (insertUnits_toOccupied S O e X) _) _)).trans
          ?_
      exact congrArg (fun v ↦ (Fg.app _).app _ ((SSet.commaSpace.start _).app _ v)) hz
    · show SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (q.app _
        ((SSet.atTime 1 _ ≫ SSet.commaSpace.cylinder r).app _ (SSet.stdSimplex.objMk₁.{u} 1))))
      rw [SSet.commaSpace.atTime_one_cylinder]
      refine SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_of_edge_eq
        (e := SSet.Edge.mk' _) ((hTend z).symm.trans (congrArg
          ((SSet.commaSpace.finish _).app _) hz.symm)) ?_) _
      exact NerveSection.isEquivalenceEdge_app_degenerate
        (u.push (SSet.commaDiagramEnd _)) (ComposableArrows.mk₀ X)
    · let g : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
      let v : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm k
      have hv : IsDesignated X (r.app _ v) := by
        have hr : r.app _ v = ((SSet.commaSpace ((insertUnits S O e).app X) : SSet.{u})).map g
            (T.app z) := by
          refine (congrArg (r.app _) (show v = SSet.stdSimplex.objEquiv.symm g.unop from
            SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)).trans ?_
          exact SSet.yonedaEquiv_symm_app_objEquiv_symm _ _
        have he : (N ⊗ (Δ[1] : SSet.{0})).map g z =
            (ComposableArrows.mk₀ X, SSet.stdSimplex.const 1 k _) :=
          Prod.ext (ComposableArrows.ext₀ rfl) (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
        have hr' : r.app _ v = T.app (m := op ⦋0⦌)
            ((ComposableArrows.mk₀ X, SSet.stdSimplex.const 1 k _) :
              (N ⊗ (Δ[1] : SSet.{0})).obj (op ⦋0⦌)) :=
          hr.trans ((T.compat g z).symm.trans ((NerveSection.map_app_congr T he _ (𝟙 _)
            ((Category.id_comp _).trans (Category.comp_id _).symm)).trans (ConcreteCategory.congr_hom
              (NatTrans.congr_app ((SSet.commaDiagram (insertUnits S O e)).map_id _) _) _)))
        rw [hr']
        fin_cases k
        · exact (hT₀ (m := op ⦋0⦌) (ComposableArrows.mk₀ X)).symm ▸ hu X
        · exact (hT₁ (m := op ⦋0⦌) (ComposableArrows.mk₀ X)).symm ▸ hu' X
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ hv
      rw [track_app]
      refine congrArg (fun b ↦ q.app _ ((SSet.commaSpace.cylinder r).app _
        (SSet.stdSimplex.objMk₁.{u} 1, b))) ?_
      exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

end PartialGrid

namespace CellPattern

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- Sections inverting inert maps which agree where all cells are occupied are equivalent on
partial grids. -/
theorem isEquivalentTo_of_eq_on_full (hn : 1 ≤ n)
    (a a' : NerveSection (nerveMap (occupied n)) S.diagram)
    (ha : ∀ f : ComposableArrows (CellPattern n) 1, SegalGamma.IsInert f.hom.map →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app (m := op ⦋1⦌) f)))
    (ha' : ∀ f : ComposableArrows (CellPattern n) 1, SegalGamma.IsInert f.hom.map →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a'.app (m := op ⦋1⦌) f)))
    (h : ∀ {k : SimplexCategoryᵒᵖ} (d : ComposableArrows (MultiSimplex n)ᵒᵖ k.unop.len),
      a.app (m := k) (d ⋙ full n) = a'.app (m := k) (d ⋙ full n)) :
    (a.pullback (nerveMap (PartialGrid.toPattern n))).IsEquivalentTo
      (a'.pullback (nerveMap (PartialGrid.toPattern n))).app := by
  let e := a.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (bot n))
  let z₀ : ComposableArrows (MultiSimplex n)ᵒᵖ 0 := ComposableArrows.mk₀ (op (MultiSimplex.zero n))
  have hz : ComposableArrows.mk₀ (bot n) = z₀ ⋙ full n := ComposableArrows.ext₀ rfl
  have he' : a'.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (bot n)) = e :=
    eq_of_heq ((NerveSection.app_congr_heq a' hz).trans ((heq_of_eq (h (k := op ⦋0⦌) z₀).symm).trans
      (NerveSection.app_congr_heq a hz.symm)))
  obtain ⟨u, hu, hua, hue⟩ := exists_unitPaths hn a e rfl ha
  obtain ⟨u', hu', hua', hue'⟩ := exists_unitPaths hn a' e he' ha'
  have hU := PartialGrid.isEquivalentTo_occupiedSection (card_bot hn) u u' hu hu' fun {m} c ↦ by
    rw [hue c, hue' c]
    have hc : ((c : ComposableArrows (PartialGrid n) m.unop.len) ⋙
        CategoryTheory.Prod.sectL _ 1) ⋙ levelPattern n =
          ((c : ComposableArrows (PartialGrid n) m.unop.len) ⋙ PartialGrid.toBase n) ⋙ full n :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    exact eq_of_heq ((NerveSection.app_congr_heq (underBot hn a e rfl) hc).trans
      ((heq_of_eq (underBot_congr hn a e rfl he' h _)).trans
        (NerveSection.app_congr_heq (underBot hn a' e he') hc.symm)))
  exact NerveSection.IsEquivalentTo.congr (h := hU) rfl (fun c ↦ heq_of_eq (hua c))
    fun c ↦ heq_of_eq (hua' c)

/-- **Sections over patterns inverting inert maps which are equivalent where all cells are
occupied are equivalent on partial grids.** -/
theorem isEquivalentTo_of_full (hn : 1 ≤ n)
    (a a' : NerveSection (nerveMap (occupied n)) S.diagram)
    (ha : ∀ f : ComposableArrows (CellPattern n) 1, SegalGamma.IsInert f.hom.map →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app (m := op ⦋1⦌) f)))
    (ha' : ∀ f : ComposableArrows (CellPattern n) 1, SegalGamma.IsInert f.hom.map →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a'.app (m := op ⦋1⦌) f)))
    (h : (a.pullback (nerveMap (full n))).IsEquivalentTo (a'.pullback (nerveMap (full n))).app) :
    (a.pullback (nerveMap (PartialGrid.toPattern n))).IsEquivalentTo
      (a'.pullback (nerveMap (PartialGrid.toPattern n))).app := by
  have hF := fun X ↦ S.isQuasicategory X
  have : Mono (nerveMap (full n)) := by
    have : ∀ m, Mono ((nerveMap (full n)).app m) := fun m ↦ (mono_iff_injective _).2 fun c c' hc ↦
      CategoryTheory.Functor.hext (fun i ↦ congrArg (fun P : CellPattern n ↦ op P.index)
        (Functor.congr_obj hc i)) fun i j f ↦ by
        have := congr_arg_heq (fun F : ComposableArrows (CellPattern n) m.unop.len ↦
          (toBase n).map (F.map f)) hc
        exact this
    exact NatTrans.mono_of_mono_app _
  obtain ⟨t, hat, ht⟩ := NerveSection.exists_isEquivalentTo_of_mono hF (nerveMap (full n)) a
    (a'.pullback (nerveMap (full n))) h
  have hta := NerveSection.IsEquivalentTo.symm hF hat
  refine NerveSection.IsEquivalentTo.trans hF (t := t.pullback _)
    (NerveSection.IsEquivalentTo.pullback hat _) ?_
  exact isEquivalentTo_of_eq_on_full hn t a'
    (fun f hf ↦ NerveSection.IsEquivalentTo.isEquivalenceEdge_app hF hta f (ha f hf)) ha'
    fun d ↦ ht d

end CellPattern

end Canon
