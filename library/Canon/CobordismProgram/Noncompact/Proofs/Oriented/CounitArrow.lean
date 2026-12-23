import Canon.CobordismProgram.CalabiYau
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Adjunctions
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CounitClass
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitUpTo
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels

/-!
# Counit arrows are counit classes of the cells

The levels of a 2-uple simplicial space with the first entry apart are its cells, and forgetting
the labels of the two objects is, in the cells, forgetting the pins.  So an arrow is, up to its
ends, the counit of an adjunction of the full part on two objects exactly when its image in the
cells is a counit class.

## Main definitions and results

* `CobordismProgram.Noncompact.pairLevelsCells`
* `CobordismProgram.Noncompact.isCounitUpTo_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismGeneral.Values CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

noncomputable section

namespace CobordismProgram.Noncompact

variable (X : NUpleSimplicialSpace.{0} 2)

/-- The levels with the first entry apart are the cells. -/
def pairLevelsCells : pairLevels X ≅ X.cells 1 :=
  NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦ levelIso X a b) fun {b b'} ψ ↦ by
      have e : (cellIndexFunctor 1 2).map (Prod.mkHom (𝟙 a.unop) ψ.unop) ≫
          (cellLevel a.unop b.unop).hom = (cellLevel a.unop b'.unop).hom ≫
            (consFunctor 1).map (Prod.mkHom (𝟙 a.unop)
              (fun _ => ψ.unop : (fun _ : Fin 1 => b'.unop) ⟶ (fun _ => b.unop))) :=
        funext fun i ↦ match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => (Category.comp_id ψ.unop).trans (Category.id_comp ψ.unop).symm
      exact (mapOp_comp X _ _).symm.trans
        ((congrArg (fun t => X.map t.op) e.symm).trans (mapOp_comp X _ _)))
    fun {a a'} φ ↦ by
      refine NatTrans.ext (funext fun b ↦ ?_)
      have e : (cellIndexFunctor 1 2).map (Prod.mkHom φ.unop (𝟙 b.unop)) ≫
          (cellLevel a.unop b.unop).hom = (cellLevel a'.unop b.unop).hom ≫
            (consFunctor 1).map (Prod.mkHom φ.unop (𝟙 (fun _ : Fin 1 => b.unop))) :=
        funext fun i ↦ match i with
          | ⟨0, _⟩ => (Category.comp_id φ.unop).trans (Category.id_comp φ.unop).symm
          | ⟨1, _⟩ => rfl
      exact (mapOp_comp X _ _).symm.trans
        ((congrArg (fun t => X.map t.op) e.symm).trans (mapOp_comp X _ _))

/-- Forgetting the labels is, in the cells, forgetting the pins. -/
theorem twoObjectsPins_comp_pinnedι (x : Fin 2 → X.Obj) :
    (twoObjectsPins X x ≫ labelsToMarks (labelMarks X x)) ≫ pinnedι (X.cells 1) =
      twoObjectsFst X x ≫ (pairLevelsCells X).hom := by
  refine NatTrans.ext (funext fun a ↦ NatTrans.ext (funext fun b ↦ ?_))
  simp only [NatTrans.comp_app, twoObjectsFst_app_app]
  have h₁ : twoObjectsLevel X x a b ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ (levelIso X a b).hom := hoPullback.map_fst _ _ _ _ _
  have h₂ : ((labelsToMarks (labelMarks X x)).app a).app b ≫ ((pinnedι (X.cells 1)).app a).app b =
      hoPullback.fst _ _ := by
    simp only [labelsToMarks, pinnedι, hoPullbackRows.map, hoPullbackRows.fst,
      hoPullbackFunctor.map, hoPullbackFunctor.fst]
    erw [hoPullback.map_fst]
    exact Category.comp_id _
  exact (Category.assoc _ _ _).trans ((congrArg (twoObjectsLevel X x a b ≫ ·) h₂).trans h₁)

variable {X}

/-- **Counits up to the target are counit classes of the cells.** -/
theorem isCounitUpTo_iff (H : HasCompleteCells X)
    {t : ((pairLevels X _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels X _⦋1⦌)} :
    Oriented.IsCounitUpTo X t e ↔ IsCounitClass H.segalRow H.column
      (mapPoint (pairLevelsCells X).hom t)
      (e.map ((pairLevelsCells X).hom.app (op ⦋1⦌))) := by
  let θ := (pairLevelsCells X).hom
  constructor
  · rintro ⟨x, ω, η, ε, W, v, q, h, hW, hs, ht, hv, hq, hε⟩
    let Φ := twoObjectsPins X x ≫ labelsToMarks (labelMarks X x)
    refine isCounitClass_of_unitCounitCellOf (UnitCounitCellOf.map Φ h)
      (W := W.map (θ.app (op ⦋2⦌))) (v := v.map (θ.app (op ⦋1⦌)))
      (q := q.map (θ.app (op ⦋1⦌))) (hW.map _) ?_ ?_ ?_ (hq.map _) ?_
    · rw [HoArrow.src_map, hs, triangleOf_map]
      exact (congrArg (fun k ↦ mapPoint k (triangleOf (twoObjects X x) ω 0 1 2))
        (twoObjectsPins_comp_pinnedι X x)).symm
    · rw [HoArrow.tgt_map, ht]
    · exact (HoArrow.map_map_op θ (SimplexCategory.δ (1 : Fin 3)) W) ▸ hv.map _
    · have e₁ : (ε.map (Φ.app (op ⦋1⦌))).map ((pinnedι (X.cells 1)).app (op ⦋1⦌)) =
          (ε.map ((twoObjectsFst X x).app (op ⦋1⦌))).map (θ.app (op ⦋1⦌)) := by
        rw [HoArrow.map_map, HoArrow.map_map, ← NatTrans.comp_app, ← NatTrans.comp_app]
        exact congrArg (fun k ↦ HoArrow.map (k.app (op ⦋1⦌)) ε) (twoObjectsPins_comp_pinnedι X x)
      exact e₁ ▸ hε.map _
  · rintro ⟨L, ⟨a⟩, ⟨b⟩, f, g, i, j, adj, W, v, q, hi, hj, hW, hs, ht, hv, hq, hε⟩
    obtain ⟨A, rfl⟩ : ∃ A, cellPoint A = a := ⟨_, cellPoint_readPoint a⟩
    obtain ⟨B, rfl⟩ : ∃ B, cellPoint B = b := ⟨_, cellPoint_readPoint b⟩
    obtain ⟨φ, hφ⟩ := exists_morphism f (A := hoCat.mk A) (B := hoCat.mk B) rfl rfl
    obtain ⟨ψ, hψ⟩ := exists_morphism g (A := hoCat.mk B) (B := hoCat.mk A) rfl rfl
    obtain ⟨l, rfl⟩ := exists_homMk H φ
    obtain ⟨r, rfl⟩ := exists_homMk H ψ
    obtain ⟨il⟩ := ((reads_homArr H l).eq_iff hφ).1 rfl
    obtain ⟨ir⟩ := ((reads_homArr H r).eq_iff hψ).1 rfl
    let x : Fin 2 → X.Obj := fun p ↦ ofTruncObj X (![A, B] p)
    let Φ := twoObjectsPins X x ≫ labelsToMarks (labelMarks X x)
    obtain ⟨ω, hω, ⟨c, hc, hcs, hct⟩, d, hd, hds, hdt⟩ :=
      (isRightAdjointArrow_iff H l r).2 ⟨_, _, f, g, hφ, hψ, ⟨adj⟩⟩
    obtain ⟨η, ε, h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
    let hZ := H.isMarked.isPinned.segal 1
    obtain ⟨c₁, hc₁⟩ := HoPoint.exists_arrow_eq (hZ := hZ) (c.map (Φ.app (op ⦋1⦌)))
      (p := MarkedArr.point (homArr H l))
      (q := ⟨edgeOf (pinned (X.cells 1)) (mapPoint Φ ω) 1 2⟩)
      ((congrArg _ hcs).trans (labelPins_labelledArrow X ![A, B] 0 1 l))
      ((congrArg _ hct).trans (edgeOf_map Φ ω 1 2).symm)
    obtain ⟨d₁, hd₁⟩ := HoPoint.exists_arrow_eq (hZ := hZ) (d.map (Φ.app (op ⦋1⦌)))
      (p := MarkedArr.point (homArr H r))
      (q := ⟨edgeOf (pinned (X.cells 1)) (mapPoint Φ ω) 2 3⟩)
      ((congrArg _ hds).trans (labelPins_labelledArrow X ![A, B] 1 0 r))
      ((congrArg _ hdt).trans (edgeOf_map Φ ω 2 3).symm)
    have : IsIso c₁ := (HoPoint.isIso_iff c₁).2 (hc₁.symm ▸ hc.map _)
    have : IsIso d₁ := (HoPoint.isIso_iff d₁).2 (hd₁.symm ▸ hd.map _)
    let l₁ : MarkedArr.point (homArr H l) ≅ f.point :=
      ⟨il.hom, il.inv, il.hom_inv_id, il.inv_hom_id⟩
    let r₁ : MarkedArr.point (homArr H r) ≅ g.point :=
      ⟨ir.hom, ir.inv, ir.hom_inv_id, ir.inv_hom_id⟩
    obtain ⟨W', v', q', hW', hs', ht', hv', hq', hε'⟩ :=
      exists_triangle_iso_of_unitCounitCellOf (hrows := H.segalRow) (hcols := H.column)
        (UnitCounitCellOf.map Φ h) ((asIso c₁).symm ≪≫ l₁) ((asIso d₁).symm ≪≫ r₁)
        i j hW hs ht hv hq hε
    let θ' := (pairLevelsCells X).inv
    have back : ∀ (n : ℕ), θ.app (op ⦋n⦌) ≫ θ'.app (op ⦋n⦌) = 𝟙 _ := fun n ↦
      (pairLevelsCells X).hom_inv_id_app (op ⦋n⦌)
    have e₂ : Φ ≫ pinnedι (X.cells 1) ≫ θ' = twoObjectsFst X x := by
      rw [← Category.assoc, twoObjectsPins_comp_pinnedι, Category.assoc,
        (pairLevelsCells X).hom_inv_id, Category.comp_id]
    refine ⟨x, ω, η, ε, W'.map (θ'.app (op ⦋2⦌)), v'.map (θ'.app (op ⦋1⦌)),
      q'.map (θ'.app (op ⦋1⦌)), h, hW'.map _, ?_, ?_, ?_, hq'.map _, ?_⟩
    · rw [HoArrow.src_map, hs']
      refine (congrArg (fun z ↦ mapPoint θ' (mapPoint (pinnedι (X.cells 1)) z))
        (triangleOf_map Φ ω 0 1 2)).trans ?_
      exact congrArg (fun k ↦ mapPoint k (triangleOf (twoObjects X x) ω 0 1 2)) e₂
    · rw [HoArrow.tgt_map, ht']
      exact congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌) t) (back 2)
    · have e₃ : (W'.map (θ'.app (op ⦋2⦌))).map ((pairLevels X).δ 1) =
          (W'.map ((X.cells 1).δ 1)).map (θ'.app (op ⦋1⦌)) :=
        HoArrow.map_map_op θ' (SimplexCategory.δ (1 : Fin 3)) W'
      have e₄ : (e.map (θ.app (op ⦋1⦌))).map (θ'.app (op ⦋1⦌)) = e := by
        rw [HoArrow.map_map, back, HoPoint.map_id_arrow_eq]
      exact e₃ ▸ (congrArg (fun u ↦ HoArrow.IsComposite _ u _) e₄).mp (hv'.map _)
    · have e₅ : ((ε.map (Φ.app (op ⦋1⦌))).map ((pinnedι (X.cells 1)).app (op ⦋1⦌))).map
          (θ'.app (op ⦋1⦌)) = ε.map ((twoObjectsFst X x).app (op ⦋1⦌)) := by
        refine (HoArrow.map_map _ _ _).trans ((HoArrow.map_map _ _ _).trans ?_)
        exact congrArg (fun k ↦ HoArrow.map (k.app (op ⦋1⦌)) ε) e₂
      exact e₅ ▸ hε'.map _

end CobordismProgram.Noncompact

end
