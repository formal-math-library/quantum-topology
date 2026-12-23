import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.ClosedPart
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.CurveSheets

/-!
# The values over a closed curve in a part with duals

A theory of the bordisms with a domain wall, read on the continuous model of the wall, is read on
the sheets over a closed curve.  Their ends are empty, so degenerate points, and over an object of
sheets the curve lies on one side of the wall, so a framed bordism.  So a part with duals holds the
values at all bordisms which are sheets over the curve up to paths.

## Main definitions

* `HigherFusion.Sheets.curveValue`: the sheets over a closed curve read by a map of the model.

## Main results

* `HigherFusion.Sheets.hasPointEnds_curveValue`: the ends are degenerate points.
* `HigherFusion.Sheets.exists_part_curves`: a part with duals holds the values over a closed curve.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat.Bridge
open Canon Canon.Bordism Canon.MultiSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow (Opens.fieldBord Opens.fieldBord_map_apply)
open CobordismProgram (PBordFrWallGamma)
open CobordismProgram.Wall (toWallSide wallSide)
open CobordismProgram.Excision (sideSub)
open HigherCat (NUpleSimplicialSpace symmMonoidalFun)
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {n m m' : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- A family without points does not change when its labels are forgotten. -/
theorem reindex_eq_self_of_total_eq_empty {D : FieldType n}
    (σ : StructuredFamily (fieldStructure D) m k a) (h : σ.family.total = ∅)
    (φ : Fin m → Option (Fin m)) :
    σ.reindex φ (fun _ ↦ OrderHom.id) (𝟙 a) = σ := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext σ.family.intervals.reindex_id
    (funext fun β ↦ Set.ext fun p ↦ ⟨?_, fun hp ↦ ?_⟩)) fun p _ hp' ↦
      absurd (h ▸ hp') (notMem_empty p)
  · rintro ⟨-, β', -, hp⟩
    exact ((Set.ext_iff.1 h _).1 (mem_iUnion.2 ⟨β', hp⟩)).elim
  · exact ((Set.ext_iff.1 h _).1 (mem_iUnion.2 ⟨β, hp⟩)).elim

/-- The maps of the levels at the label one read families along maps of intervals. -/
theorem val_map_sideDiagram {K K' : MultiSimplex 3} (u : K' ⟶ K) {L : SimplexCategoryᵒᵖ}
    (v : (((sideDiagram 2).level 1).obj (op K)).obj L)
    {τ : StructuredFamily (fieldStructure (frameType 3 3)) 1 (fun i ↦ (K i).len) L.unop}
    (hv : v.1 = τ) :
    ((((sideDiagram 2).level 1).map u.op).app L v).1 =
      τ.reindex some (fun i ↦ (u i).toOrderHom) (𝟙 L.unop) := by
  subst hv
  exact map_level_one u v.1

/-- An empty family of the model does not change along maps of labels. -/
theorem map_label_eq_self {K : MultiSimplex 3} {L : SimplexCategoryᵒᵖ}
    (z : ((sideDiagram 2).obj (Canon.SegalGamma.mk 1, op K)).obj L)
    {τ : StructuredFamily (fieldStructure (frameType 3 3)) 1 (fun i ↦ (K i).len) L.unop}
    (hz : z.1 = τ) (h : τ.family.total = ∅)
    (f : Canon.SegalGamma.mk 1 ⟶ Canon.SegalGamma.mk 1) :
    ((sideDiagram 2).map ((f, 𝟙 (op K)) :
      (Canon.SegalGamma.mk 1, op K) ⟶ (Canon.SegalGamma.mk 1, op K))).app L z = z := by
  subst hz
  refine Subtype.ext ?_
  refine (Opens.fieldBord_map_apply (d := (((1 : ℕ), op K) : CobordismLow.Local.Index 3))
    (d' := (((1 : ℕ), op K) : CobordismLow.Local.Index 3))
    (fromCanonGamma.map f, 𝟙 (op K)) z.1).trans ?_
  exact reindex_eq_self_of_total_eq_empty _ h _

/-- Two maps of labels at one level compose. -/
theorem map_map_label {d : ℕ} (F : Canon.GammaSpace.{0} d) {p q r : Canon.SegalGamma}
    (ρ : p ⟶ q) (c : q ⟶ r) (K : (MultiSimplex d)ᵒᵖ) {L : SimplexCategoryᵒᵖ}
    (z : (F.obj (p, K)).obj L) :
    (F.map ((c, 𝟙 K) : (q, K) ⟶ (r, K))).app L ((F.map ((ρ, 𝟙 K) : (p, K) ⟶ (q, K))).app L z) =
      (F.map ((ρ ≫ c, 𝟙 K) : (p, K) ⟶ (r, K))).app L z := by
  rw [← NatTrans.comp_app_apply, ← F.map_comp]
  exact congrArg (fun u ↦ (F.map u).app L z)
    (CategoryTheory.Prod.hom_ext rfl (Category.id_comp _))

/-- An empty family of the model comes from the label zero. -/
theorem exists_map_eq_of_total_eq_empty {K : MultiSimplex 3} {L : SimplexCategoryᵒᵖ}
    (z : ((sideDiagram 2).obj (Canon.SegalGamma.mk 1, op K)).obj L)
    {τ : StructuredFamily (fieldStructure (frameType 3 3)) 1 (fun i ↦ (K i).len) L.unop}
    (hz : z.1 = τ) (h : τ.family.total = ∅)
    (c : Canon.SegalGamma.mk 0 ⟶ Canon.SegalGamma.mk 1) :
    ∃ w, ((sideDiagram 2).map ((c, 𝟙 (op K)) :
      (Canon.SegalGamma.mk 0, op K) ⟶ (Canon.SegalGamma.mk 1, op K))).app L w = z := by
  let ρ : Canon.SegalGamma.mk 1 ⟶ Canon.SegalGamma.mk 0 := ⟨fun _ ↦ none⟩
  refine ⟨((sideDiagram 2).map ((ρ, 𝟙 (op K)) :
    (Canon.SegalGamma.mk 1, op K) ⟶ (Canon.SegalGamma.mk 0, op K))).app L z, ?_⟩
  exact (map_map_label (sideDiagram 2) ρ c (op K) z).trans (map_label_eq_self z hz h (ρ ≫ c))

variable {T : StructuredFamily (fieldStructure (frameType 2 2)) 1 ![1, 0] ⦋0⦌}
  (hT : IsClosedCurve T) {P : Canon.GammaSpace.{0} 3} (g : sideDiagram 2 ⟶ P)

/-- The sheets over a closed curve read by a map of the continuous model of the wall. -/
def curveValue : sheetSpace 2 ⟶ (slice (P.level 1)).obj (op ⦋1⦌) :=
  curveSheet hT ≫ sliceMap ((Functor.curry.map g).app (Canon.SegalGamma.mk 1)) (op ⦋1⦌)

/-- **The ends over a closed curve are degenerate points.** -/
theorem hasPointEnds_curveValue : HasPointEnds (N := 1) (curveValue hT g) := by
  intro j K L σ
  let u : (MultiSimplex.cons 2).obj (⦋0⦌, K) ⟶ (MultiSimplex.cons 2).obj (⦋1⦌, K) :=
    (MultiSimplex.cons 2).map
      (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 K) : (⦋0⦌, K) ⟶ (⦋1⦌, K))
  let v := ((curveSheet hT).app (op K)).app L σ
  let e := (((sideDiagram 2).level 1).map u.op).app L v
  let K0 := op ((MultiSimplex.cons 2).obj (⦋0⦌, K))
  let c : Canon.SegalGamma.mk 0 ⟶ Canon.SegalGamma.mk 1 :=
    Canon.SegalGamma.ofSimplexHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  obtain ⟨w₀, hback⟩ := exists_map_eq_of_total_eq_empty e
    (val_map_sideDiagram u v (τ := curveFamily hT K σ) rfl) (end_eq_empty hT σ j) c
  refine ⟨(g.app (Canon.SegalGamma.mk 0, K0)).app L w₀, ?_⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality
    ((c, 𝟙 K0) : (Canon.SegalGamma.mk 0, K0) ⟶ (Canon.SegalGamma.mk 1, K0))) L) w₀
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (((Functor.curry.map g).app (Canon.SegalGamma.mk 1)).naturality u.op) L) v
  refine h₁.symm.trans ((congrArg ((g.app (Canon.SegalGamma.mk 1, K0)).app L) hback).trans
    (h₂.trans ?_))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CobordismGeneral.DualPart.deloop_map_levelIndex P 1 u) L)
      ((g.app (Canon.SegalGamma.mk 1, op ((MultiSimplex.cons 2).obj (⦋1⦌, K)))).app L v)).symm

include hT in
/-- **A part with duals holds the values at the sheets over a closed curve.** -/
theorem exists_part_curves {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : HigherCat.IsSymmetricMonoidalComplete C)
    (Zw : (symmMonoidalFun (PBordFrWallGamma 2 3) C).Obj) :
    ∃ (D : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K)) ∧
      HigherCat.IsSymmetricMonoidalComplete D ∧ HigherCat.HasDuals D ∧
      ∀ (K : MultiSimplex 2)
        (y : (((PBordFrWallGamma 2 3).obj (1 : ℕ)).obj
          (op ((MultiSimplex.cons 2).obj (⦋1⦌, K)))) _⦋0⦌)
        (σ : ((sheetSpace 2).obj (op K)) _⦋0⦌),
        SSet.π₀.mk (((toWallSide 2).app
              ((1 : ℕ), op ((MultiSimplex.cons 2).obj (⦋1⦌, K)))).app (op ⦋0⦌) y) =
            SSet.π₀.mk (((curveSheet hT).app (op K)).app (op ⦋0⦌) σ) →
          (symmMonoidalFun.evalAt C (op ((MultiSimplex.cons 2).obj (⦋1⦌, K))) y).app (op ⦋0⦌) Zw ∈
            Set.range (((ι.app (1 : ℕ)).app
              (op ((MultiSimplex.cons 2).obj (⦋1⦌, K)))).app (op ⦋0⦌)) := by
  obtain ⟨P, g, r, f₀, hP, hPs, h0, hr, hA0, hval, hside⟩ := exists_wallModel hC Zw
  have hobj : ∀ x : ((sheetSpace 2).obj (op (MultiSimplex.cell 0 2))) _⦋0⦌,
      SSet.π₀.mk (X := P.deloop.obj (op (MultiSimplex.cell 2 4)))
          (((curveValue hT g).app (op (MultiSimplex.cell 0 2))).app (op ⦋0⦌) x) ∈
        CobordismGeneral.DualPart.imageComponents (Canon.PBordFr 3) P
          (MultiSimplex.cell 2 4) := fun x ↦ by
    obtain ⟨c, hc, hpos⟩ := exists_mul_height_pos (by simp [MultiSimplex.cell_len]) x.2.choose
    let v : ((sideSub (wallSide 2)).toDiagram.obj
        ((1 : ℕ), op ((MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.cell 0 2)))) _⦋0⦌ :=
      ((curveSheet hT).app (op (MultiSimplex.cell 0 2))).app (op ⦋0⦌) x
    obtain ⟨q, hq⟩ := exists_π₀_mk_eq_sideTuple hc v
      (σ := curveFamily hT (MultiSimplex.cell 0 2) x) rfl fun p hp ↦ by
        have hb := (((x.2.choose.squash T).family hT).family.isOpenPullback_reindex some
          (levelMap (MultiSimplex.cell 0 2)) (𝟙 ⦋0⦌) p hp).1
        obtain ⟨hbox, h0, -⟩ := ((x.2.choose.squash T).mem_total_family hT).1 hb
        have hs := hpos _ (sheetTime_mem_box hbox)
        rwa [← h0] at hs
    have e := (SSet.mapπ₀_mk _ v).symm.trans ((congrArg (SSet.mapπ₀ (g.app
      (Canon.SegalGamma.mk 1, op
          ((MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.cell 0 2))))) hq).trans
        (SSet.mapπ₀_mk _ _))
    exact Eq.mpr (congrArg (· ∈ _) e) (hside c hc _ q)
  obtain ⟨D, ι, hι, hD, hd, hland⟩ := exists_part_of_closedSheets (N := 1) (φ := curveValue hT g)
    hC hP hPs h0 r hr f₀ hA0 (hasPointEnds_curveValue hT g) hobj
  refine ⟨D, ι, hι, hD, hd, fun K y σ h ↦ hland K σ _ ((hval _ y).symm.trans ?_)⟩
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (g.app
    (Canon.SegalGamma.mk 1, op ((MultiSimplex.cons 2).obj (⦋1⦌, K))))) h).trans
      (SSet.mapπ₀_mk _ _))

end HigherFusion.Sheets
