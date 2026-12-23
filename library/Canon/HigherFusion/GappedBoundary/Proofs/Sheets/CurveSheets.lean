import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.ClosedTimes
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.Theory
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The map of sheets over a closed curve

A closed curve, with the clock which squashes all times into its own second interval, carries
sheets in two times to continuous wall bordisms in three times, one step wide in the first.  Their
ends in the first time are empty, so each is the empty one coming from the label zero.

## Main definitions

* `HigherFusion.Sheets.levelMap`: passing between the two ways to write a level.
* `HigherFusion.Sheets.Sheet.squash`: the squashing clock.
* `HigherFusion.Sheets.curveSheet`: the map of sheets.

## Main results

* `HigherFusion.Sheets.family_congr_of_eq`: a family of sheets has one image.
* `HigherFusion.Sheets.end_eq_empty`: the ends are empty.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow (Opens.fieldBord)
open CobordismLow.Opens (value)
open CobordismProgram.Excision (sideSub IsAdmissible)
open CobordismProgram.Wall (wallSide)
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {k : Fin 2 → ℕ} {a : SimplexCategory}

/-- Sheets with one family have the same grid, and the same heights and frames over the box. -/
theorem Sheet.eqOn_of_family_eq {S S' : Sheet k a.len} (e : S.family = S'.family) :
    S.grid = S'.grid ∧ EqOn S.height S'.height S.grid.box ∧
      EqOn S.frame S'.frame S.grid.box := by
  have hp : ∀ x ∈ S.grid.box, ∃ (p : Point 2 a.len) (hp : p ∈ S.family.family.total),
      timeParam p = x ∧ value S.family ⟨p, hp⟩ = S.frameVec x := fun x hx ↦ by
    let p : Point 2 a.len := (inclLinear 2 1 (fun _ ↦ S.height x, x.1), x.2)
    have hp : p ∈ S.family.family.total := mem_iUnion.2 ⟨0, S.mem_part_family.2 ⟨hx, rfl⟩⟩
    exact ⟨p, hp, rfl, S.value_family ⟨p, hp⟩⟩
  refine ⟨congrArg (fun σ ↦ σ.family.intervals) e, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    obtain ⟨p, hp₁, ht, hv⟩ := hp x hx
  · have hp₂ : p ∈ S'.family.family.total := e ▸ hp₁
    rw [← ht, ← S.fst_zero_eq_height hp₁, S'.fst_zero_eq_height hp₂]
  · have hp₂ : p ∈ S'.family.family.total := e ▸ hp₁
    have h := hv.symm.trans ((StructuredFamily.value_congr e hp₁ hp₂).trans
      (S'.value_family ⟨p, hp₂⟩))
    rw [← ht] at h ⊢
    exact funext fun i ↦ congrArg (fun v : Ambient 2 ↦ v.2) (congrFun h i)

/-- Passing between the level one step wide followed by `K` and its lengths. -/
def levelMap (K : MultiSimplex 2) (i : Fin 3) :
    Fin (((MultiSimplex.cons 2).obj (⦋1⦌, K) i).len + 1) →o
      Fin ((Fin.cons 1 (fun i ↦ (K i).len) : Fin 3 → ℕ) i + 1) :=
  (Fin.cases OrderHom.id (fun _ ↦ OrderHom.id) :
    ∀ i, Fin (((MultiSimplex.cons 2).obj (⦋1⦌, K) i).len + 1) →o
      Fin ((Fin.cons 1 (fun i ↦ (K i).len) : Fin 3 → ℕ) i + 1)) i

/-- Bordisms with fields at the label one read along a map of levels. -/
theorem map_level_one {n : ℕ} {D : FieldType n} {K K' : MultiSimplex n} (w : K' ⟶ K)
    {L : SimplexCategoryᵒᵖ}
    (σ : StructuredFamily (fieldStructure D) 1 (fun i ↦ (K i).len) L.unop) :
    ((Opens.fieldBord D).map (X := (((1 : ℕ), op K) : CobordismLow.Local.Index n))
        (Y := (((1 : ℕ), op K') : CobordismLow.Local.Index n))
        (HigherCat.Bridge.fromCanonGamma.map (𝟙 (Canon.SegalGamma.mk 1)), w.op)).app L σ =
      σ.reindex some (fun i ↦ (w i).toOrderHom) (𝟙 L.unop) := by
  refine (CobordismLow.Opens.fieldBord_map_apply
    (d := (((1 : ℕ), op K) : CobordismLow.Local.Index n))
    (d' := (((1 : ℕ), op K') : CobordismLow.Local.Index n)) _ σ).trans ?_
  exact congrArg (fun v : Canon.SegalGamma.mk 1 ⟶ Canon.SegalGamma.mk 1 ↦
    StructuredFamily.reindex σ v.toFun (fun i ↦ (w i).toOrderHom) (𝟙 L.unop))
    (HigherCat.Bridge.toCanonGamma_map_fromCanonGamma (𝟙 _))

variable {T : StructuredFamily (fieldStructure (frameType 2 2)) 1 ![1, 0] ⦋0⦌}
  (hT : IsClosedCurve T)

/-- The clock which squashes all times into the second interval of a curve. -/
def Sheet.squash (S : Sheet k a.len)
    (T : StructuredFamily (fieldStructure (frameType 2 2)) 1 ![1, 0] ⦋0⦌) :
    Clock T.family.intervals S.grid where
  toFun x := (T.family.intervals 1).lo 0 default +
    ((T.family.intervals 1).hi (Fin.last _) default - (T.family.intervals 1).lo 0 default) *
      Real.sigmoid x.1
  smooth := IsSmoothAlongFibres.of_contDiff
    (g := fun t : ℝ ↦ (T.family.intervals 1).lo 0 default +
      ((T.family.intervals 1).hi (Fin.last _) default - (T.family.intervals 1).lo 0 default) *
        Real.sigmoid t)
    (contDiff_const.add (contDiff_const.mul (contDiff_sigmoid.of_le le_top)))
  increasing x := by
    have h := ((Real.hasDerivAt_sigmoid x.1).const_mul
      ((T.family.intervals 1).hi (Fin.last _) default -
        (T.family.intervals 1).lo 0 default)).const_add ((T.family.intervals 1).lo 0 default)
    refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun h.hasFDerivAt.fderiv 1).symm
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact mul_pos (sub_pos.2 ((T.family.intervals 1).lo_lt_hi 0 default |>.trans_le
      ((T.family.intervals 1).monotone_hi default (Fin.zero_le _))))
      (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))
  mapsTo x _ := by
    have h : (T.family.intervals 1).lo 0 default < (T.family.intervals 1).hi (Fin.last _) default :=
      ((T.family.intervals 1).lo_lt_hi 0 default).trans_le
        ((T.family.intervals 1).monotone_hi default (Fin.zero_le _))
    have h₀ := Real.sigmoid_pos (x.1 1)
    have h₁ := Real.sigmoid_lt_one (x.1 1)
    constructor <;> nlinarith

/-- The family over a curve and a family of sheets. -/
def curveFamily (K : MultiSimplex 2) (σ : SheetFamily (fun i ↦ (K i).len) a) :
    StructuredFamily (fieldStructure (frameType 3 3)) 1
      (fun i ↦ ((MultiSimplex.cons 2).obj (⦋1⦌, K) i).len) a :=
  ((σ.2.choose.squash T).family hT).reindex some (levelMap K) (𝟙 a)

/-- The image of a family of sheets is that of any sheet with that family. -/
theorem family_congr_of_eq {K : MultiSimplex 2} (σ : SheetFamily (fun i ↦ (K i).len) a)
    (S : Sheet (fun i ↦ (K i).len) a.len) (hS : S.family = σ.1) :
    curveFamily hT K σ = ((S.squash T).family hT).reindex some (levelMap K) (𝟙 a) := by
  obtain ⟨hg, hh, hf⟩ := Sheet.eqOn_of_family_eq (σ.2.choose_spec.trans hS.symm)
  exact congrArg (fun τ ↦ StructuredFamily.reindex τ some (levelMap K) (𝟙 a))
    (Clock.family_congr hT (σ.2.choose.squash T) (S.squash T) hg hh hf rfl)

/-- The families over a curve and sheets have the side condition of the wall. -/
theorem isAdmissible_curveFamily {K : MultiSimplex 2} (σ : SheetFamily (fun i ↦ (K i).len) a) :
    IsAdmissible (wallSide 2) (curveFamily hT K σ) :=
  have h : IsAdmissible (wallSide 2) ((σ.2.choose.squash T).family hT) :=
    Clock.isAdmissible_family _ hT
  IsAdmissible.piece_top h (CobordismLow.Stage.isPiece_reindex 3
    ((σ.2.choose.squash T).family hT) some (levelMap K) (𝟙 a))

/-- The family over a curve and sheets read along maps is that over the sheets read along them. -/
theorem curveFamily_reindex {b : SimplexCategory} {K K' : MultiSimplex 2}
    (σ : SheetFamily (fun i ↦ (K i).len) b) (u : K' ⟶ K) (f : a ⟶ b) :
    curveFamily hT K' (σ.reindex (fun i ↦ (u i).toOrderHom) f) =
      (curveFamily hT K σ).reindex some
        (fun i ↦ ((MultiSimplex.cons 2).map
          (Prod.mkHom (𝟙 ⦋1⦌) u : (⦋1⦌, K') ⟶ (⦋1⦌, K)) i).toOrderHom) f := by
  let S := σ.2.choose
  rw [family_congr_of_eq hT (σ.reindex (fun i ↦ (u i).toOrderHom) f)
      (S.reindex (fun i ↦ (u i).toOrderHom) f)
      ((S.family_reindex _ f).trans (congrArg
        (fun τ ↦ StructuredFamily.reindex τ some (fun i ↦ (u i).toOrderHom) f) σ.2.choose_spec)),
    show curveFamily hT K σ = ((S.squash T).family hT).reindex some (levelMap K) (𝟙 b) from rfl,
    Clock.family_congr hT ((S.reindex (fun i ↦ (u i).toOrderHom) f).squash T)
      ((S.squash T).reindex (fun i ↦ (u i).toOrderHom) f) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl,
    Clock.family_reindex]
  refine (StructuredFamily.reindex_reindex _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (StructuredFamily.reindex_reindex _ _ _ _ _ _ _).symm)
  rw [Category.id_comp, Category.comp_id]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

/-- The family over a curve and sheets read along a map of parameters is read along it. -/
theorem curveFamily_param {b : SimplexCategory} {K : MultiSimplex 2}
    (σ : SheetFamily (fun i ↦ (K i).len) b) (f : a ⟶ b) :
    curveFamily hT K (σ.reindex (fun _ ↦ OrderHom.id) f) =
      (curveFamily hT K σ).reindex some (fun _ ↦ OrderHom.id) f := by
  have e : (fun i ↦ ((MultiSimplex.cons 2).map
      (Prod.mkHom (𝟙 ⦋1⦌) (𝟙 K) : (⦋1⦌, K) ⟶ (⦋1⦌, K)) i).toOrderHom) =
      fun _ ↦ OrderHom.id := funext fun i ↦ by cases i using Fin.cases <;> rfl
  exact (curveFamily_reindex hT σ (𝟙 K) f).trans
    (congrArg (fun g ↦ StructuredFamily.reindex (curveFamily hT K σ) some g f) e)

/-- **The map of sheets over a closed curve.** -/
def curveSheet : sheetSpace 2 ⟶ ((sideDiagram 2).level 1).slice.obj (op ⦋1⦌) where
  app K :=
    { app := fun L ↦ ↾fun σ : SheetFamily (fun i ↦ (K.unop i).len) L.unop ↦
        ⟨curveFamily hT K.unop σ, isAdmissible_curveFamily hT σ⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        refine Subtype.ext ?_
        exact curveFamily_param hT (K := K.unop) (a := L'.unop) (b := L.unop) σ f.unop }
  naturality K K' u := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine Subtype.ext ?_
    exact (curveFamily_reindex hT σ u.unop (𝟙 L.unop)).trans
      (map_level_one ((MultiSimplex.cons 2).map
        (Prod.mkHom (𝟙 ⦋1⦌) u.unop : (⦋1⦌, K'.unop) ⟶ (⦋1⦌, K.unop)))
        (curveFamily hT K.unop σ)).symm)

/-- **The ends of the families over a closed curve are empty.** -/
theorem end_eq_empty {K : MultiSimplex 2} (σ : SheetFamily (fun i ↦ (K i).len) a) (j : Fin 2) :
    ((curveFamily hT K σ).reindex some
      (fun i ↦ ((MultiSimplex.cons 2).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 K) :
        (⦋0⦌, K) ⟶ (⦋1⦌, K)) i).toOrderHom) (𝟙 a)).family.total = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨β, hb, β', -, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨-, β'', -, hp'⟩ := hβ
  obtain ⟨-, -, h⟩ := hp'
  have h0 := hb 0
  exact hT.notMem_cut _ h j ⟨h0.1.le, h0.2.le⟩

end HigherFusion.Sheets
