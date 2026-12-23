/-
Loops of the values at the middle of a cut circle as loops over two labels.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddleMonodromy
import Canon.FusionFieldTheory.Proofs.Boundary.FoldLoop
import Canon.FusionFieldTheory.Proofs.Boundary.RepinnedLoops
import Canon.FusionFieldTheory.Proofs.Powers.FamilyValue

/-!
# Loops at the middle of a cut circle

Lifts of the values of a family at the framed point and at the middle of a cut circle are
conjugate, by invertible 1-morphisms and independently of the loop of parameters, to the first
image and to the fold of one 1-morphism over two labels with cells along the loops.

## Main results

* `FusionFieldTheory.CircleValue.exists_middleLoops`: **the cells over two labels.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat.Bridge
  CobordismLow
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells fstLabel sndLabel oneLabel twoLabel
  LabelBicat labelMap labelHom isMarked_label isoOfCell edge_labelHom isSegalSpace_cells_row
  isSegalSpace_cells_column)
open HigherCat.Bridge (markOf startOf endOf pinned pinnedMark)
open CobordismLow.Slices (circleVertex UnitCircle)
open CobordismLow.DimensionOne (openBord toListBord)
open CobordismLow.DimensionOne.Lists (singlePoint familyVertex)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels)
open FusionFieldTheory.Extension (forgetColour)
open FusionFieldTheory.Boundary (EdgePath IsPathCell exists_isPathCell exists_conj_of_repinned)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {S : SSet.{0}} {M : Local.Diagram 2}
  (W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ M)
  {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M}
  (hh : W ≫ headRestrict M = pointFrom _ ≫ z) {φ : joinCurves ⟶ M}
  (ht : W ≫ tailRestrict M = Canon.mapSpace.proj joinCurves S ≫ φ)
  {Y : Type} [TopologicalSpace Y]
  (hT : IsSymmetricMonoidalComplete (Functor.curry.obj M))

include hh ht in
/-- **The cells over two labels.** For lifts `τ` at the framed point and `Θ` at the middle some
1-morphism over two labels has along every loop an invertible cell whose first image is conjugate
to the cell of `τ` and whose fold is conjugate to that of `Θ`; its second image lifts the values
at one downward point. -/
theorem exists_middleLoops (s : S _⦋0⦌) (g : C(UnitCircle, Y))
    {σ : (curves.obj (DimensionOne.Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex g) = σ)
    {τ Θ : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌}
    {y y' : Fin 2 → levelPoint (pinned (labelCells M 1)) 0}
    (hτ : τ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt W 1 (pointAt (framesPoint 1)))
    (hy : ∀ v : Fin 2,
      τ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v))
    (hΘ : Θ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt W 1 (pointAt ((curves.map (corner 1)).app (op ⦋0⦌) σ)))
    (hy' : ∀ v : Fin 2,
      Θ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v))
    {a b a' b' : LabelBicat hT oneLabel} {u : a ⟶ b} {w : a' ⟶ b'}
    (hu : u.edge = τ.app (op ⦋0⦌) s) (hw : w.edge = Θ.app (op ⦋0⦌) s) :
    ∃ (c d : LabelBicat hT twoLabel) (c₁ d₁ c₂ d₂ : LabelBicat hT oneLabel)
      (hc₁ : (labelMap hT fstLabel).obj c = c₁) (hd₁ : (labelMap hT fstLabel).obj d = d₁)
      (hc₂ : (labelMap hT gammaFold).obj c = c₂) (hd₂ : (labelMap hT gammaFold).obj d = d₂)
      (f : c ⟶ d) (D₀ : c₁ ⟶ a) (D₁ : d₁ ⟶ b)
      (κ : (labelHom hT fstLabel hc₁ hd₁).obj f ≫ D₁ ≅ D₀ ≫ u)
      (E₀ : c₂ ⟶ a') (E₁ : d₂ ⟶ b')
      (κ' : (labelHom hT gammaFold hc₂ hd₂).obj f ≫ E₁ ≅ E₀ ≫ w),
      (DimensionTwo.DualPart.IsInvertible D₀ ∧ DimensionTwo.DualPart.IsInvertible D₁ ∧
        DimensionTwo.DualPart.IsInvertible E₀ ∧ DimensionTwo.DualPart.IsInvertible E₁) ∧
        (∀ l : Δ[1] ⟶ S, (∀ i, intervalVertex i ≫ l = SSet.const s) →
          ∃ η : f ⟶ f, IsIso η ∧
            ∀ (α : u ⟶ u) (β : w ⟶ w), IsPathCell α (l ≫ τ) → IsPathCell β (l ≫ Θ) →
              Bicategory.whiskerRight ((labelHom hT fstLabel hc₁ hd₁).map η) D₁ ≫ κ.hom =
                  κ.hom ≫ Bicategory.whiskerLeft D₀ α ∧
                Bicategory.whiskerRight ((labelHom hT gammaFold hc₂ hd₂).map η) E₁ ≫ κ'.hom =
                  κ'.hom ≫ Bicategory.whiskerLeft E₀ β) ∧
        ∃ (n : DimensionOne.Lists.Name) (o : (openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌)
          (c₃ d₃ : LabelBicat hT oneLabel) (hc₃ : (labelMap hT sndLabel).obj c = c₃)
          (hd₃ : (labelMap hT sndLabel).obj d = d₃) (Φ : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌)
          (y₃ : Fin 2 → levelPoint (pinned (labelCells M 1)) 0),
          (toListBord.app _).app (op ⦋0⦌) o = familyVertex (singlePoint false n) ∧
          Φ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
            familyAt W 1 (pointAt ((openCurves.app _).app (op ⦋0⦌) o)) ∧
          (∀ v : Fin 2,
            Φ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y₃ v)) ∧
          ((labelHom hT sndLabel hc₃ hd₃).obj f).edge = Φ.app (op ⦋0⦌) s := by
  have : SSet.KanComplex ((labelCells M 1 _⦋0⦌) _⦋0⦌) :=
    (isSegalSpace_cells_row hT oneLabel (op ⦋0⦌)).1 0
  obtain ⟨q, hfold, hfst, n, o, hlist, hsnd⟩ := exists_middleValues W hh ht s g hσ
  obtain ⟨x, hx⟩ := exists_ends_familyAt W hh ht 2 q
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_pinned_lift (Y := labelCells M 2)
    (a := op ⦋1⦌) (b := op ⦋0⦌) (familyAt W 2 q)
    (fun v : Fin 2 ↦ (SSet.const (DimensionTwo.DualPart.pinPoint (x v)) : S ⟶ _)) fun v ↦ by
      rw [SSet.const_comp, hx v]
      exact congrArg SSet.const (DimensionTwo.DualPart.mapPoint_pinnedι_pinPoint _)
  let c : LabelBicat hT twoLabel :=
    ⟨markOf (pinnedMark (labelCells M 2)) (startOf (Φ.app (op ⦋0⦌) s))⟩
  let d : LabelBicat hT twoLabel :=
    ⟨markOf (pinnedMark (labelCells M 2)) (endOf (Φ.app (op ⦋0⦌) s))⟩
  let f : c ⟶ d := ⟨Φ.app (op ⦋0⦌) s, rfl, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ e : LabelBicat hT oneLabel, (labelMap hT fstLabel).obj c = e := ⟨_, rfl⟩
  obtain ⟨d₁, hd₁⟩ : ∃ e : LabelBicat hT oneLabel, (labelMap hT fstLabel).obj d = e := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ e : LabelBicat hT oneLabel, (labelMap hT gammaFold).obj c = e := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ e : LabelBicat hT oneLabel, (labelMap hT gammaFold).obj d = e := ⟨_, rfl⟩
  obtain ⟨Ψ, y₁, hΨ, hy₁, hc, hhom⟩ := hfst τ y hτ hy
  -- the value of the second lift between the ends of the first
  have hend : ∀ {R : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌}
      {y : Fin 2 → levelPoint (pinned (labelCells M 1)) 0},
      (∀ v : Fin 2, R ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v =
        SSet.const (y v)) →
      startOf (R.app (op ⦋0⦌) s) = y 0 ∧ endOf (R.app (op ⦋0⦌) s) = y 1 := fun {R y} h ↦ by
    refine ⟨?_, ?_⟩
    · rw [startOf, show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide]
      exact (congrArg (fun t ↦ t.app (op ⦋0⦌) s) (h 0)).trans (const_app_vertex _ s)
    · rw [endOf, show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide]
      exact (congrArg (fun t ↦ t.app (op ⦋0⦌) s) (h 1)).trans (const_app_vertex _ s)
  have hmark : ∀ v, markOf (pinnedMark (labelCells M 1)) (y₁ v) =
      markOf (pinnedMark (labelCells M 1)) (y v) :=
    fun v ↦ IsMarked.mark_eq_of_π₀_eq (pinnedMark (labelCells M 1)) (hc v)
  let u₁ : a ⟶ b := ⟨Ψ.app (op ⦋0⦌) s,
    ((congrArg (markOf _) (hend hy₁).1).trans (hmark 0)).trans
      ((congrArg (markOf _) (hend hy).1).symm.trans (by rw [← hu]; exact u.start_eq)),
    ((congrArg (markOf _) (hend hy₁).2).trans (hmark 1)).trans
      ((congrArg (markOf _) (hend hy).2).symm.trans (by rw [← hu]; exact u.end_eq))⟩
  obtain ⟨ν, hν, hconj⟩ := exists_conj_of_isHomotopic
    ((isMarked_label hT oneLabel).isPinned.segal 1) hhom s
  have hpu : DimensionTwo.DualPart.MarkedArr.point u = ⟨τ.app (op ⦋0⦌) s⟩ := congrArg HoPoint.mk hu
  let ν' : DimensionTwo.DualPart.MarkedArr.point u ≅ DimensionTwo.DualPart.MarkedArr.point u₁ :=
    eqToIso hpu ≪≫ asIso ν
  -- the two conjugations
  obtain ⟨hΦ₁, hΦ₁v⟩ := pinned_familyAt_label W fstLabel q hΦ hΦv
  obtain ⟨-, hΦ₂v⟩ := pinned_familyAt_label W gammaFold q hΦ hΦv
  obtain ⟨D₀, D₁, κ, hD₀, hD₁, hκ⟩ := exists_conj_of_repinned
    (hrows := isSegalSpace_cells_row hT oneLabel)
    (hcols := isSegalSpace_cells_column hT oneLabel) hΦ₁ hΨ hΦ₁v hy₁ s
    (f := (labelHom hT fstLabel hc₁ hd₁).obj f) (f' := u₁)
    (edge_labelHom hT fstLabel hc₁ hd₁ f) rfl
  obtain ⟨E₀, E₁, κ', hE₀, hE₁, hκ'⟩ := exists_conj_of_repinned
    (hrows := isSegalSpace_cells_row hT oneLabel)
    (hcols := isSegalSpace_cells_column hT oneLabel) (hfold Φ _ hΦ hΦv) hΘ hΦ₂v hy' s
    (f := (labelHom hT gammaFold hc₂ hd₂).obj f) (f' := w)
    (edge_labelHom hT gammaFold hc₂ hd₂ f) hw
  refine ⟨c, d, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, f, D₀, D₁,
    κ ≪≫ Bicategory.whiskerLeftIso D₀ (isoOfCell ν').symm,
    E₀, E₁, κ', ⟨hD₀, hD₁, hE₀, hE₁⟩, fun l hl ↦ ?_, n, o, _, _, rfl, rfl, _, _, hlist,
    hsnd Φ _ hΦ hΦv, (pinned_familyAt_label W sndLabel q hΦ hΦv).2,
    edge_labelHom hT sndLabel rfl rfl f⟩
  have hends : ∀ {K : SSet.{0}} (R : S ⟶ K) (i : Fin 2),
      pathEnd (l ≫ R) i = R.app (op ⦋0⦌) s := fun R i ↦ by
    rw [pathEnd, ← Category.assoc, hl i, SSet.const_comp]
    exact SSet.yonedaEquiv_const _
  obtain ⟨η, hη, hQ⟩ := exists_isPathCell (hC := hT) (f := f) (f' := f) (l ≫ Φ) (hends Φ 0)
    (hends Φ 1)
  refine ⟨η, hη, fun α β hα hβ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨α', -, hα'⟩ := exists_isPathCell (hC := hT) (k := oneLabel) (f := u₁) (f' := u₁)
      (l ≫ Ψ) (hends Ψ 0) (hends Ψ 1)
    have h₁ := hκ l hl _ α' ((hQ.labelHom (g := fstLabel) (hx := hc₁) (hy := hd₁)).trans
      (by rw [EdgePath.map, Category.assoc])) hα'
    have h₂ : α ≫ (isoOfCell ν').hom = (isoOfCell ν').hom ≫ α' := by
      have := hconj l hl (eqToHom hpu.symm ≫ α ≫ eqToHom hpu) α'
        ((HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).trans hα) hα'
      change α ≫ ν'.hom = ν'.hom ≫ α'
      simp only [ν', Iso.trans_hom, eqToIso.hom, asIso_hom]
      rw [Category.assoc, ← this]
      simp
      rfl
    rw [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, reassoc_of% h₁, Category.assoc,
      ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, Iso.symm_hom,
      ← cancel_mono (isoOfCell ν').hom |>.1 (show (α' ≫ (isoOfCell ν').inv) ≫ _ =
        ((isoOfCell ν').inv ≫ α) ≫ _ by simp [h₂])]
  · exact hκ' l hl _ β ((hQ.labelHom (g := gammaFold) (hx := hc₂) (hy := hd₂)).trans
      (by rw [EdgePath.map, Category.assoc])) hβ

end FusionFieldTheory.CircleValue
