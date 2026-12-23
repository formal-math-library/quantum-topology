/-
Pinned lifts of the values of shifted cells with parameters at one point, and their cells.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddleLoops
import Canon.FusionFieldTheory.Proofs.Extension.MovedLoops

/-!
# Lifts at one point

The values at one point of shifted cells with parameters, whose rows do not depend on these, lift
to pinned edges with the pins of the head and of the row.  These are the boundaries at the point,
and the cells of paths of boundaries are the cells of their paths.  Lifts at points of one
component are conjugate by invertible 1-morphisms, compatibly with the cells along every loop.

## Main results

* `FusionFieldTheory.CircleValue.exists_pointLift`: **the lift at a point.**
* `FusionFieldTheory.CircleValue.exists_conj_of_pointLifts`: **lifts in one component.**
* `FusionFieldTheory.Boundary.IsPathCell.eq_id_of_pathArrow`: loops with the constant arrow.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat.Bridge
  CobordismLow
open HigherCat hiding cellIndex pinned decalage
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells oneLabel LabelBicat isMarked_label
  isoOfCell isSegalSpace_cells_row isSegalSpace_cells_column imageAt)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lineIndex
  lineMap)
open FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace Boundary

/-- **Loops with the constant arrow have identity cells.** -/
theorem IsPathCell.eq_id_of_pathArrow {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {k : SegalGamma} {x y : LabelBicat hC k} {f : x ⟶ y}
    {S : SSet.{0}} {τ : S ⟶ (pinned ((C.obj k).cells 1) _⦋1⦌) _⦋0⦌} {l : Δ[1] ⟶ S} {s : S _⦋0⦌}
    (hs : τ.app (op ⦋0⦌) s = f.edge) (hl : pathArrow l = pathArrow (SSet.const s))
    {α : f ⟶ f} (hα : IsPathCell α (l ≫ τ)) : α = 𝟙 f := by
  refine hα.eq ?_
  show _ = (pathArrow (l ≫ τ)).map _
  rw [← pathArrow_map, hl, pathArrow_map, SSet.const_comp, hs, pathArrow_const,
    HoArrow.map_id_arrow, constMap_app_zero_apply]
  exact HoPoint.arrow_id f.point

end Boundary

namespace CircleValue

section Lift

variable {K : SSet.{0}} {M : Local.Diagram 2}
  (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ M)
  {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M}
  (hh : W ≫ headRestrict M = pointFrom _ ≫ z) {φ : forgetLast ⋙ curves ⟶ M}
  (ht : W ≫ tailRestrict M =
    Canon.mapSpace.proj joinCurves K ≫ Functor.whiskerRight joinRight curves ≫ φ)
  (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M))

include hh ht in
/-- **The lift at a point.** The values at a point lift to pinned edges with the pins of the head
and of the row; these are the boundaries at the point, and the cells of paths of boundaries are
the cells of their paths. -/
theorem exists_pointLift (q : (curves.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌)
    {u x : levelPoint (pinned (labelCells M 1)) 0}
    (hu : imageAt (pinnedι _) u = Extension.headValue (z.app (Local.Index.mk 1 (cellIndex 0 0)) ≫
      M.map (headCell 1 0 0)) 0)
    (hx : imageAt (pinnedι _) x = (curveCells φ 1 0 0).app (op ⦋0⦌) q) :
    ∃ τ : K ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌,
      τ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W 1 (pointAt q) ∧
      (∀ v : Fin 2, τ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v =
        SSet.const (![u, x] v)) ∧
      (∀ (s : K _⦋0⦌) (E : levelPoint (pinned (labelCells M 1)) 1),
        IsBoundary (F := curves ⋙ tensorRight K) W u (q, s) x E ↔ E = τ.app (op ⦋0⦌) s) ∧
      ∀ (l : Δ[1] ⟶ K) {e a : LabelBicat hM oneLabel} {Fa Fa' : e ⟶ a} (w : Fa ≅ Fa'),
        IsBoundaryIso (F := curves ⋙ tensorRight K) W u
            (((curves.obj (lineIndex 1 ⦋0⦌)).σ 0 q, SSet.yonedaEquiv l))
            (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 x) w ↔
          Boundary.IsPathCell w.hom (l ≫ τ) := by
  have hpt : ∀ s : K _⦋0⦌, (familyAt W 1 (pointAt q)).app (op ⦋0⦌) s =
      (boxValue (F := curves ⋙ tensorRight K) W 1 0 0).app (op ⦋0⦌)
        (cutsAt (F := curves ⋙ tensorRight K) (SimplexCategory.σ (0 : Fin 1)) (q, s)) := fun s ↦ by
    refine congrArg ((shiftedValue W 1 0 0).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
    refine (const_app_vertex (pointAt q) s).trans ?_
    exact congrArg (fun θ ↦ (curves.map (lineMap 1 θ)).app (op ⦋0⦌) q) (Subsingleton.elim _ _)
  have hend : ∀ v : Fin 2,
      (SSet.const (![u, x] v) : K ⟶ _) ≫ ((pinnedι (labelCells M 1)).app (op ⦋0⦌)).app (op ⦋0⦌) =
        familyAt W 1 (pointAt q) ≫ vertexApp (labelCells M 1) (op ⦋1⦌) (op ⦋0⦌) v := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [SSet.const_comp]
      refine Eq.trans (congrArg SSet.const (hu.trans ?_)) (shiftedValue_start W hh 1 _).symm
      exact congrArg ((z.app _ ≫ M.map (headCell 1 0 0)).app (op ⦋0⦌)) rfl
    · rw [SSet.const_comp]
      refine Eq.trans ?_ (shiftedValue_end W ht 1 (SSet.const (pointAt q)) (𝟙 K)).symm
      rw [SSet.const_comp]
      refine congrArg SSet.const (hx.trans ?_)
      change _ = (φ.app _).app (op ⦋0⦌)
        ((curves.map _).app (op ⦋0⦌) ((curves.map _).app (op ⦋0⦌) q))
      refine congrArg ((φ.app _).app (op ⦋0⦌)) ?_
      have e : lineCell 1 0 0 = (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :
          lineIndex 1 ⦋0⦌ ⟶ joinIndex.obj (Local.Index.mk 1 (cellIndex 0 0))) ≫
            joinRight.app (Local.Index.mk 1 (cellIndex 0 0)) :=
        Prod.ext (Category.id_comp _).symm (Quiver.Hom.unop_inj (funext fun i ↦ match i with
          | 0 => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
      exact congrArg (fun t ↦ t.app (op ⦋0⦌) q)
        ((congrArg curves.map e).trans (curves.map_comp _ _))
  obtain ⟨τ, hτ, hτv⟩ := exists_pinned_lift (Y := labelCells M 1) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (familyAt W 1 (pointAt q)) (fun v : Fin 2 ↦ (SSet.const (![u, x] v) : K ⟶ _)) hend
  have hbox : ∀ s, IsBoundary (F := curves ⋙ tensorRight K) W u (q, s) x (τ.app (op ⦋0⦌) s) :=
    fun s ↦ by
    refine ⟨(congrArg (fun t ↦ t.app (op ⦋0⦌) s) hτ).trans (hpt s), fun i ↦ ?_⟩
    refine ((congrArg (fun t ↦ t.app (op ⦋0⦌) s) (hτv i)).trans (const_app_vertex _ s)).trans ?_
    exact (degenerateColumn_zero _).symm
  refine ⟨τ, hτ, hτv, fun s E ↦ ⟨fun h ↦ h.unique (hbox s), fun h ↦ h ▸ hbox s⟩,
    fun l {e a Fa Fa'} w ↦ ?_⟩
  have hσ : ∀ {Z : SSet.{0}} (c : Z _⦋0⦌) (t : K _⦋1⦌),
      (SSet.const c : K ⟶ Z).app (op ⦋1⦌) t = Z.σ 0 c := fun {Z} c t ↦
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ Z.map θ.op c) (Subsingleton.elim _ _)
  have hpath : IsBoundaryPath (F := curves ⋙ tensorRight K) W u
      (((curves.obj (lineIndex 1 ⦋0⦌)).σ 0 q, SSet.yonedaEquiv l))
      (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 x) (SSet.yonedaEquiv (l ≫ τ)) := by
    refine ⟨?_, fun i ↦ ?_⟩
    · refine (congrArg (fun t ↦ t.app (op ⦋1⦌) (SSet.yonedaEquiv l)) hτ).trans ?_
      refine congrArg ((shiftedValue W 1 0 0).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
      refine (hσ (pointAt q) _).trans ?_
      refine (SSet.σ_naturality_apply (curves.map _) 0 q).symm.trans ?_
      exact congrArg (fun θ ↦ (curves.map (lineMap 1 θ)).app (op ⦋1⦌)
        ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0 q)) (Subsingleton.elim _ _)
    · refine ((congrArg (fun t ↦ t.app (op ⦋1⦌) (SSet.yonedaEquiv l)) (hτv i)).trans
        (hσ _ _)).trans ?_
      refine Eq.trans ?_ (degenerateColumn_zero _).symm
      fin_cases i <;> rfl
  constructor
  · rintro ⟨E, hE, he⟩
    rw [hE.unique hpath, Equiv.symm_apply_apply] at he
    exact he
  · intro h
    refine ⟨_, hpath, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact h

include hh ht in
/-- **Lifts in one component.** Lifts at points of one component are conjugate by invertible
1-morphisms, which carry the cells along every loop to one another. -/
theorem exists_conj_of_pointLifts (s : K _⦋0⦌) {q q' : (curves.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌}
    (hq : SSet.π₀.mk q = SSet.π₀.mk q') {τ τ' : K ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌}
    {y y' : Fin 2 → levelPoint (pinned (labelCells M 1)) 0}
    (hτ : τ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W 1 (pointAt q))
    (hy : ∀ v : Fin 2,
      τ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v))
    (hτ' : τ' ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W 1 (pointAt q'))
    (hy' : ∀ v : Fin 2,
      τ' ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v))
    {a b a' b' : LabelBicat hM oneLabel} {f : a ⟶ b} {f' : a' ⟶ b'}
    (hf : f.edge = τ.app (op ⦋0⦌) s) (hf' : f'.edge = τ'.app (op ⦋0⦌) s) :
    ∃ (D₀ : a ⟶ a') (D₁ : b ⟶ b') (κ : f ≫ D₁ ≅ D₀ ≫ f'),
      DimensionTwo.DualPart.IsInvertible D₀ ∧ DimensionTwo.DualPart.IsInvertible D₁ ∧
        ∀ l : Δ[1] ⟶ K, (∀ i, intervalVertex i ≫ l = SSet.const s) →
          ∀ (α : f ⟶ f) (β : f' ⟶ f'), Boundary.IsPathCell α (l ≫ τ) →
            Boundary.IsPathCell β (l ≫ τ') →
              Bicategory.whiskerRight α D₁ ≫ κ.hom = κ.hom ≫ Bicategory.whiskerLeft D₀ β := by
  have : SSet.KanComplex ((labelCells M 1 _⦋0⦌) _⦋0⦌) :=
    (isSegalSpace_cells_row hM oneLabel (op ⦋0⦌)).1 0
  obtain ⟨Ψ, y₁, hΨ, hy₁, hc, hhom⟩ := exists_isHomotopic_pinned_familyAt W hh
    (φ := Functor.whiskerRight joinRight curves ≫ φ) ht 1 s
    (q := pointAt q) (q' := pointAt q') (HigherCat.Bridge.π₀_mk_app_eq _ hq) hτ hy
  have hvert : ∀ {R : K ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌}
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
  let f₁ : a ⟶ b := ⟨Ψ.app (op ⦋0⦌) s,
    ((congrArg (markOf _) (hvert hy₁).1).trans (hmark 0)).trans
      ((congrArg (markOf _) (hvert hy).1).symm.trans (by rw [← hf]; exact f.start_eq)),
    ((congrArg (markOf _) (hvert hy₁).2).trans (hmark 1)).trans
      ((congrArg (markOf _) (hvert hy).2).symm.trans (by rw [← hf]; exact f.end_eq))⟩
  obtain ⟨ν, hν, hconj⟩ := exists_conj_of_isHomotopic
    ((isMarked_label hM oneLabel).isPinned.segal 1) hhom s
  have hp : DimensionTwo.DualPart.MarkedArr.point f = ⟨τ.app (op ⦋0⦌) s⟩ := congrArg HoPoint.mk hf
  let ν' : DimensionTwo.DualPart.MarkedArr.point f ≅ DimensionTwo.DualPart.MarkedArr.point f₁ :=
    eqToIso hp ≪≫ asIso ν
  obtain ⟨D₀, D₁, κ, hD₀, hD₁, hκ⟩ := Boundary.exists_conj_of_repinned
    (hrows := isSegalSpace_cells_row hM oneLabel)
    (hcols := isSegalSpace_cells_column hM oneLabel) hΨ hτ' hy₁ hy' s (f := f₁) (f' := f') rfl hf'
  refine ⟨D₀, D₁, Bicategory.whiskerRightIso (isoOfCell ν') D₁ ≪≫ κ, hD₀, hD₁,
    fun l hl α β hα hβ ↦ ?_⟩
  have hends : ∀ i : Fin 2, pathEnd (l ≫ Ψ) i = f₁.edge := fun i ↦ by
    rw [pathEnd, ← Category.assoc, hl i, SSet.const_comp]
    exact SSet.yonedaEquiv_const _
  obtain ⟨α', -, hα'⟩ := Boundary.exists_isPathCell (hC := hM) (f := f₁) (f' := f₁) (l ≫ Ψ)
    (hends 0) (hends 1)
  have h₂ : α ≫ (isoOfCell ν').hom = (isoOfCell ν').hom ≫ α' := by
    have := hconj l hl (eqToHom hp.symm ≫ α ≫ eqToHom hp) α'
      ((HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).trans hα) hα'
    change α ≫ ν'.hom = ν'.hom ≫ α'
    simp only [ν', Iso.trans_hom, eqToIso.hom, asIso_hom]
    rw [Category.assoc, ← this]
    simp
    rfl
  rw [Iso.trans_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.comp_whiskerRight_assoc, h₂,
    Bicategory.comp_whiskerRight, Category.assoc, hκ l hl α' β hα' hβ, Category.assoc]

end Lift

end CircleValue

end FusionFieldTheory
