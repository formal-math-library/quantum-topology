/-
Cells with rows joined by paths to given rows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.StillJoined
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Cells over fixed rows, up to paths

The cells with rows joined by a path to given rows `φ` form the homotopy fibre of the space of
cells over the space of rows.  As the rows fibre the cells, every component of it is that of cells
whose rows are `φ`, and two such are in one component exactly when they are joined over rows
which stand still.  The components remember the path, which joined cells forget.

## Main definitions

* `FusionFieldTheory.CircleValue.rowedFibre`: cells with a path of their rows to given ones.
* `FusionFieldTheory.CircleValue.stillRowsPoint`: cells with exactly the given rows, with no movement.

## Main results

* `FusionFieldTheory.CircleValue.isJoinedStill_iff_componentOf`: **components and still rows.**
* `FusionFieldTheory.CircleValue.componentOf_rowsPathPoint`: **cells moved along their rows.**
* `FusionFieldTheory.CircleValue.exists_stillRows`: **exact rows, still on the source.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra CobordismLow
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex joinRight)
open Canon.mapSpace (homEquiv)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- A constant family of maps is the constant map at its map. -/
theorem homEquiv_symm_proj {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{0}} (K : SSet.{0})
    (t : X ⟶ Y) :
    homEquiv.symm (Canon.mapSpace.proj X K ≫ t) =
      (SSet.const (Canon.mapSpace.ofHom t) : K ⟶ Canon.mapSpace X Y) := by
  refine homEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  rfl

/-- The component of an image. -/
theorem componentOf_comp {S T : SSet.{0}} (s : (Δ[0] : SSet.{0}) ⟶ S) (h : S ⟶ T) :
    componentOf (s ≫ h) = SSet.mapπ₀ h (componentOf s) := by
  rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp]

/-- **Ends of an edge in a homotopy fibre.** The start of an edge with the path of the edge to its
end is in the component of the end with the constant path. -/
theorem componentOf_hoFiber_edge {X Z : SSet.{0}} {f : X ⟶ Z} {z : Z _⦋0⦌}
    (σ : (Δ[1] : SSet.{0}) ⟶ X) (hz : (SSet.stdSimplex.δ 0 ≫ σ) ≫ f = SSet.const z) :
    componentOf (hoPullback.mk (f := f) (g := (SSet.const z : Δ[0] ⟶ Z))
        (SSet.stdSimplex.δ 1 ≫ σ) (𝟙 _) (pathSpace.ofHom (σ ≫ f))
        (by rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const, Category.assoc])
        (by rw [Category.id_comp, pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const,
          ← Category.assoc, hz])) =
      componentOf (hoPullback.lift (a := SSet.stdSimplex.δ 0 ≫ σ) (b := 𝟙 _) (f := f)
        (g := (SSet.const z : Δ[0] ⟶ Z)) (hz.trans (Category.id_comp _).symm)) := by
  let e₁ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ 0
  let a : (Δ[0] : SSet.{0}) ⟶ hoPullback (𝟙 (Δ[1] : SSet.{0})) e₁ :=
    hoPullback.mk (SSet.stdSimplex.δ 1) (𝟙 _) (pathSpace.ofHom (𝟙 _))
      (by rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const])
      (by rw [Category.id_comp, pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const,
        Category.comp_id])
  let b : (Δ[0] : SSet.{0}) ⟶ hoPullback (𝟙 (Δ[1] : SSet.{0})) e₁ :=
    hoPullback.lift (a := e₁) (b := 𝟙 _) (by rw [Category.comp_id, Category.id_comp])
  have hb := (isWeakEquivalence_hoPullback_lift_id_left e₁).bijective_mapπ₀
  have hone : componentOf a = componentOf b := by
    obtain ⟨u, hu⟩ := hb.2 (componentOf a)
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective u
    rw [← hu, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    rw [show u = SSet.yonedaEquiv (𝟙 _) from SSet.yonedaEquiv.symm.injective
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ (Category.id_comp _))
  let m : hoPullback (𝟙 (Δ[1] : SSet.{0})) e₁ ⟶ hoPullback f (SSet.const z : Δ[0] ⟶ Z) :=
    hoPullback.map σ (𝟙 _) (σ ≫ f) (Category.id_comp _)
      (by rw [Category.id_comp, ← Category.assoc, hz])
  have h := congrArg (SSet.mapπ₀ m) hone
  rw [← componentOf_comp, ← componentOf_comp] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg componentOf (hoPullback.hom_ext ?_ ?_ ?_)
    · simp [a, m]
    · simp [a, m]
    · rw [hoPullback.mk_path, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        pathSpace.ofHom, pathSpace.ofHom, Category.comp_id, ← MonoidalClosed.curry_natural_right]
  · exact congrArg componentOf ((hoPullback.lift_map _ _ _ _ _ _).trans
      (hoPullback.lift_congr _ rfl (Category.comp_id _)))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {X : Local.Diagram 1}
  {φ : forgetLast ⋙ X ⟶ model C} {A B : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C}

variable (p) in
/-- The cells with a path from their rows to the rows `φ`. -/
abbrev rowedFibre (φ : forgetLast ⋙ X ⟶ model C) : SSet.{0} :=
  hoFiber (rowedCellsRows p X) (Canon.mapSpace.ofHom φ)

/-- Cells with rows, as a point over their rows. -/
theorem rowedPoint_rows (hh : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) :
    rowedPoint hh ht ≫ rowedCellsRows p X = SSet.const (Canon.mapSpace.ofHom φ) :=
  (rowedLift_rows _ _ _ _).trans (homEquiv_symm_proj _ φ)

/-- Cells with rows exactly `φ`, with the path which stands still. -/
def stillRowsPoint (hh : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) :
    (Δ[0] : SSet.{0}) ⟶ rowedFibre p φ :=
  hoPullback.lift (b := 𝟙 _) ((rowedPoint_rows hh ht).trans (Category.id_comp _).symm)

/-- The path of a homotopy starts at its start. -/
theorem ofHom_homEquiv_symm_ev_zero {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{0}}
    (Φ : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y) {t : X ⟶ Y}
    (h : ∀ j, SSet.ι₀ ≫ Φ.app j = t.app j) :
    pathSpace.ofHom (homEquiv.symm Φ) ≫ pathSpace.ev _ 0 =
      SSet.const (Canon.mapSpace.ofHom t) := by
  rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const, ← homEquiv_symm_proj]
  exact (δ_comp_eq_iff (ι := fun Z ↦ SSet.ι₀) (fun Z ↦ (Canon.fst_comp_ι Z).1) _ _).2
    fun j ↦ (congrArg (fun u ↦ SSet.ι₀ ≫ NatTrans.app u j)
      (Equiv.apply_symm_apply _ Φ)).trans (h j)

/-- The path of a homotopy ends at its end. -/
theorem ofHom_homEquiv_symm_ev_one {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{0}}
    (Φ : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y) {t : X ⟶ Y}
    (h : ∀ j, SSet.ι₁ ≫ Φ.app j = t.app j) :
    pathSpace.ofHom (homEquiv.symm Φ) ≫ pathSpace.ev _ 1 =
      SSet.const (Canon.mapSpace.ofHom t) := by
  rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const, ← homEquiv_symm_proj]
  exact (δ_comp_eq_iff (ι := fun Z ↦ SSet.ι₁) (fun Z ↦ (Canon.fst_comp_ι Z).2) _ _).2
    fun j ↦ (congrArg (fun u ↦ SSet.ι₁ ≫ NatTrans.app u j)
      (Equiv.apply_symm_apply _ Φ)).trans (h j)

/-- Cells with a homotopy of their rows to `φ`, as a point. -/
def rowsPathPoint {ψ : forgetLast ⋙ X ⟶ model C}
    (hh : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ ψ)
    (Φ : forgetLast ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (h₀ : ∀ d, SSet.ι₀ ≫ Φ.app d = ψ.app d) (h₁ : ∀ d, SSet.ι₁ ≫ Φ.app d = φ.app d) :
    (Δ[0] : SSet.{0}) ⟶ rowedFibre p φ :=
  hoPullback.mk (rowedPoint hh ht) (𝟙 _) (pathSpace.ofHom (homEquiv.symm Φ))
    (by rw [rowedPoint_rows, ofHom_homEquiv_symm_ev_zero (X := forgetLast ⋙ X) Φ h₀])
    (by rw [Category.id_comp, ofHom_homEquiv_symm_ev_one (X := forgetLast ⋙ X) Φ h₁])

/-- **Cells moved along their rows.** A homotopy over rows from cells to cells with rows `φ` puts
the first, with the path of the rows, in the component of the second. -/
theorem componentOf_rowsPathPoint {ψ : forgetLast ⋙ X ⟶ model C}
    (hhA : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htA : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ ψ)
    (hhB : B ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htB : B ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ)
    {Φ : forgetLast ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C}
    (g₀ : ∀ d, SSet.ι₀ ≫ Φ.app d = ψ.app d) (g₁ : ∀ d, SSet.ι₁ ≫ Φ.app d = φ.app d)
    {H : joinIndex ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C}
    (h₀ : ∀ d, SSet.ι₀ ≫ H.app d = A.app d) (h₁ : ∀ d, SSet.ι₁ ≫ H.app d = B.app d)
    (hh : H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : H ≫ tailRestrict (model C) =
      Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫ Φ) :
    componentOf (rowsPathPoint hhA htA Φ g₀ g₁) = componentOf (stillRowsPoint hhB htB) := by
  obtain ⟨σ, hA, hB, hσ⟩ := exists_edge_rowedCells h₀ h₁ hh ht
  have eA : SSet.stdSimplex.δ 1 ≫ σ = rowedPoint hhA htA :=
    rowedCells_hom_ext (hA.trans (rowedLift_cells _ _ _ _).symm)
  have eB : SSet.stdSimplex.δ 0 ≫ σ = rowedPoint hhB htB :=
    rowedCells_hom_ext (hB.trans (rowedLift_cells _ _ _ _).symm)
  refine Eq.trans ?_ ((componentOf_hoFiber_edge σ
    ((congrArg (· ≫ _) eB).trans (rowedPoint_rows hhB htB))).trans ?_)
  · refine congrArg componentOf (hoPullback.hom_ext ?_ ?_ ?_)
    · rw [rowsPathPoint, hoPullback.mk_fst, hoPullback.mk_fst, eA]
    · rw [rowsPathPoint, hoPullback.mk_snd, hoPullback.mk_snd]
    · rw [rowsPathPoint, hoPullback.mk_path, hoPullback.mk_path, hσ]
  · exact congrArg componentOf (hoPullback.lift_congr _ eB rfl)

/-- A homotopy over rows which stand still joins the still points in the fibre. -/
theorem IsJoinedStill.componentOf_eq (h : IsJoinedStill p φ A B)
    (hhA : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htA : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ)
    (hhB : B ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htB : B ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) :
    componentOf (stillRowsPoint hhA htA) = componentOf (stillRowsPoint hhB htB) := by
  obtain ⟨H, h₀, h₁, hh, ht⟩ := h
  obtain ⟨σ, hA, hB, hσ⟩ := exists_edge_rowedCells h₀ h₁ hh ht
  have e : σ ≫ rowedCellsRows p X = SSet.stdSimplex.isTerminalObj₀.from _ ≫
      (SSet.const (Canon.mapSpace.ofHom φ) : (Δ[0] : SSet.{0}) ⟶ _) := by
    rw [hσ, homEquiv_symm_proj, SSet.comp_const]
  let s : (Δ[1] : SSet.{0}) ⟶ rowedFibre p φ := hoPullback.lift e
  refine Eq.trans ?_ ((componentOf_δ s).trans ?_)
  all_goals refine congrArg componentOf ?_
  · refine (hoPullback.lift_congr _ (rowedCells_hom_ext ((rowedLift_cells _ _ _ _).trans hA.symm))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (hoPullback.comp_lift e _).symm
  · refine (hoPullback.comp_lift e _).trans (hoPullback.lift_congr _
      (rowedCells_hom_ext (hB.trans (rowedLift_cells _ _ _ _).symm))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Both ends of a homotopy over rows which stand still have these rows. -/
theorem IsJoinedStill.ends (h : IsJoinedStill p φ A B) :
    (A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) ∧
      (B ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        B ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) := by
  obtain ⟨H, h₀, h₁, hh, ht⟩ := h
  have key : ∀ (ι : ∀ Z : SSet.{0}, Z ⟶ Z ⊗ Δ[1]) {V : joinIndex ⋙ X ⟶ _},
      (∀ {Z Z' : SSet.{0}} (g : Z ⟶ Z'), ι Z ≫ (g ▷ Δ[1]) = g ≫ ι Z') →
      (∀ Z : SSet.{0}, ι Z ≫ fst Z _ = 𝟙 Z) → (∀ d, ι _ ≫ H.app d = V.app d) →
      V ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        V ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ := by
    intro ι V hnat hfst hV
    refine ⟨NatTrans.ext (funext fun d ↦ ?_), NatTrans.ext (funext fun d ↦ ?_)⟩
    · refine (congrArg (· ≫ _) (hV d).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (ι _ ≫ ·) (NatTrans.congr_app hh d)).trans ?_))
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      exact toUnit_unique _ _
    · refine (congrArg (· ≫ _) (hV d).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (ι _ ≫ ·) (NatTrans.congr_app ht d)).trans ?_))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hnat _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ.app d) (hfst _)).trans (Category.id_comp _))
  exact ⟨key (fun Z ↦ SSet.ι₀) (fun g ↦ by ext <;> rfl) (fun Z ↦ SSet.ι₀_fst Z) h₀,
    key (fun Z ↦ SSet.ι₁) (fun g ↦ by ext <;> rfl) (fun Z ↦ SSet.ι₁_fst Z) h₁⟩

/-- Cells joined over rows which stand still are in one component, along any path of the rows. -/
theorem IsJoinedStill.componentOf_rowsPathPoint {ψ : forgetLast ⋙ X ⟶ model C}
    (h : IsJoinedStill p ψ A B)
    (hhA : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htA : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ ψ)
    (hhB : B ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htB : B ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ ψ)
    (Φ : forgetLast ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (g₀ : ∀ d, SSet.ι₀ ≫ Φ.app d = ψ.app d) (g₁ : ∀ d, SSet.ι₁ ≫ Φ.app d = φ.app d) :
    componentOf (rowsPathPoint hhA htA Φ g₀ g₁) = componentOf (rowsPathPoint hhB htB Φ g₀ g₁) := by
  obtain ⟨H, h₀, h₁, hh, ht⟩ := h
  obtain ⟨σ, hA, hB, hσ⟩ := exists_edge_rowedCells h₀ h₁ hh ht
  let r : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hr : ∀ i, SSet.stdSimplex.δ i ≫ r = 𝟙 _ := fun _ ↦
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let s : (Δ[1] : SSet.{0}) ⟶ rowedFibre p φ := hoPullback.mk σ r
    (r ≫ pathSpace.ofHom (homEquiv.symm Φ))
    (by rw [hσ, homEquiv_symm_proj, Category.assoc, ofHom_homEquiv_symm_ev_zero (X := forgetLast ⋙ X) Φ g₀,
      SSet.comp_const])
    (by rw [Category.assoc, ofHom_homEquiv_symm_ev_one (X := forgetLast ⋙ X) Φ g₁])
  refine Eq.trans ?_ ((componentOf_δ s).trans ?_)
  all_goals refine congrArg componentOf ?_
  · refine Eq.symm ((hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.hom_ext ?_ ?_ ?_))
    · rw [hoPullback.mk_fst, rowsPathPoint, hoPullback.mk_fst]
      exact rowedCells_hom_ext (hA.trans (rowedLift_cells _ _ _ _).symm)
    · rw [hoPullback.mk_snd, rowsPathPoint, hoPullback.mk_snd, hr]
    · rw [hoPullback.mk_path, rowsPathPoint, hoPullback.mk_path, ← Category.assoc, hr,
        Category.id_comp]
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.hom_ext ?_ ?_ ?_)
    · rw [hoPullback.mk_fst, rowsPathPoint, hoPullback.mk_fst]
      exact rowedCells_hom_ext (hB.trans (rowedLift_cells _ _ _ _).symm)
    · rw [hoPullback.mk_snd, rowsPathPoint, hoPullback.mk_snd, hr]
    · rw [hoPullback.mk_path, rowsPathPoint, hoPullback.mk_path, ← Category.assoc, hr,
        Category.id_comp]

/-- The cells with rows exactly `φ` compare with those over paths. -/
theorem bijective_mapπ₀_stillRows (hC : IsTarget C) :
    Function.Bijective (SSet.mapπ₀ (hoPullback.lift
      (Limits.pullback.condition (f := rowedCellsRows p X)
        (g := (SSet.const (Canon.mapSpace.ofHom φ) : (Δ[0] : SSet.{0}) ⟶ _))))) :=
  have := fibration_rowedCellsRows p X hC
  (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback _ _)).bijective_mapπ₀

/-- **Components and still rows.** Cells with rows `φ` are joined over rows which stand still
exactly when their points are in one component of the cells over paths to `φ`. -/
theorem isJoinedStill_iff_componentOf (hC : IsTarget C)
    (hhA : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htA : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ)
    (hhB : B ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htB : B ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) :
    IsJoinedStill p φ A B ↔
      componentOf (stillRowsPoint hhA htA) = componentOf (stillRowsPoint hhB htB) := by
  refine ⟨fun h ↦ h.componentOf_eq hhA htA hhB htB, fun h ↦ ?_⟩
  let g : (Δ[0] : SSet.{0}) ⟶ _ := SSet.const (Canon.mapSpace.ofHom φ)
  let P := Limits.pullback (rowedCellsRows p X) g
  let a : (Δ[0] : SSet.{0}) ⟶ P := Limits.pullback.lift (rowedPoint hhA htA) (𝟙 _)
    ((rowedPoint_rows hhA htA).trans (Category.id_comp _).symm)
  let b : (Δ[0] : SSet.{0}) ⟶ P := Limits.pullback.lift (rowedPoint hhB htB) (𝟙 _)
    ((rowedPoint_rows hhB htB).trans (Category.id_comp _).symm)
  have hab : componentOf a = componentOf b := by
    refine (bijective_mapπ₀_stillRows hC).1 ?_
    rw [← componentOf_comp, ← componentOf_comp]
    refine Eq.trans ?_ (h.trans ?_) <;> refine congrArg componentOf ?_
    · exact (hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _
        (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _))
    · exact ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _
        (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _))).symm
  have := fibration_rowedCellsRows p X hC
  have : Fibration (Limits.pullback.snd (rowedCellsRows p X) g) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex P := isFibrant_of_fibration (Limits.pullback.snd (rowedCellsRows p X) g)
  obtain ⟨e, he₁, he₀⟩ := exists_edge_of_componentOf_eq hab
  obtain ⟨H, h₀, h₁, hh, ht⟩ := exists_homotopy_of_rowedEdge (A := A) (B := B)
    (e ≫ Limits.pullback.fst _ _)
    (by rw [← Category.assoc _ e, he₁, Limits.pullback.lift_fst]; exact rowedLift_cells _ _ _ _)
    (by rw [← Category.assoc _ e, he₀, Limits.pullback.lift_fst]; exact rowedLift_cells _ _ _ _)
  rw [Category.assoc e, Limits.pullback.condition, ← Category.assoc, SSet.comp_const,
    ← homEquiv_symm_proj, Equiv.apply_symm_apply] at ht
  exact ⟨H, h₀, h₁, hh, ht⟩

/-- Chains of cells joined over rows which stand still are joined at once. -/
theorem isJoinedStill_of_eqvGen (hC : IsTarget C)
    (hhA : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (htA : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ)
    (h : Relation.EqvGen (IsJoinedStill p φ) A B) : IsJoinedStill p φ A B := by
  let Over (U : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C) : Prop :=
    U ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
      U ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ
  have key : ∀ {U V}, Relation.EqvGen (IsJoinedStill p φ) U V → (Over U ↔ Over V) ∧
      ∀ (hU : Over U) (hV : Over V),
        componentOf (stillRowsPoint hU.1 hU.2) = componentOf (stillRowsPoint hV.1 hV.2) := by
    intro U V h
    induction h with
    | rel U V h =>
      exact ⟨iff_of_true h.ends.1 h.ends.2, fun hU hV ↦ h.componentOf_eq hU.1 hU.2 hV.1 hV.2⟩
    | refl U => exact ⟨Iff.rfl, fun _ _ ↦ rfl⟩
    | symm U V _ ih => exact ⟨ih.1.symm, fun hU hV ↦ (ih.2 hV hU).symm⟩
    | trans U V W _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hU hW ↦ (ih.2 hU (ih.1.1 hU)).trans (ih'.2 (ih.1.1 hU) hW)⟩
  obtain ⟨e, hc⟩ := key h
  exact (isJoinedStill_iff_componentOf hC hhA htA (e.1 ⟨hhA, htA⟩).1 (e.1 ⟨hhA, htA⟩).2).2
    (hc ⟨hhA, htA⟩ (e.1 ⟨hhA, htA⟩))

/-- Every component over paths has cells with rows exactly `φ`. -/
theorem exists_stillRowsPoint (hC : IsTarget C) (c : SSet.π₀ (rowedFibre p φ)) :
    ∃ (A : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C)
      (hh : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
      (ht : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ),
      componentOf (stillRowsPoint hh ht) = c := by
  obtain ⟨x, rfl⟩ := (bijective_mapπ₀_stillRows hC).2 c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective x
  let σ := s ≫ Limits.pullback.fst _ _
  obtain ⟨A, hA⟩ := Canon.mapSpace.ofHom_surjective (homEquiv (σ ≫ rowedCellsCells p X))
  have hA' : σ ≫ rowedCellsCells p X = homEquiv.symm (Canon.mapSpace.proj _ Δ[0] ≫ A) :=
    (Equiv.symm_apply_apply _ _).symm.trans (congrArg homEquiv.symm hA.symm)
  have hr : σ ≫ rowedCellsRows p X =
      homEquiv.symm (Canon.mapSpace.proj _ Δ[0] ≫ φ) := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, homEquiv_symm_proj,
      SSet.comp_const]
  have hcancel : ∀ {Z Y : Local.Diagram 2} {u v : Z ⟶ Y},
      Canon.mapSpace.proj Z Δ[0] ≫ u = Canon.mapSpace.proj Z Δ[0] ≫ v → u = v :=
    fun h ↦ Canon.mapSpace.ofHom_injective h
  have hh : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := hcancel (by
    have := (rowedCells_cond σ).1
    rw [hA', Equiv.apply_symm_apply, Category.assoc] at this
    refine this.trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (pointFrom_unique _).symm)
  have ht : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ := hcancel (by
    have := (rowedCells_cond σ).2
    rw [hA', Equiv.apply_symm_apply, Category.assoc, hr, Equiv.apply_symm_apply] at this
    refine this.trans (NatTrans.ext (funext fun d ↦ ?_))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app d)
      (whiskerRight_fst (X.map (joinRight.app d)) (Δ[0] : SSet.{0}))).trans (Category.assoc _ _ _)))
  refine ⟨A, hh, ht, ?_⟩
  rw [← componentOf_comp]
  exact congrArg componentOf (((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _
    (rowedCells_hom_ext (hA'.trans (rowedLift_cells _ _ _ _).symm))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))).symm)

/-- Pulling back cells with paths of their rows. -/
def rowedFibreMap {X' : Local.Diagram 1} (f : X' ⟶ X) {φ' : forgetLast ⋙ X' ⟶ model C}
    (hf : Functor.whiskerLeft forgetLast f ≫ φ = φ') : rowedFibre p φ ⟶ rowedFibre p φ' :=
  hoPullback.map (rowedPullback f) (𝟙 _)
    (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model C))
    (rowedPullback_rows f).symm
    (by rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.precomp_ofHom, hf])

/-- Still points pull back to still points. -/
theorem stillRowsPoint_rowedFibreMap {X' : Local.Diagram 1} (f : X' ⟶ X)
    {φ' : forgetLast ⋙ X' ⟶ model C} (hf : Functor.whiskerLeft forgetLast f ≫ φ = φ')
    (hh : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) :
    stillRowsPoint hh ht ≫ rowedFibreMap f hf =
      stillRowsPoint (φ := φ') (whiskerLeft_comp_head f hh) (hf ▸ whiskerLeft_comp_tail f ht) := by
  refine (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ ?_ (Category.comp_id _))
  refine rowedCells_hom_ext ?_
  rw [Category.assoc, rowedPullback_cells, ← Category.assoc, rowedPoint, rowedLift_cells,
    rowedPoint, rowedLift_cells]
  refine homEquiv.injective ?_
  rw [Canon.mapSpace.homEquiv_precomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact NatTrans.ext (funext fun d ↦ (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ A.app d) (whiskerRight_fst ((Functor.whiskerLeft joinIndex f).app d) _)).trans
      (Category.assoc _ _ _)))

/-- **Exact rows, still on the source.** A component of cells over paths to `φ` whose pull back
along `f` is that of cells `A` has cells with rows exactly `φ` which pull back to cells joined to
`A` over rows which stand still. -/
theorem exists_stillRows (hC : IsTarget C) {X' : Local.Diagram 1} (f : X' ⟶ X)
    {φ' : forgetLast ⋙ X' ⟶ model C} (hf : Functor.whiskerLeft forgetLast f ≫ φ = φ')
    (c : SSet.π₀ (rowedFibre p φ)) {A : joinIndex ⋙ X' ⟶ onLevels shiftLevels ⋙ model C}
    (hA : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (hAt : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X' ≫ φ')
    (h : SSet.mapπ₀ (rowedFibreMap f hf) c = componentOf (stillRowsPoint hA hAt)) :
    ∃ (W : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C)
      (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
      (ht : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ),
      componentOf (stillRowsPoint hh ht) = c ∧
        IsJoinedStill p φ' (Functor.whiskerLeft joinIndex f ≫ W) A := by
  subst hf
  obtain ⟨W, hh, ht, rfl⟩ := exists_stillRowsPoint hC c
  refine ⟨W, hh, ht, rfl, (isJoinedStill_iff_componentOf hC (whiskerLeft_comp_head f hh)
    (whiskerLeft_comp_tail f ht) hA hAt).2 ?_⟩
  rwa [← componentOf_comp, stillRowsPoint_rowedFibreMap] at h

end FusionFieldTheory.CircleValue

end
