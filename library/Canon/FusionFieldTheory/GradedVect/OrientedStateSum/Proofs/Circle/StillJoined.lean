/-
Cells joined over rows which stand still.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ForgetRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.JoinedPullbacks
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredTheory

/-!
# Cells joined over constant rows

The shifted cells with first column at the unit and rows at the outer faces form a space, fibred
over the space of rows, naturally in the curves.  Homotopies over rows which stand still are its
edges over constant edges.  On coloured curves the rows are, up to homotopy, those on curves with
parameters.

## Main definitions

* `FusionFieldTheory.CircleValue.rowedCells`: the space of cells with rows at the outer faces.

## Main results

* `FusionFieldTheory.CircleValue.fibration_rowedCellsRows`: **the rows fibre the cells.**
* `FusionFieldTheory.CircleValue.IsJoinedStill.symm`: homotopies over still rows turn round.
* `FusionFieldTheory.CircleValue.isWeakEquivalence_precomp_colours`: **curves with parameters.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra CobordismLow
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast colouredFrameType colouredPairing curveTensor toFields)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight)
open Canon.mapSpace (homEquiv)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-! ### Maps out of a tensor with the interval -/

section Tensor

variable {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{0}}

/-- Constant maps into a space of maps restrict to constant ones. -/
theorem comp_homEquiv_symm_proj {K L : SSet.{0}} (s : K ⟶ L) (t : X ⟶ Y) :
    s ≫ homEquiv.symm (Canon.mapSpace.proj X L ≫ t) =
      homEquiv.symm (Canon.mapSpace.proj X K ≫ t) := by
  refine homEquiv.injective ?_
  rw [Canon.mapSpace.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact NatTrans.ext (funext fun j ↦
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.app j) (whiskerLeft_fst _ _)))

/-- Maps into a space of maps composed with a map are the composites. -/
theorem homEquiv_postcomp {Z : J ⥤ SSet.{0}} {K : SSet.{0}} (σ : K ⟶ Canon.mapSpace X Y)
    (u : Y ⟶ Z) :
    homEquiv (σ ≫ Canon.mapSpace.postcomp X u) = homEquiv σ ≫ u :=
  rfl

/-- An edge of maps ends at a map exactly when the homotopy does. -/
theorem δ_comp_eq_iff {i : Fin 2} {ι : ∀ Z : SSet.{0}, Z ⟶ Z ⊗ Δ[1]}
    (hι : ∀ Z : SSet.{0}, fst Z Δ[0] ≫ ι Z = Z ◁ SSet.stdSimplex.δ i)
    (σ : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X Y) (t : X ⟶ Y) :
    SSet.stdSimplex.δ i ≫ σ = homEquiv.symm (Canon.mapSpace.proj X Δ[0] ≫ t) ↔
      ∀ j, ι (X.obj j) ≫ (homEquiv σ).app j = t.app j := by
  rw [← homEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply, Canon.mapSpace.homEquiv_comp]
  refine ⟨fun h j ↦ ?_, fun h ↦ NatTrans.ext (funext fun j ↦ ?_)⟩
  · have : IsSplitEpi (fst (X.obj j) (Δ[0] : SSet.{0})) :=
      ⟨⟨⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _), lift_fst _ _⟩⟩⟩
    refine (cancel_epi (fst (X.obj j) (Δ[0] : SSet.{0}))).1 ?_
    rw [← Category.assoc, hι]
    exact NatTrans.congr_app h j
  · change X.obj j ◁ SSet.stdSimplex.δ i ≫ (homEquiv σ).app j = fst _ _ ≫ t.app j
    rw [← hι, Category.assoc, h]

end Tensor

/-- A fibration lifts a triangle of the base with given lifts of the two edges at its first
vertex. -/
theorem exists_lift_triangle {E B : SSet.{0}} {q : E ⟶ B} [Fibration q]
    (e₁ e₂ : (Δ[1] : SSet.{0}) ⟶ E)
    (h : SSet.stdSimplex.δ 1 ≫ e₁ = SSet.stdSimplex.δ 1 ≫ e₂) (τ : (Δ[2] : SSet.{0}) ⟶ B)
    (h₁ : SSet.stdSimplex.δ 2 ≫ τ = e₁ ≫ q) (h₂ : SSet.stdSimplex.δ 1 ≫ τ = e₂ ≫ q) :
    ∃ e : (Δ[1] : SSet.{0}) ⟶ E, SSet.stdSimplex.δ 1 ≫ e = SSet.stdSimplex.δ 0 ≫ e₁ ∧
      SSet.stdSimplex.δ 0 ≫ e = SSet.stdSimplex.δ 0 ≫ e₂ ∧
      e ≫ q = SSet.stdSimplex.δ 0 ≫ τ := by
  have sq : CommSq (SSet.horn₂₀.isPushout.desc e₁ e₂ h) (Λ[2, 0] : (Δ[2] : SSet.{0}).Subcomplex).ι
      q τ := ⟨SSet.horn₂₀.isPushout.hom_ext
    (by rw [IsPushout.inl_desc_assoc, SSet.horn.ι_ι_assoc, h₁])
    (by rw [IsPushout.inr_desc_assoc, SSet.horn.ι_ι_assoc, h₂])⟩
  have l₁ : SSet.stdSimplex.δ 2 ≫ sq.lift = e₁ := by
    rw [← SSet.horn.ι_ι (0 : Fin 3) 2 (by simp), Category.assoc, sq.fac_left,
      IsPushout.inl_desc]
  have l₂ : SSet.stdSimplex.δ 1 ≫ sq.lift = e₂ := by
    rw [← SSet.horn.ι_ι (0 : Fin 3) 1 (by simp), Category.assoc, sq.fac_left,
      IsPushout.inr_desc]
  refine ⟨SSet.stdSimplex.δ 0 ≫ sq.lift, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg (SSet.stdSimplex.δ 0 ≫ ·) l₁)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ sq.lift) ((SSet.stdSimplex.{0}.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.{0}.map
        (SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 1) (by simp)).symm).trans
          (SSet.stdSimplex.{0}.map_comp _ _)))
  · refine Eq.trans ?_ (congrArg (SSet.stdSimplex.δ 0 ≫ ·) l₂)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ sq.lift) ((SSet.stdSimplex.{0}.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.{0}.map
        (SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl).symm).trans
          (SSet.stdSimplex.{0}.map_comp _ _)))
  · rw [Category.assoc, sq.fac_right]

/-! ### The space of cells with rows -/

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) (X : Local.Diagram 1)

/-- The space of shifted cells with first column at the unit and rows at the outer faces. -/
abbrev rowedCells : SSet.{0} :=
  Limits.pullback
    (lift (Canon.mapSpace.postcomp (joinIndex ⋙ X) (headRestrict (model C)))
      (Canon.mapSpace.postcomp (joinIndex ⋙ X) (tailRestrict (model C))))
    (lift (homEquiv.symm (Canon.mapSpace.proj (joinIndex ⋙ X) _ ≫ pointFrom _ ≫ unitVertices C p))
      (Canon.mapSpace.precomp (Functor.whiskerRight joinRight X) (model C)) :
        Canon.mapSpace (forgetLast ⋙ X) (model C) ⟶ _)

/-- The cells of the space. -/
abbrev rowedCellsCells :
    rowedCells p X ⟶ Canon.mapSpace (joinIndex ⋙ X) (onLevels shiftLevels ⋙ model C) :=
  Limits.pullback.fst _ _

/-- The rows of the space. -/
abbrev rowedCellsRows : rowedCells p X ⟶ Canon.mapSpace (forgetLast ⋙ X) (model C) :=
  Limits.pullback.snd _ _

variable {p X}

/-- A map into the space has first column at the unit and its rows at the outer faces. -/
theorem rowedCells_cond {K : SSet.{0}} (σ : K ⟶ rowedCells p X) :
    homEquiv (σ ≫ rowedCellsCells p X) ≫ headRestrict (model C) =
        pointFrom _ ≫ unitVertices C p ∧
      homEquiv (σ ≫ rowedCellsCells p X) ≫ tailRestrict (model C) =
        Functor.whiskerRight joinRight (X ⋙ tensorRight K) ≫
          homEquiv (σ ≫ rowedCellsRows p X) := by
  constructor
  · have h := congrArg (fun t ↦ homEquiv (t ≫ fst _ _))
      (congrArg (σ ≫ ·) Limits.pullback.condition)
    simp only [Category.assoc, lift_fst] at h
    refine Eq.trans (Eq.trans rfl h) ?_
    rw [comp_homEquiv_symm_proj, comp_homEquiv_symm_proj, Equiv.apply_symm_apply,
      ← Category.assoc]
    exact congrArg (· ≫ _) (pointFrom_unique _)
  · have h := congrArg (fun t ↦ homEquiv (t ≫ snd _ _))
      (congrArg (σ ≫ ·) Limits.pullback.condition)
    simp only [Category.assoc, lift_snd] at h
    exact Eq.trans rfl (h.trans rfl)

section Lift

variable {K : SSet.{0}} (U : joinIndex ⋙ X ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
  (Φ : forgetLast ⋙ X ⋙ tensorRight K ⟶ model C)
  (hh : U ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : U ≫ tailRestrict (model C) = Functor.whiskerRight joinRight (X ⋙ tensorRight K) ≫ Φ)

include hh ht in
/-- Cells with rows, as a map into the space. -/
def rowedLift : K ⟶ rowedCells p X :=
  Limits.pullback.lift (homEquiv.symm U) (homEquiv.symm Φ) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, comp_homEquiv_symm_proj]
      refine homEquiv.injective ?_
      rw [homEquiv_postcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine hh.trans ?_
      rw [← Category.assoc]
      exact congrArg (· ≫ _) (pointFrom_unique _).symm
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
      refine homEquiv.injective ?_
      rw [homEquiv_postcomp, Canon.mapSpace.homEquiv_precomp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact ht)

/-- Its cells. -/
theorem rowedLift_cells : rowedLift U Φ hh ht ≫ rowedCellsCells p X = homEquiv.symm U :=
  Limits.pullback.lift_fst _ _ _

/-- Its rows. -/
theorem rowedLift_rows : rowedLift U Φ hh ht ≫ rowedCellsRows p X = homEquiv.symm Φ :=
  Limits.pullback.lift_snd _ _ _

end Lift

/-- The rows are determined by the cells. -/
theorem rowedCells_hom_ext {K : SSet.{0}} {σ σ' : K ⟶ rowedCells p X}
    (h : σ ≫ rowedCellsCells p X = σ' ≫ rowedCellsCells p X) : σ = σ' := by
  refine Limits.pullback.hom_ext h (homEquiv.injective ?_)
  refine eq_of_whiskerRight_joinRight (X := X ⋙ tensorRight K)
    ((rowedCells_cond σ).2.symm.trans (Eq.trans ?_ (rowedCells_cond σ').2))
  rw [h]

variable (p X) in
/-- **The rows fibre the space of cells.** -/
theorem fibration_rowedCellsRows (hC : IsTarget C) : Fibration (rowedCellsRows p X) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  have hi' : Mono i ∧ Canon.IsWeakEquivalence i := by
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    exact ⟨inferInstance, Canon.IsWeakEquivalence.of_anodyne (SSet.anodyneExtensions.horn_ι k)⟩
  obtain ⟨_, hw⟩ := hi'
  refine ⟨fun {u v} sq ↦ ?_⟩
  let U := homEquiv (u ≫ rowedCellsCells p X)
  let Φ := homEquiv v
  let i' : joinIndex ⋙ X ⋙ tensorRight A ⟶ joinIndex ⋙ X ⋙ tensorRight B :=
    Functor.whiskerLeft (joinIndex ⋙ X) ((tensoringRight SSet.{0}).map i)
  have : Mono i' :=
    have : ∀ d, Mono (i'.app d) := fun d ↦
      ⟨fun g g' w ↦ CartesianMonoidalCategory.hom_ext _ _
        (by simpa [i'] using w =≫ fst _ _)
        ((cancel_mono i).1 (by simpa [i'] using w =≫ snd _ _))⟩
    NatTrans.mono_of_mono_app i'
  have ht : U ≫ tailRestrict (model C) =
      i' ≫ Functor.whiskerRight joinRight (X ⋙ tensorRight B) ≫ Φ := by
    have e : homEquiv (u ≫ rowedCellsRows p X) =
        Functor.whiskerLeft (forgetLast ⋙ X) ((tensoringRight SSet.{0}).map i) ≫ Φ :=
      (congrArg homEquiv sq.w).trans (Canon.mapSpace.homEquiv_comp i v)
    refine (rowedCells_cond u).2.trans ((congrArg (_ ≫ ·) e).trans ?_)
    refine NatTrans.ext (funext fun d ↦ ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ.app d)
      (whisker_exchange (X.map (joinRight.app d)) i).symm).trans (Category.assoc _ _ _))
  obtain ⟨W, hW, hWh, hWt⟩ := Codiagonal.exists_headed_tail_extension
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x) (unitVertices C p) i'
    (fun d ↦ hw.whiskerLeft _) U (fun d ↦ NatTrans.congr_app (rowedCells_cond u).1 d) _ ht
  refine ⟨⟨⟨rowedLift W Φ (NatTrans.ext (funext hWh)) hWt, ?_, ?_⟩⟩⟩
  · refine rowedCells_hom_ext ?_
    rw [Category.assoc, rowedLift_cells]
    refine homEquiv.injective ((Canon.mapSpace.homEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    exact hW
  · rw [rowedLift_rows, Equiv.symm_apply_apply]

variable {A B : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C}

/-- Cells with rows, as a point. -/
def rowedPoint {φ : forgetLast ⋙ X ⟶ model C}
    (hh : A ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ) :
    (Δ[0] : SSet.{0}) ⟶ rowedCells p X :=
  rowedLift (Canon.mapSpace.proj (joinIndex ⋙ X) Δ[0] ≫ A)
    (Canon.mapSpace.proj (forgetLast ⋙ X) Δ[0] ≫ φ)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans ?_)
      rw [← Category.assoc]
      exact congrArg (· ≫ _) (pointFrom_unique _))
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht).trans ?_)
      refine NatTrans.ext (funext fun d ↦ ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app d)
        (whiskerRight_fst (X.map (joinRight.app d)) (Δ[0] : SSet.{0})).symm).trans
          (Category.assoc _ _ _)))

/-- A homotopy with rows runs between the points of its ends. -/
theorem exists_edge_rowedCells
    {Φ : forgetLast ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C}
    {H : joinIndex ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C}
    (h₀ : ∀ d, SSet.ι₀ ≫ H.app d = A.app d) (h₁ : ∀ d, SSet.ι₁ ≫ H.app d = B.app d)
    (hh : H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht : H ≫ tailRestrict (model C) =
      Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫ Φ) :
    ∃ σ : (Δ[1] : SSet.{0}) ⟶ rowedCells p X,
      (SSet.stdSimplex.δ 1 ≫ σ) ≫ rowedCellsCells p X =
        homEquiv.symm (Canon.mapSpace.proj _ Δ[0] ≫ A) ∧
      (SSet.stdSimplex.δ 0 ≫ σ) ≫ rowedCellsCells p X =
        homEquiv.symm (Canon.mapSpace.proj _ Δ[0] ≫ B) ∧
      σ ≫ rowedCellsRows p X = homEquiv.symm Φ := by
  refine ⟨rowedLift H Φ hh ht, ?_, ?_, rowedLift_rows _ _ _ _⟩ <;>
    rw [Category.assoc, rowedLift_cells]
  · exact (δ_comp_eq_iff (ι := fun Z ↦ SSet.ι₀) (fun Z ↦ (Canon.fst_comp_ι Z).1) _ _).2
      fun d ↦ (congrArg (fun t ↦ SSet.ι₀ ≫ NatTrans.app t d)
        (Equiv.apply_symm_apply _ H)).trans (h₀ d)
  · exact (δ_comp_eq_iff (ι := fun Z ↦ SSet.ι₁) (fun Z ↦ (Canon.fst_comp_ι Z).2) _ _).2
      fun d ↦ (congrArg (fun t ↦ SSet.ι₁ ≫ NatTrans.app t d)
        (Equiv.apply_symm_apply _ H)).trans (h₁ d)

/-- An edge of the space joins its ends over its rows. -/
theorem exists_homotopy_of_rowedEdge (σ : (Δ[1] : SSet.{0}) ⟶ rowedCells p X)
    (h₁ : (SSet.stdSimplex.δ 1 ≫ σ) ≫ rowedCellsCells p X =
      homEquiv.symm (Canon.mapSpace.proj _ Δ[0] ≫ A))
    (h₀ : (SSet.stdSimplex.δ 0 ≫ σ) ≫ rowedCellsCells p X =
      homEquiv.symm (Canon.mapSpace.proj _ Δ[0] ≫ B)) :
    ∃ H : joinIndex ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C,
      (∀ d, SSet.ι₀ ≫ H.app d = A.app d) ∧ (∀ d, SSet.ι₁ ≫ H.app d = B.app d) ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        H ≫ tailRestrict (model C) =
          Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫
            homEquiv (σ ≫ rowedCellsRows p X) := by
  rw [Category.assoc] at h₀ h₁
  have e₁ := (δ_comp_eq_iff (X := joinIndex ⋙ X) (Y := onLevels shiftLevels ⋙ model C) (i := 1)
    (ι := fun Z ↦ SSet.ι₀) (fun Z ↦ (Canon.fst_comp_ι Z).1) (σ ≫ rowedCellsCells p X) A).1 h₁
  have e₀ := (δ_comp_eq_iff (X := joinIndex ⋙ X) (Y := onLevels shiftLevels ⋙ model C) (i := 0)
    (ι := fun Z ↦ SSet.ι₁) (fun Z ↦ (Canon.fst_comp_ι Z).2) (σ ≫ rowedCellsCells p X) B).1 h₀
  exact ⟨homEquiv (σ ≫ rowedCellsCells p X), e₁, e₀, (rowedCells_cond σ).1, (rowedCells_cond σ).2⟩

/-- The component of a point. -/
abbrev componentOf {S : SSet.{0}} (s : (Δ[0] : SSet.{0}) ⟶ S) : SSet.π₀ S :=
  SSet.π₀.mk (SSet.yonedaEquiv s)

/-- The ends of an edge are in one component. -/
theorem componentOf_δ {S : SSet.{0}} (σ : (Δ[1] : SSet.{0}) ⟶ S) :
    componentOf (SSet.stdSimplex.δ 1 ≫ σ) = componentOf (SSet.stdSimplex.δ 0 ≫ σ) :=
  SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv σ)
    (SSet.stdSimplex.yonedaEquiv_δ_comp σ 1).symm (SSet.stdSimplex.yonedaEquiv_δ_comp σ 0).symm)

/-- Points in one component of a Kan complex are the ends of an edge. -/
theorem exists_edge_of_componentOf_eq {S : SSet.{0}} [SSet.KanComplex S]
    {s t : (Δ[0] : SSet.{0}) ⟶ S} (h : componentOf s = componentOf t) :
    ∃ σ : (Δ[1] : SSet.{0}) ⟶ S,
      SSet.stdSimplex.δ 1 ≫ σ = s ∧ SSet.stdSimplex.δ 0 ≫ σ = t := by
  obtain ⟨E⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  exact ⟨SSet.yonedaEquiv.symm E.edge,
    by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.src_eq, Equiv.symm_apply_apply],
    by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.tgt_eq, Equiv.symm_apply_apply]⟩

/-! ### Cells joined over rows which stand still -/

/-- Homotopies over rows which stand still turn round. -/
theorem IsJoinedStill.symm (hC : IsTarget C) {φ : forgetLast ⋙ X ⟶ model C}
    (h : IsJoinedStill p φ A B) : IsJoinedStill p φ B A := by
  obtain ⟨H, h₀, h₁, hh, ht⟩ := h
  obtain ⟨σ, hA, hB, hσ⟩ := exists_edge_rowedCells h₀ h₁ hh ht
  have := fibration_rowedCellsRows p X hC
  let q := rowedCellsRows p X
  let τ : (Δ[2] : SSet.{0}) ⟶ _ :=
    homEquiv.symm (Canon.mapSpace.proj (forgetLast ⋙ X) Δ[2] ≫ φ)
  let r : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hr : ∀ i, SSet.stdSimplex.δ i ≫ r = 𝟙 _ := fun _ ↦
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨e, he₁, he₀, he⟩ := exists_lift_triangle (q := q) σ
    (r ≫ SSet.stdSimplex.δ 1 ≫ σ) (by rw [← Category.assoc _ r, hr, Category.id_comp]) τ
    (by rw [comp_homEquiv_symm_proj, hσ])
    (by simp only [Category.assoc, q, hσ, τ, comp_homEquiv_symm_proj])
  obtain ⟨K, hK₀, hK₁, hKh, hKt⟩ := exists_homotopy_of_rowedEdge (A := B) (B := A) e
    (by rw [he₁]; exact hB) (by rw [he₀, ← Category.assoc _ r, hr, Category.id_comp]; exact hA)
  rw [he, comp_homEquiv_symm_proj, Equiv.apply_symm_apply] at hKt
  exact ⟨K, hK₀, hK₁, hKh, hKt⟩

/-- Pulling cells back along a map of curves. -/
def rowedPullback {X' : Local.Diagram 1} (f : X' ⟶ X) : rowedCells p X ⟶ rowedCells p X' :=
  rowedLift
    (Functor.whiskerLeft joinIndex (Functor.whiskerRight f (tensorRight _)) ≫
      homEquiv (rowedCellsCells p X))
    (Functor.whiskerLeft forgetLast (Functor.whiskerRight f (tensorRight _)) ≫
      homEquiv (rowedCellsRows p X))
    (whiskerLeft_comp_head (Functor.whiskerRight f (tensorRight _))
      ((congrArg (fun t ↦ homEquiv t ≫ _) (Category.id_comp _).symm).trans
        (rowedCells_cond (p := p) (X := X) (𝟙 _)).1))
    (whiskerLeft_comp_tail (Functor.whiskerRight f (tensorRight _))
      ((congrArg (fun t ↦ homEquiv t ≫ _) (Category.id_comp _).symm).trans
        ((rowedCells_cond (p := p) (X := X) (𝟙 _)).2.trans
          (congrArg (fun t ↦ _ ≫ homEquiv t) (Category.id_comp _)))))

/-- The cells of pulled back cells. -/
theorem rowedPullback_cells {X' : Local.Diagram 1} (f : X' ⟶ X) :
    rowedPullback (p := p) f ≫ rowedCellsCells p X' = rowedCellsCells p X ≫
      Canon.mapSpace.precomp (Functor.whiskerLeft joinIndex f) _ :=
  (rowedLift_cells _ _ _ _).trans (homEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl))

/-- The rows of pulled back cells. -/
theorem rowedPullback_rows {X' : Local.Diagram 1} (f : X' ⟶ X) :
    rowedPullback (p := p) f ≫ rowedCellsRows p X' = rowedCellsRows p X ≫
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) _ :=
  (rowedLift_rows _ _ _ _).trans (homEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl))

variable {Y : Type} [TopologicalSpace Y] [T1Space Y]

/-- **Curves with parameters.** Rows on coloured curves are, up to homotopy, those on curves with
parameters in colours weakly equivalent to the colours. -/
theorem isWeakEquivalence_precomp_colours (hC : IsSymmetricMonoidalComplete C) {K : SSet.{0}}
    {k : K ⟶ extComplex Y} (hk : Canon.IsWeakEquivalence k)
    (i : curves ⋙ tensorRight K ⟶ Opens.fieldBord (colouredFrameType Y))
    (hi : smoothPairs K ≫ i = (_ ◁ (Functor.const _).map k) ≫ colouredPairing Y) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast i) (model C)) := by
  have hM := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have h₁ : Canon.IsWeakEquivalence (Canon.mapSpace.precomp
      (Functor.whiskerLeft forgetLast (smoothPairs K)) (model C)) :=
    Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun d ↦ Canon.IsWeakEquivalence.whiskerRight ((Bridge.isWeakEquivalence_iff _).2
        ((DimensionOne.isWeakEquivalence_toContBord_app _).comp
          (isWeakEquivalence_of_isIso (DimensionOne.framesFieldIso.hom.app _)))) K) hM
  have e : Functor.whiskerLeft forgetLast (smoothPairs K) ≫ Functor.whiskerLeft forgetLast i =
      curveTensor.map k ≫ toFields Y :=
    (Functor.whiskerLeft_comp _ _ _).symm.trans ((congrArg _ hi).trans
      (Functor.whiskerLeft_comp _ _ _))
  refine (Canon.IsWeakEquivalence.comp_iff_left h₁).1 ?_
  rw [← Canon.mapSpace.precomp_comp, e]
  have h₂ := (Slices.isWeakEquivalence_precomp_toFields (X := Y) hC).comp
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise (f := curveTensor.map k)
      (fun d ↦ hk.whiskerLeft _) hM)
  exact (Canon.mapSpace.precomp_comp (curveTensor.map k) (toFields Y) (model C)).symm ▸ h₂

end FusionFieldTheory.CircleValue

end
