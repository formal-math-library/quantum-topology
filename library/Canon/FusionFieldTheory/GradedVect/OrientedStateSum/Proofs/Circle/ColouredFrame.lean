/-
The boundaries of the frame on coloured curves, with rows which forget the colours.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.CircleFrame
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.LoopColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.LoopPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.StillJoined
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedSlice

/-!
# The frame of coloured circles on coloured curves

The boundaries of the frame send curves of the undercategory, with a path of their rows to given
ones, to the fibre of cells over these rows, naturally in the curves.  So where coloured curves
with a path of their rows to those which forget the colours are, on curves with parameters, the
curves of exact lifts with the path of the frame, there are cells with exactly these rows, in the
component of their boundaries, which on the parameters are those of the family over rows which
stand still.  Unlike equal components of the curves alone, this remembers how the rows move with
the colours.  Cells joined over rows have the same classes at every vertex.

## Main definitions

* `FusionFieldTheory.CircleValue.underFrame`: the boundaries of curves of the undercategory.
* `FusionFieldTheory.CircleValue.underFibre`: curves with paths of their rows to given ones.

## Main results

* `FusionFieldTheory.CircleValue.IsJoinedOverRows.π₀_mk_boxValue`: classes of joined cells.
* `FusionFieldTheory.CircleValue.exists_colouredFrame`: **the frame on coloured curves.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (IsTarget model)
open CobordismLow.Slices (forgetLast colouredFrameType recolour)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels decalage rowCells joinIndex
  joinRight joinRestrict pointIndex lineIndex join)
open FusionFieldTheory.Extension (boxValue)
open Canon.mapSpace (homEquiv)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}

/-- **Classes of joined cells.** Cells joined over rows have the same classes at every vertex. -/
theorem IsJoinedOverRows.π₀_mk_boxValue {X : Local.Diagram 1}
    {U V : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C} (h : IsJoinedOverRows p U V)
    (m a b : ℕ) (z : (X.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    SSet.π₀.mk ((boxValue U m a b).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((boxValue V m a b).app (op ⦋0⦌) z) := by
  obtain ⟨_, H, h₀, h₁, -, -⟩ := h
  have e := π₀_mk_app_ι₀_eq_ι₁
    (H.app (CobordismLow.Local.Index.mk m (DimensionTwo.DualPart.cellIndex a b))) z
  rw [h₀, h₁] at e
  have e' := congrArg (SSet.mapπ₀ ((model C).map (shiftedCell m a b))) e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e'
  exact e'

section Under

variable {U : Local.Diagram 1} {WS : joinIndex ⋙ U ⟶ onLevels shiftLevels ⋙ model C}
  {ψ : forgetLast ⋙ U ⟶ model C}
  (hS : WS ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (hSt : WS ≫ tailRestrict (model C) = Functor.whiskerRight joinRight U ≫ ψ)
  {X : Local.Diagram 1}

variable (ψ) in
/-- The rows of curves of `U`. -/
def underRows (X : Local.Diagram 1) :
    Canon.mapSpace X U ⟶ Canon.mapSpace (forgetLast ⋙ X) (model C) :=
  homEquiv.symm (Functor.whiskerLeft forgetLast (homEquiv (𝟙 (Canon.mapSpace X U))) ≫ ψ)

variable (ψ) in
/-- Curves of `U` with a path of their rows to `φ`. -/
abbrev underFibre (φ : forgetLast ⋙ X ⟶ model C) : SSet.{0} :=
  hoFiber (underRows ψ X) (Canon.mapSpace.ofHom φ)

include hS hSt in
/-- The boundaries of curves of `U`. -/
def underFrame (X : Local.Diagram 1) : Canon.mapSpace X U ⟶ rowedCells p X :=
  rowedLift (Functor.whiskerLeft joinIndex (homEquiv (𝟙 (Canon.mapSpace X U))) ≫ WS)
    (Functor.whiskerLeft forgetLast (homEquiv (𝟙 (Canon.mapSpace X U))) ≫ ψ)
    (whiskerLeft_comp_head _ hS) (whiskerLeft_comp_tail _ hSt)

/-- The rows of the boundaries. -/
theorem underFrame_rows : underFrame hS hSt X ≫ rowedCellsRows p X = underRows ψ X :=
  rowedLift_rows _ _ _ _

include hS hSt in
/-- The boundaries of curves with paths of their rows. -/
def frameFibre (φ : forgetLast ⋙ X ⟶ model C) : underFibre ψ φ ⟶ rowedFibre p φ :=
  hoPullback.map (underFrame hS hSt X) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, underFrame_rows]) (by rw [Category.comp_id, Category.id_comp])

/-- Curves with a homotopy of their rows, as a point. -/
def underPathPoint (u : X ⟶ U) {φ : forgetLast ⋙ X ⟶ model C}
    (Φ : forgetLast ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (h₀ : ∀ d, SSet.ι₀ ≫ Φ.app d = (Functor.whiskerLeft forgetLast u ≫ ψ).app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ Φ.app d = φ.app d) : (Δ[0] : SSet.{0}) ⟶ underFibre ψ φ :=
  hoPullback.mk (homEquiv.symm (Canon.mapSpace.proj X Δ[0] ≫ u)) (𝟙 _)
    (pathSpace.ofHom (homEquiv.symm Φ))
    (by
      rw [ofHom_homEquiv_symm_ev_zero (X := forgetLast ⋙ X) Φ h₀, ← homEquiv_symm_proj]
      refine homEquiv.injective ?_
      rw [Canon.mapSpace.homEquiv_comp, underRows, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have e := Equiv.apply_symm_apply homEquiv (Canon.mapSpace.proj X Δ[0] ≫ u)
      rw [← Category.comp_id (homEquiv.symm _), Canon.mapSpace.homEquiv_comp] at e
      rw [← Category.assoc]
      exact (congrArg (fun t ↦ Functor.whiskerLeft forgetLast t ≫ ψ) e).trans
        ((congrArg (· ≫ ψ) (Functor.whiskerLeft_comp _ _ _)).trans (Category.assoc _ _ _)))
    (by rw [Category.id_comp, ofHom_homEquiv_symm_ev_one (X := forgetLast ⋙ X) Φ h₁])

/-- The boundaries of a point are the boundaries of its curves, with its path. -/
theorem underPathPoint_frameFibre (u : X ⟶ U) {φ : forgetLast ⋙ X ⟶ model C}
    (Φ : forgetLast ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (h₀ : ∀ d, SSet.ι₀ ≫ Φ.app d = (Functor.whiskerLeft forgetLast u ≫ ψ).app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ Φ.app d = φ.app d) :
    underPathPoint u Φ h₀ h₁ ≫ frameFibre hS hSt φ =
      rowsPathPoint (whiskerLeft_comp_head u hS) (whiskerLeft_comp_tail u hSt) Φ h₀ h₁ := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.mk_fst _ _ _ _ _)).trans
        (Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm))))
    refine rowedCells_hom_ext ?_
    rw [Category.assoc, underFrame, rowedLift_cells, rowedPoint, rowedLift_cells]
    refine homEquiv.injective ?_
    rw [Canon.mapSpace.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have e := Equiv.apply_symm_apply homEquiv (Canon.mapSpace.proj X Δ[0] ≫ u)
    rw [← Category.comp_id (homEquiv.symm _), Canon.mapSpace.homEquiv_comp] at e
    rw [← Category.assoc]
    exact (congrArg (fun t ↦ Functor.whiskerLeft joinIndex t ≫ WS) e).trans
      ((congrArg (· ≫ WS) (Functor.whiskerLeft_comp _ _ _)).trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_snd _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).trans
        (Eq.trans ?_ (hoPullback.mk_snd _ _ _ _ _).symm))))
    exact Category.comp_id _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_path _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans
        (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm))))
    rw [(ihom (Δ[1] : SSet.{0})).map_id, Category.comp_id]

/-- Pulling back curves with paths of their rows. -/
def underFibreMap {X' : Local.Diagram 1} (f : X' ⟶ X) {φ : forgetLast ⋙ X ⟶ model C}
    {φ' : forgetLast ⋙ X' ⟶ model C} (hf : Functor.whiskerLeft forgetLast f ≫ φ = φ') :
    underFibre ψ φ ⟶ underFibre ψ φ' :=
  hoPullback.map (Canon.mapSpace.precomp f U) (𝟙 _)
    (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model C))
    (homEquiv.injective (by
      rw [Canon.mapSpace.homEquiv_precomp, Canon.mapSpace.homEquiv_comp, underRows, underRows,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have e := Canon.mapSpace.homEquiv_precomp f (𝟙 (Canon.mapSpace X U))
      rw [Category.id_comp, ← Category.comp_id (Canon.mapSpace.precomp f U),
        Canon.mapSpace.homEquiv_comp] at e
      rw [← Category.assoc, ← Category.assoc]
      exact (congrArg (fun t ↦ Functor.whiskerLeft forgetLast t ≫ ψ) e).symm))
    (by rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.precomp_ofHom, hf])

/-- The boundaries are natural in the curves. -/
theorem underFibreMap_frameFibre {X' : Local.Diagram 1} (f : X' ⟶ X)
    {φ : forgetLast ⋙ X ⟶ model C} {φ' : forgetLast ⋙ X' ⟶ model C}
    (hf : Functor.whiskerLeft forgetLast f ≫ φ = φ') :
    underFibreMap f hf ≫ frameFibre hS hSt φ' = frameFibre hS hSt φ ≫ rowedFibreMap f hf := by
  refine hoPullback.map_comp _ _ _ _ _ _ _ _ _ _ |>.trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  simp only [Category.comp_id, Category.id_comp]
  congr 1
  refine rowedCells_hom_ext ?_
  rw [Category.assoc, underFrame, rowedLift_cells, Category.assoc, rowedPullback_cells,
    underFrame, ← Category.assoc (rowedLift _ _ _ _), rowedLift_cells]
  refine homEquiv.injective ?_
  rw [Canon.mapSpace.homEquiv_comp, Equiv.apply_symm_apply, Canon.mapSpace.homEquiv_precomp,
    Equiv.apply_symm_apply]
  have e := Canon.mapSpace.homEquiv_precomp f (𝟙 (Canon.mapSpace X U))
  rw [Category.id_comp, ← Category.comp_id (Canon.mapSpace.precomp f U),
    Canon.mapSpace.homEquiv_comp] at e
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t ↦ Functor.whiskerLeft joinIndex t ≫ WS) e

end Under

variable {K₀ : SSet.{0}} (W : joinCurves ⋙ tensorRight K₀ ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K₀ ≫ rowTrack φ)

/-- The forgetful rows on curves with parameters in colours. -/
theorem colourCurves_forgetRows {K : SSet.{0}} {Y : Type} [TopologicalSpace Y]
    (k : K ⟶ extComplex Y) :
    Functor.whiskerLeft forgetLast (colourCurves k) ≫
        Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ φ =
      Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ φ := by
  rw [← Category.assoc, ← Functor.whiskerLeft_comp, colourCurves_forgetColour]
  rfl

/-- The projection rows on curves with fewer parameters. -/
theorem tensoringRight_projRows {K : SSet.{0}} (l : K ⟶ K₀) :
    Functor.whiskerLeft forgetLast (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) ≫
        Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ =
      Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ φ :=
  NatTrans.ext (funext fun d ↦ (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ φ.app d) (whiskerLeft_fst (curves.obj (forgetLast.obj d)) l)))

include hh ht in
/-- **The frame on coloured curves.** Let coloured curves with a path of their rows to those of
the family, forgetting the colours, be on curves with parameters in the component of the curves of
exact lifts with the path of the frame.  Then there are cells with exactly these rows in the
component of their boundaries, which on the parameters are joined to those of the family over
rows which stand still. -/
theorem exists_colouredFrame (hC : IsTarget C) (hB : IsTarget B)
    (hrows : IsSymmetricMonoidal (rowCells B)) (ρ : model C ⟶ Functor.uncurry.obj B)
    (σ : model B ⟶ model C)
    (hσ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj C) ≫ ρ ≫
      Canon.InjectiveReplacement.unit _ ≫ σ = Canon.InjectiveReplacement.unit _) :
    ∃ (e : joinIndex ⋙ underDiagram B ⟶ model (decalage B))
      (g : model (decalage B) ⟶ onLevels shiftLevels ⋙ model B)
      (φb : forgetLast ⋙ baseDiagram B ⟶ model B)
      (WB : joinIndex ⋙ underDiagram B ⟶ onLevels shiftLevels ⋙ model B)
      (Φ₀ : forgetLast ⋙ curves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
      (hS : (WB ≫ Functor.whiskerLeft (onLevels shiftLevels) σ) ≫ headRestrict (model C) =
        pointFrom _ ≫ unitVertices C p)
      (hSt : (WB ≫ Functor.whiskerLeft (onLevels shiftLevels) σ) ≫ tailRestrict (model C) =
        Functor.whiskerRight joinRight (underDiagram B) ≫
          (Functor.whiskerLeft forgetLast (underProj B) ≫ φb) ≫ σ)
      (g₀ : ∀ d, SSet.ι₀ ≫ (Functor.whiskerRight (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀)
          (tensorRight (Δ[1] : SSet.{0})) ≫ Φ₀).app d = (Functor.whiskerLeft forgetLast
            (strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _))) ≫
          (Functor.whiskerLeft forgetLast (underProj B) ≫ φb) ≫ σ).app d)
      (g₁ : ∀ d, SSet.ι₁ ≫ (Functor.whiskerRight (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀)
          (tensorRight (Δ[1] : SSet.{0})) ≫ Φ₀).app d =
        (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ).app d),
      Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
          Functor.whiskerLeft joinIndex (fromTotal (decalage B)) ≫ joinRestrict (decalage B) ∧
        g ≫ headRestrict (model B) = pointFrom _ ≫ unitVertices B (pushedUnit ρ p) ∧
        IsShiftedUpToPath g ∧
        WB ≫ headRestrict (model B) = pointFrom _ ≫ unitVertices B (pushedUnit ρ p) ∧
        Functor.whiskerLeft forgetLast (baseRows B) ≫ φb = firstRowCells B ∧
        ((∀ d, SSet.ι₀ ≫ Φ₀.app d =
            (φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ).app d) ∧
          ∀ d, SSet.ι₁ ≫ Φ₀.app d = φ.app d) ∧
        (∀ m a b z, SSet.π₀.mk ((shiftedValue WB m a b).app (op ⦋0⦌) z) =
          SSet.π₀.mk ((shiftedValue (e ≫ g) m a b).app (op ⦋0⦌) z)) ∧
        ∀ {Y : Type} [TopologicalSpace Y]
          (c : SSet.π₀ (underFibre ((Functor.whiskerLeft forgetLast (underProj B) ≫ φb) ≫ σ)
            (Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ φ)))
          {K : SSet.{0}} (k : K ⟶ extComplex Y) (l : K ⟶ K₀),
          SSet.mapπ₀ (underFibreMap (colourCurves k) (colourCurves_forgetRows k)) c =
            SSet.mapπ₀ (underFibreMap
                (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l))
                (tensoringRight_projRows l))
              (componentOf (underPathPoint (X := curves ⋙ tensorRight K₀)
                (strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _)))
                (Functor.whiskerRight (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀)
                  (tensorRight (Δ[1] : SSet.{0})) ≫ Φ₀) g₀ g₁)) →
          ∃ (W' : joinIndex ⋙ Opens.fieldBord (colouredFrameType Y) ⟶
              onLevels shiftLevels ⋙ model C)
            (hh' : W' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
            (ht' : W' ≫ tailRestrict (model C) = Functor.whiskerRight joinRight _ ≫
              Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ φ),
            componentOf (stillRowsPoint hh' ht') = SSet.mapπ₀ (frameFibre hS hSt _) c ∧
              IsJoinedStill (X := curves ⋙ tensorRight K) p
                (Canon.mapSpace.proj (forgetLast ⋙ curves) K ≫ φ)
                (Functor.whiskerLeft joinIndex (colourCurves k) ≫ W')
                (Functor.whiskerLeft joinCurves ((tensoringRight SSet.{0}).map l) ≫ W) := by
  obtain ⟨e, g, φb, WB, Φ₀, he, hgh, hg, hWh, hWt, hφb, hΦ, hW, hu, hSu, hSut, g₀, g₁, ht₀,
      hframe⟩ :=
    exists_frameBoundary W hh ht hC hB hrows ρ σ hσ
  have hS : (WB ≫ Functor.whiskerLeft (onLevels shiftLevels) σ) ≫ headRestrict (model C) =
      pointFrom _ ≫ unitVertices C p := by
    rw [Category.assoc, Functor.whiskerLeft_comp_whiskerRight, ← Category.assoc, hWh,
      Category.assoc, hu]
  have hSt : (WB ≫ Functor.whiskerLeft (onLevels shiftLevels) σ) ≫ tailRestrict (model C) =
      Functor.whiskerRight joinRight (underDiagram B) ≫
        (Functor.whiskerLeft forgetLast (underProj B) ≫ φb) ≫ σ := by
    refine (Category.assoc _ _ _).trans ((congrArg (WB ≫ ·)
      (Functor.whiskerLeft_comp_whiskerRight _ σ)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hWt).trans (Category.assoc _ _ _))
  refine ⟨e, g, φb, WB, Φ₀, hS, hSt,
    fun d ↦ (g₀ d).trans (by simp only [NatTrans.comp_app, Category.assoc]), g₁, he, hgh,
    hg, hWh, hφb, hΦ, hW, fun {Y} _ c {K} k l hc ↦ ?_⟩
  let wl := Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)
  have hl := whiskerLeft_comp_tail (X := curves ⋙ tensorRight K) wl ht₀
  rw [tensoringRight_projRows l] at hl
  suffices h : SSet.mapπ₀ (rowedFibreMap (p := p) (colourCurves k) (colourCurves_forgetRows k))
      (SSet.mapπ₀ (frameFibre hS hSt _) c) =
        componentOf (stillRowsPoint (whiskerLeft_comp_head wl hh) hl) from
    let ⟨W', hh', ht', hW', hs⟩ := exists_stillRows hC (colourCurves k)
      (colourCurves_forgetRows k) _ (whiskerLeft_comp_head wl hh) hl h
    ⟨W', hh', ht', hW', hs⟩
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective c
  change SSet.mapπ₀ _ (componentOf s) = SSet.mapπ₀ _ (componentOf _) at hc
  change SSet.mapπ₀ _ (SSet.mapπ₀ _ (componentOf s)) = _
  rw [← componentOf_comp, ← componentOf_comp, Category.assoc, ← underFibreMap_frameFibre hS hSt,
    ← Category.assoc, componentOf_comp]
  rw [← componentOf_comp, ← componentOf_comp] at hc
  rw [hc, ← componentOf_comp, Category.assoc, underFibreMap_frameFibre, ← Category.assoc,
    underPathPoint_frameFibre, componentOf_comp]
  refine (congrArg (SSet.mapπ₀ _) hframe).trans ((componentOf_comp _ _).symm.trans ?_)
  exact congrArg componentOf (stillRowsPoint_rowedFibreMap wl (tensoringRight_projRows l) hh ht₀)

end FusionFieldTheory.CircleValue

end
